module

public import KineticRiesz.Impl.LaneI.X7gIC3a
public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Impl.LaneE.N6TopOne
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# X7g IC.3b, the slice identity at a fixed time

For a smooth nonnegative phase density `φ` (`φ = f_u`) with `φ ≠ 0 → ‖w‖ ≤ R` and `φ ≤ C`, and a `C¹` compactly
supported space-time test field `Ψ`, at time `u`:
`∫ₓ ∑ᵢⱼ (A_{φ(x,·)} + diag(0, S(x)))ᵢⱼ ∂ⱼΨᵢ(u,x) dx = ∫_w φ(w) DΘ(u,w)(1, w.2, E[φ](w.1))`,
the sum of the phase-space part and (via item 5 of `serreStress_props`) the force part.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Slice

open Set MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Alg KineticRiesz.Impl.LaneI.X7gIC3Stress1

variable {d : ℕ}

/-- The spatial block `ψ_u(y)_k = Ψ(u,y)_{k+1}` of the test field. -/
noncomputable def psiAt (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) (u : ℝ) (y : Pos d) : Pos d :=
  WithLp.toLp 2 (fun k : Fin d => Ψ (u, y) k.succ)

theorem psiAt_apply (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) (u : ℝ) (y : Pos d) (k : Fin d) :
    psiAt Ψ u y k = Ψ (u, y) k.succ := rfl

theorem contDiff_psiAt {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (u : ℝ) : ContDiff ℝ 1 (psiAt Ψ u) :=
  contDiff_piLp' 2 fun k => (hΨ k.succ).comp (contDiff_const.prodMk contDiff_id)

theorem compactSupport_psiAt {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ}
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i)) (u : ℝ) : HasCompactSupport (psiAt Ψ u) := by
  have hK : ∀ k : Fin d, IsCompact (Prod.snd '' tsupport (fun p : ℝ × Pos d => Ψ p k.succ)) :=
    fun k => (hΨc k.succ).isCompact.image continuous_snd
  refine HasCompactSupport.intro (isCompact_iUnion hK) fun y hy => ?_
  ext k
  have hyk : y ∉ Prod.snd '' tsupport (fun p : ℝ × Pos d => Ψ p k.succ) := fun h =>
    hy (mem_iUnion.2 ⟨k, h⟩)
  have h2 : (u, y) ∉ tsupport (fun p : ℝ × Pos d => Ψ p k.succ) := fun h => hyk ⟨(u, y), h, rfl⟩
  show Ψ (u, y) k.succ = 0
  exact image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Pos d => Ψ p k.succ) h2

theorem compactSupport_of_vanish {φ : Phase d → ℝ} {R : ℝ} (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) :
    HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R) fun w hw => by
    by_contra h
    exact hw (by simpa using hR w h)

theorem slice_vanish {φ : Phase d → ℝ} {R : ℝ} (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) (x : Pos d) :
    HasCompactSupport (fun v : Pos d => φ (x, v)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun v hv => by
    by_contra h
    exact hv (by
      rw [mem_closedBall_zero_iff]
      exact (norm_snd_le (x, v)).trans (hR _ h))

theorem dpsi {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) (u : ℝ)
    (x : Pos d) (k l : Fin d) :
    fderiv ℝ (fun y => psiAt Ψ u y k) x (EuclideanSpace.single l 1) =
      fderiv ℝ (fun q => Ψ q k.succ) (u, x) (dirST l.succ) := by
  have h := fderiv_slice (φ := fun q => Ψ q k.succ) (u := u) (x := x)
    (((hΨ k.succ).differentiable one_ne_zero) _) (EuclideanSpace.single l 1)
  have e : dirST l.succ = ((0 : ℝ), (EuclideanSpace.single l 1 : Pos d)) := by simp [dirST]
  rw [e]
  exact h

/-- The phase-space integrand `Λ(w) = ∑ᵢ (1,v)ᵢ DΨᵢ(u,x)(1,v)`. -/
noncomputable def lam (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) (u : ℝ) (w : Phase d) : ℝ :=
  ∑ i, augVec w.2 i * fderiv ℝ (fun q => Ψ q i) (u, w.1) (1, w.2)

/-- The force integrand `E(x)·ψ_u(x)`. -/
noncomputable def fterm (s : ℝ) (φ : Phase d → ℝ) (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) (u : ℝ)
    (x : Pos d) : ℝ :=
  ∑ k, rieszFieldSmooth s φ x k * Ψ (u, x) k.succ

theorem integrand_split {s : ℝ} {φ : Phase d → ℝ} (hφc : Continuous φ) {R : ℝ}
    (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ}
    (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) (u : ℝ) (x : Pos d) :
    ∑ i, ∑ j, (phaseMat (fun v => φ (x, v)) + padSpatial (serreStress s (spatialDensity φ) x)) i j *
        fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j) =
      (∫ v, φ (x, v) * lam Ψ u (x, v)) +
        ∑ k, ∑ l, serreStress s (spatialDensity φ) x k l *
          fderiv ℝ (fun y => psiAt Ψ u y k) x (EuclideanSpace.single l 1) := by
  have hint := integrable_aug_mul (h := fun v => φ (x, v))
    (hφc.comp (continuous_const.prodMk continuous_id)) (slice_vanish hR x)
  have e1 := sum_phaseMat hint (fun i j => fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j))
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [e1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [lam]
    rw [sum_aug_aug (fun i => fderiv ℝ (fun q => Ψ q i) (u, x)) v]
  · rw [sum_padSpatial]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [dpsi hΨ u x k l]

theorem slice_core {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {φ : Phase d → ℝ}
    (hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ0 : ∀ w, 0 ≤ φ w) {R C : ℝ}
    (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) (hC : ∀ w, φ w ≤ C)
    (hEc : Continuous (rieszFieldSmooth s φ))
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i)) (u : ℝ) :
    Integrable (fun x : Pos d => ∑ i, ∑ j, (phaseMat (fun v => φ (x, v)) +
        padSpatial (serreStress s (spatialDensity φ) x)) i j *
          fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j)) ∧
    ∫ x, ∑ i, ∑ j, (phaseMat (fun v => φ (x, v)) +
        padSpatial (serreStress s (spatialDensity φ) x)) i j *
          fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j) =
      ∫ w, φ w * fderiv ℝ (theta Ψ) (u, w) (1, (w.2, rieszFieldSmooth s φ w.1)) := by
  have hsd' : s < d := by linarith
  have hφc : Continuous φ := hφs.continuous
  have hφcs : HasCompactSupport φ := compactSupport_of_vanish hR
  have hφbd : ∀ z, ‖iteratedFDeriv ℝ 0 φ z‖ ≤ C := fun z => by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hφ0 z)]
    exact hC z
  obtain ⟨hρ1', hρc, -, -⟩ := KineticRiesz.Impl.LaneE.N6Top.rho_deriv_le 0 hφs hR hφbd
  have hρ1 : ContDiff ℝ 1 (spatialDensity φ) := by simpa using hρ1'
  have hρ0 : ∀ x, 0 ≤ spatialDensity φ x := fun x => integral_nonneg fun v => hφ0 _
  have hρcont : Continuous (spatialDensity φ) := hρ1.continuous
  obtain ⟨-, -, -, -, h5⟩ := serreStress_props hs0 hsd hρ0 hρ1 hρc
  have hΛc : Continuous (lam Ψ u) := by
    unfold lam
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_augVec i).comp continuous_snd).mul
      ((((hΨ i).continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_fst)).clm_apply
        (continuous_const.prodMk continuous_snd))
  have hFc : Continuous (fterm s φ Ψ u) := by
    unfold fterm
    exact continuous_finsetSum _ fun k _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hEc)).mul
        ((hΨ k.succ).continuous.comp (continuous_const.prodMk continuous_id))
  have hΛint : Integrable (fun w : Phase d => φ w * lam Ψ u w) :=
    (hφc.mul hΛc).integrable_of_hasCompactSupport hφcs.mul_right
  have hFint : Integrable (fun w : Phase d => φ w * fterm s φ Ψ u w.1) :=
    (hφc.mul (hFc.comp continuous_fst)).integrable_of_hasCompactSupport hφcs.mul_right
  have hΛint' : Integrable (fun w : Pos d × Pos d => φ w * lam Ψ u w) (volume.prod volume) := hΛint
  have hFint' : Integrable (fun w : Pos d × Pos d => φ w * fterm s φ Ψ u w.1)
      (volume.prod volume) := hFint
  -- the two parts of the slice integrand
  have hA : Integrable (fun x : Pos d => ∫ v, φ (x, v) * lam Ψ u (x, v)) :=
    hΛint'.integral_prod_left
  have hAint : ∫ x : Pos d, ∫ v, φ (x, v) * lam Ψ u (x, v) = ∫ w, φ w * lam Ψ u w :=
    (integral_prod (fun w : Pos d × Pos d => φ w * lam Ψ u w) hΛint').symm
  have hB : ∀ k l : Fin d, Integrable (fun x : Pos d => serreStress s (spatialDensity φ) x k l *
      fderiv ℝ (fun y => psiAt Ψ u y k) x (EuclideanSpace.single l 1)) := fun k l => by
    obtain ⟨Cb, hCb⟩ := KineticRiesz.Impl.LaneI.X7gIC3Stress2.exists_bound_fderiv
      (contDiff_psiAt hΨ u) (compactSupport_psiAt hΨc u) k (EuclideanSpace.single l 1)
    have hcont : Continuous fun x : Pos d =>
        fderiv ℝ (fun y => psiAt Ψ u y k) x (EuclideanSpace.single l 1) :=
      (((KineticRiesz.Impl.LaneI.X7gIC3Stress2.contDiff_comp_proj (contDiff_psiAt hΨ u) k
        ).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact (entry_integrable hs0 hsd' hρcont hρc k l).mul_bdd hcont.aestronglyMeasurable (c := Cb)
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hCb x)
  have hBsum : Integrable (fun x : Pos d => ∑ k, ∑ l, serreStress s (spatialDensity φ) x k l *
      fderiv ℝ (fun y => psiAt Ψ u y k) x (EuclideanSpace.single l 1)) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hB k l
  have hsplit : (fun x : Pos d => ∑ i, ∑ j, (phaseMat (fun v => φ (x, v)) +
        padSpatial (serreStress s (spatialDensity φ) x)) i j *
          fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j)) =
      fun x => (∫ v, φ (x, v) * lam Ψ u (x, v)) +
        ∑ k, ∑ l, serreStress s (spatialDensity φ) x k l *
          fderiv ℝ (fun y => psiAt Ψ u y k) x (EuclideanSpace.single l 1) :=
    funext fun x => integrand_split hφc hR hΨ u x
  have hBint := h5 (psiAt Ψ u) (contDiff_psiAt hΨ u) (compactSupport_psiAt hΨc u)
  have hFeq : ∫ x : Pos d, spatialDensity φ x * ∑ k, rieszFieldSmooth s φ x k * psiAt Ψ u x k =
      ∫ w, φ w * fterm s φ Ψ u w.1 := by
    have e := integral_prod (fun w : Pos d × Pos d => φ w * fterm s φ Ψ u w.1) hFint'
    refine Eq.trans ?_ e.symm
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show spatialDensity φ x * ∑ k, rieszFieldSmooth s φ x k * psiAt Ψ u x k =
      ∫ v, φ (x, v) * fterm s φ Ψ u x
    rw [integral_mul_const]
    rfl
  rw [hsplit]
  refine ⟨hA.add hBsum, ?_⟩
  rw [integral_add hA hBsum, hAint, hBint, hFeq, ← integral_add hΛint hFint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  obtain ⟨x, v⟩ := w
  show φ (x, v) * lam Ψ u (x, v) + φ (x, v) * fterm s φ Ψ u x =
    φ (x, v) * fderiv ℝ (theta Ψ) (u, (x, v)) (1, (v, rieszFieldSmooth s φ x))
  rw [fderiv_theta hΨ u x v (rieszFieldSmooth s φ x), ← mul_add]
  rfl

end KineticRiesz.Impl.LaneI.X7gIC3Slice
