module

public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import KineticRiesz.Impl.LaneI.X7gIC2Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# X7g IC.3b, algebra and calculus of the space-time test function

`Θ(t,(x,v)) = ∑ᵢ (1,v)ᵢ Ψᵢ(t,x)`, its derivative along `(1, v, e)`, and the finite sums that split the
matrix pairing `∑ᵢⱼ Aᵢⱼ ∂ⱼΨᵢ` into a phase-space part and a spatial part.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Alg

open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3

variable {d : ℕ}

/-- `Θ(t,(x,v)) = ∑ᵢ (1,v)ᵢ Ψᵢ(t,x)`. -/
noncomputable def theta (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) : ℝ × Phase d → ℝ :=
  fun p => ∑ i, augVec p.2.2 i * Ψ (p.1, p.2.1) i

theorem continuous_augVec (i : Fin (d + 1)) : Continuous fun v : Pos d => augVec v i := by
  induction i using Fin.cases with
  | zero =>
    simp only [augVec, Fin.cons_zero]
    exact continuous_const
  | succ k =>
    simp only [augVec, Fin.cons_succ]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

theorem contDiff_augVec (i : Fin (d + 1)) : ContDiff ℝ 1 fun v : Pos d => augVec v i := by
  induction i using Fin.cases with
  | zero =>
    simp only [augVec, Fin.cons_zero]
    exact contDiff_const
  | succ k =>
    simp only [augVec, Fin.cons_succ]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

theorem sum_aug_dirST (v : Pos d) : ∑ j, augVec v j • (dirST j : ℝ × Pos d) = (1, v) := by
  rw [Fin.sum_univ_succ]
  simp only [augVec, dirST, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, one_smul]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, zero_add]
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using this

theorem sum_aug_fderiv (L : ℝ × Pos d →L[ℝ] ℝ) (v : Pos d) :
    ∑ j, augVec v j * L (dirST j) = L (1, v) := by
  rw [← sum_aug_dirST v, map_sum]
  simp [map_smul]

theorem sum_aug_aug (L : Fin (d + 1) → (ℝ × Pos d →L[ℝ] ℝ)) (v : Pos d) :
    ∑ i, ∑ j, augVec v i * augVec v j * L i (dirST j) = ∑ i, augVec v i * L i (1, v) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_aug_fderiv (L i) v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_padSpatial (S : Matrix (Fin d) (Fin d) ℝ) (c : Fin (d + 1) → Fin (d + 1) → ℝ) :
    ∑ i, ∑ j, padSpatial S i j * c i j = ∑ k, ∑ l, S k l * c k.succ l.succ := by
  simp [padSpatial, Fin.sum_univ_succ]

theorem sum_phaseMat {h : Pos d → ℝ}
    (hint : ∀ i j, Integrable (fun v => augVec v i * augVec v j * h v))
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) :
    ∑ i, ∑ j, phaseMat h i j * c i j =
      ∫ v, h v * ∑ i, ∑ j, augVec v i * augVec v j * c i j := by
  have e1 : ∀ i j, phaseMat h i j * c i j = ∫ v, augVec v i * augVec v j * h v * c i j :=
    fun i j => by rw [integral_mul_const]; rfl
  have hI : ∀ i j, Integrable (fun v => augVec v i * augVec v j * h v * c i j) := fun i j =>
    (hint i j).mul_const _
  have e2 : ∀ i, ∑ j, ∫ v, augVec v i * augVec v j * h v * c i j =
      ∫ v, ∑ j, augVec v i * augVec v j * h v * c i j := fun i =>
    (integral_finsetSum _ (fun j _ => hI i j)).symm
  simp_rw [e1, e2]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integrable_aug_mul {h : Pos d → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    (i j : Fin (d + 1)) : Integrable (fun v => augVec v i * augVec v j * h v) :=
  (((continuous_augVec i).mul (continuous_augVec j)).mul hc).integrable_of_hasCompactSupport
    hs.mul_left

theorem fderiv_slice {φ : ℝ × Pos d → ℝ} {u : ℝ} {x : Pos d} (hφ : DifferentiableAt ℝ φ (u, x))
    (e : Pos d) : fderiv ℝ (fun y => φ (u, y)) x e = fderiv ℝ φ (u, x) (0, e) := by
  have h1 : HasFDerivAt (fun y => φ (u, y))
      ((fderiv ℝ φ (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Pos d))) x :=
    hφ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right u x)
  rw [h1.fderiv]
  simp

theorem theta_contDiff {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) :
    ContDiff ℝ 1 (theta Ψ) := by
  unfold theta
  refine ContDiff.sum fun i _ => ?_
  have h1 : ContDiff ℝ 1 fun p : ℝ × Phase d => augVec p.2.2 i :=
    (contDiff_augVec i).comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ 1 fun p : ℝ × Phase d => Ψ (p.1, p.2.1) i :=
    (hΨ i).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact h1.mul h2

theorem fderiv_theta {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (u : ℝ) (x v e : Pos d) :
    fderiv ℝ (theta Ψ) (u, (x, v)) (1, (v, e)) =
      ∑ i, augVec v i * fderiv ℝ (fun q => Ψ q i) (u, x) (1, v) +
        ∑ k, e k * Ψ (u, x) k.succ := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ × Phase d, ∀ r, γ r = (u + r, (x + r • v, v + r • e)) :=
    ⟨_, fun _ => rfl⟩
  have hγ0 : γ 0 = (u, (x, v)) := by simp [hγ]
  have hγd : HasDerivAt γ ((1 : ℝ), (v, e)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => u + r) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add u
    have h2 : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have h3 : HasDerivAt (fun r : ℝ => v + r • e) e 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add v
    have := h1.prodMk (h2.prodMk h3)
    have hfun : γ = fun r => (u + r, (x + r • v, v + r • e)) := funext hγ
    rw [hfun]
    exact this
  have hΘd : HasFDerivAt (theta Ψ) (fderiv ℝ (theta Ψ) (u, (x, v))) (γ 0) := by
    rw [hγ0]
    exact ((theta_contDiff hΨ).differentiable one_ne_zero _).hasFDerivAt
  have h1 := hΘd.comp_hasDerivAt 0 hγd
  -- direct computation of the derivative of `r ↦ Θ(γ r)`
  have hA : ∀ i : Fin (d + 1), HasDerivAt (fun r : ℝ => augVec (v + r • e) i)
      (Fin.cases (motive := fun _ => ℝ) 0 (fun k => e k) i) 0 := by
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [augVec, Fin.cons_zero, Fin.cases_zero]
      exact hasDerivAt_const _ _
    | succ k =>
      simp only [augVec, Fin.cons_succ, Fin.cases_succ, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (e k)).const_add (v k)
  have hB : ∀ i : Fin (d + 1), HasDerivAt (fun r : ℝ => Ψ (u + r, x + r • v) i)
      (fderiv ℝ (fun q => Ψ q i) (u, x) (1, v)) 0 := by
    intro i
    have hq : HasDerivAt (fun r : ℝ => (u + r, x + r • v)) ((1 : ℝ), v) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => u + r) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add u
      have h2 : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
      exact h1.prodMk h2
    have hl : HasFDerivAt (fun q => Ψ q i) (fderiv ℝ (fun q => Ψ q i) (u, x)) (u, x) :=
      (((hΨ i).differentiable one_ne_zero) _).hasFDerivAt
    exact hl.comp_hasDerivAt_of_eq 0 hq (by simp)
  have h2 : HasDerivAt (theta Ψ ∘ γ)
      (∑ i, ((Fin.cases (motive := fun _ => ℝ) 0 (fun k => e k) i) * Ψ (u, x) i +
        augVec v i * fderiv ℝ (fun q => Ψ q i) (u, x) (1, v))) 0 := by
    have hfun : theta Ψ ∘ γ = fun r => ∑ i, augVec (v + r • e) i * Ψ (u + r, x + r • v) i := by
      funext r
      simp [theta, hγ, Function.comp]
    rw [hfun]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := (hA i).fun_mul (hB i)
    simpa using this
  have h3 := h1.unique h2
  rw [h3, Finset.sum_add_distrib, add_comm]
  congr 1
  simp [Fin.sum_univ_succ]

end KineticRiesz.Impl.LaneI.X7gIC3Alg
