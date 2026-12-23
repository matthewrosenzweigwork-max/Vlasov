module

public import KineticRiesz.LaneG.FailureScale
public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# th:failure, node F19b: eq:scale for the continuum solution (source l.5807-5821)

"The same computation along the continuum characteristics uses the image of the spatial law by
`x ↦ a x`." With `D = phaseScale a a` (`T = 1`) and `λ a^{s+2} = 1`, the push-forward
`t ↦ D_♯ f_t` of a smooth solution with coupling `λ` from `fc` is a smooth solution with coupling
one from `D_♯ fc` on the same interval.

* `pushDens_phaseScale_apply`: `D_♯ q (z) = a^{-2d} q (z / a)`;
* `spatialDensity_pushDens`, `gradient_spatialDensity_pushDens`;
* `rieszFieldSmooth_pushDens`: `F[D_♯ q](x) = a^{-(s+1)} F[q](x / a)` (for `s = 0` the constant
  `-log a` drops out since `∫ ∇ρ = 0`, D's `integral_gradient_eq_zero`);
* `isSmoothRieszSol_pushDens`: the six fields of `IsSmoothRieszSolExt`.

Reuse (provenance): lane D staged `SpatialDecay`/`FieldConv`/`FieldPackage` (decay of `ρ`, `∇ρ`,
kernel bound, integrability of the field integrand, `∫ ∇ρ = 0`); G's staged `FailureScale`
(`pushDens`, `phaseScale`). Proof-internal helper; no frozen statement; no lem:local input.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set MeasureTheory Filter Topology Module InnerProductSpace
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneD.FieldPackage

variable {d : ℕ}

theorem finrank_phase : finrank ℝ (Phase d) = 2 * d := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring

theorem det_phaseScale {a : ℝ} (ha : a ≠ 0) :
    LinearMap.det (((phaseScale d ha ha : Phase d ≃L[ℝ] Phase d) : Phase d →L[ℝ] Phase d) :
      Phase d →ₗ[ℝ] Phase d) = a ^ (2 * d) := by
  have e : (((phaseScale d ha ha : Phase d ≃L[ℝ] Phase d) : Phase d →L[ℝ] Phase d) :
      Phase d →ₗ[ℝ] Phase d) = a • LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    show phaseScale d ha ha z = a • z
    rw [phaseScale_apply]; rfl
  rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_phase]

/-- `D_♯ q (z) = a^{-2d} q (a⁻¹ z)`. -/
theorem pushDens_phaseScale_apply {a : ℝ} (ha : 0 < a) (q : Phase d → ℝ) (z : Phase d) :
    pushDens (phaseScale d ha.ne' ha.ne') q z = (a ^ (2 * d))⁻¹ * q (a⁻¹ • z) := by
  rw [pushDens, det_phaseScale, abs_of_pos (inv_pos.2 (pow_pos ha _))]
  rfl

theorem spatialDensity_pushDens {a : ℝ} (ha : 0 < a) (q : Phase d → ℝ) (x : Pos d) :
    spatialDensity (pushDens (phaseScale d ha.ne' ha.ne') q) x =
      (a ^ d)⁻¹ * spatialDensity q (a⁻¹ • x) := by
  simp only [spatialDensity, pushDens_phaseScale_apply ha]
  rw [integral_const_mul]
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Pos d))
    (fun v : Pos d => q (a⁻¹ • x, v)) ha.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have e : ∀ v : Pos d, a⁻¹ • ((x, v) : Phase d) = (a⁻¹ • x, a⁻¹ • v) := fun v => rfl
  simp only [e]
  rw [h, two_mul, pow_add]
  have : a ^ d ≠ 0 := pow_ne_zero _ ha.ne'
  field_simp

theorem gradient_spatialDensity_pushDens {a : ℝ} (ha : 0 < a) {q : Phase d → ℝ}
    (hρ : Differentiable ℝ (spatialDensity q)) (x : Pos d) :
    gradient (spatialDensity (pushDens (phaseScale d ha.ne' ha.ne') q)) x =
      (a ^ (d + 1))⁻¹ • gradient (spatialDensity q) (a⁻¹ • x) := by
  have e : spatialDensity (pushDens (phaseScale d ha.ne' ha.ne') q) =
      fun x => (a ^ d)⁻¹ * spatialDensity q (a⁻¹ • x) := funext (spatialDensity_pushDens ha q)
  rw [e]
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun x : Pos d => a⁻¹ • x) (a⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul a⁻¹
  have hG : HasGradientAt (spatialDensity q) (gradient (spatialDensity q) (a⁻¹ • x)) (a⁻¹ • x) :=
    (hρ _).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hG
  have h2 := (hG.comp x h1).const_mul (a ^ d)⁻¹
  refine h2.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [pow_succ]
  have : a ^ d ≠ 0 := pow_ne_zero _ ha.ne'
  field_simp

theorem rieszPotential_smul_pos {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (y : Pos d) :
    rieszPotential s (a • y) = (a ^ s)⁻¹ * rieszPotential s y := by
  simp only [rieszPotential, hs.ne', ite_false, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  rw [Real.mul_rpow ha.le (norm_nonneg y), Real.rpow_neg ha.le]
  ring

theorem rieszPotential_smul_zero {a : ℝ} (ha : 0 < a) {y : Pos d} (hy : y ≠ 0) :
    rieszPotential 0 (a • y) = rieszPotential 0 y - Real.log a := by
  simp only [rieszPotential, ite_true, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  rw [Real.log_mul ha.ne' (norm_ne_zero_iff.2 hy)]
  ring

/-- eq:scale for the field: `F[D_♯ q](x) = a^{-(s+1)} F[q](a⁻¹ x)`. -/
theorem rieszFieldSmooth_pushDens {s a : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (ha : 0 < a)
    {q : Phase d → ℝ} (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k q z‖ ≤ C) (x : Pos d) :
    rieszFieldSmooth s (pushDens (phaseScale d ha.ne' ha.ne') q) x =
      (a ^ (s + 1))⁻¹ • rieszFieldSmooth s q (a⁻¹ • x) := by
  have hφ : ∀ _ : Unit, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q := fun _ => hq
  have hdecU : ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k q z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ => hC⟩
  have hρD : DecayAll ((d + 2 : ℕ) : ℝ) (spatialDensity q) :=
    (decayAll_spatialDensity hφ hdecU (d + 2)).single ()
  have hρ : Differentiable ℝ (spatialDensity q) := hρD.1.differentiable (by simp)
  have hGD : DecayAll ((d + 2 : ℕ) : ℝ) (gradient (spatialDensity q)) :=
    (decayAll_gradient_spatialDensity hφ hdecU (d + 2)).single ()
  set G := gradient (spatialDensity q) with hGdef
  have hsub : ∀ c : ℝ,
      ∫ y : Pos d, rieszPotential s y • (c • G (a⁻¹ • (x - y))) =
        a ^ d • ∫ y : Pos d, rieszPotential s (a • y) • (c • G (a⁻¹ • x - y)) := fun c => by
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Pos d))
      (fun y : Pos d => rieszPotential s y • (c • G (a⁻¹ • (x - y)))) a (hR := ha.le)
    rw [finrank_euclideanSpace_fin] at h
    have e : ∀ y : Pos d, a⁻¹ • (x - a • y) = a⁻¹ • x - y := fun y => by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    simp only [e] at h
    rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]
  simp only [rieszFieldSmooth]
  simp_rw [gradient_spatialDensity_pushDens ha hρ]
  rw [hsub, ← smul_neg]
  rcases hs with ⟨hs0, _⟩ | ⟨rfl, hd2⟩
  · have hpt : ∀ y : Pos d, rieszPotential s (a • y) • ((a ^ (d + 1))⁻¹ • G (a⁻¹ • x - y)) =
        ((a ^ s)⁻¹ * (a ^ (d + 1))⁻¹) • (rieszPotential s y • G (a⁻¹ • x - y)) := fun y => by
      rw [rieszPotential_smul_pos hs0 ha, smul_smul, smul_smul]
      congr 1; ring
    simp_rw [hpt]
    rw [integral_smul, smul_neg, smul_neg, smul_smul]
    congr 2
    rw [Real.rpow_add_one ha.ne', pow_succ]
    have : a ^ d ≠ 0 := pow_ne_zero _ ha.ne'
    have : a ^ s ≠ 0 := (Real.rpow_pos_of_pos ha s).ne'
    field_simp
  · have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hae : ∀ᵐ y ∂(volume : Measure (Pos d)), y ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
    have hpt : ∀ᵐ y ∂(volume : Measure (Pos d)),
        rieszPotential 0 (a • y) • ((a ^ (d + 1))⁻¹ • G (a⁻¹ • x - y)) =
          (a ^ (d + 1))⁻¹ • (rieszPotential 0 y • G (a⁻¹ • x - y)) -
            ((a ^ (d + 1))⁻¹ * Real.log a) • G (a⁻¹ • x - y) := hae.mono fun y hy => by
      rw [rieszPotential_smul_zero ha hy, sub_smul, smul_smul, smul_smul, smul_smul]
      congr 2 <;> ring
    have hs' : ((0 : ℝ) < 0 ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) := Or.inr ⟨rfl, hd2⟩
    obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs'
    obtain ⟨CG, hCG⟩ := hGD.bound
    have hI1 : Integrable (fun y : Pos d => rieszPotential 0 y • G (a⁻¹ • x - y)) :=
      integrable_conv_integrand (one_le_d hs') (measurable_rieszPotential 0) hβ hc hg
        (N := ((d + 2 : ℕ) : ℝ)) (by push_cast; linarith) hGD.continuous hCG (a⁻¹ • x)
    have hGi : Integrable G := hGD.integrable (by push_cast; linarith)
    have hI2 : Integrable (fun y : Pos d => G (a⁻¹ • x - y)) := hGi.comp_sub_left (a⁻¹ • x)
    have hG0 : ∫ y : Pos d, G (a⁻¹ • x - y) = 0 := by
      rw [integral_sub_left_eq_self (fun y => G y) volume (a⁻¹ • x)]
      exact integral_gradient_eq_zero (N := ((d + 2 : ℕ) : ℝ)) (by push_cast; linarith) hρD
    have hI1' : Integrable (fun y : Pos d =>
        (a ^ (d + 1))⁻¹ • (rieszPotential 0 y • G (a⁻¹ • x - y))) :=
      (hI1.smul ((a ^ (d + 1))⁻¹)).congr (ae_of_all _ fun _ => rfl)
    have hI2' : Integrable (fun y : Pos d =>
        ((a ^ (d + 1))⁻¹ * Real.log a) • G (a⁻¹ • x - y)) :=
      (hI2.smul ((a ^ (d + 1))⁻¹ * Real.log a)).congr (ae_of_all _ fun _ => rfl)
    rw [integral_congr_ae hpt, integral_sub hI1' hI2', integral_smul,
      integral_smul, hG0, smul_zero, sub_zero, smul_neg, smul_neg, smul_smul]
    congr 2
    rw [zero_add, Real.rpow_one, pow_succ]
    have : a ^ d ≠ 0 := pow_ne_zero _ ha.ne'
    field_simp

/-- F19b: eq:scale (`T = 1`) for smooth solutions of the Vlasov equation. -/
theorem isSmoothRieszSol_pushDens {s lam a t0 t1 : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {fc : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s lam fc t0 t1 f) :
    IsSmoothRieszSol s 1 (pushDens (phaseScale d ha.ne' ha.ne') fc) t0 t1
      (fun t => pushDens (phaseScale d ha.ne' ha.ne') (f t)) := by
  have hf' : IsSmoothRieszSolExt s lam (fun _ _ => 0) fc t0 t1 f := hf
  set c : ℝ := (a ^ (2 * d))⁻¹ with hc
  have hg : ∀ t, pushDens (phaseScale d ha.ne' ha.ne') (f t) = fun z => c * f t (a⁻¹ • z) :=
    fun t => funext (pushDens_phaseScale_apply ha (f t))
  have hsl : ∀ t ∈ Icc t0 t1, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := fun t ht =>
    contDiff_slice ht hf'.smooth
  set Ls : Phase d →L[ℝ] Phase d := a⁻¹ • ContinuousLinearMap.id ℝ (Phase d) with hLs
  have hLsa : ∀ z, Ls z = a⁻¹ • z := fun z => rfl
  have hgc : ∀ t, (fun z => c * f t (a⁻¹ • z)) = c • (f t ∘ Ls) := fun t => by
    funext z; rfl
  have hgs : ∀ t ∈ Icc t0 t1, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => c * f t (a⁻¹ • z)) :=
    fun t ht => contDiff_const.mul ((hsl t ht).comp (contDiff_const_smul a⁻¹))
  -- decay of the scaled slices
  have hdecg : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc t0 t1, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (fun z => c * f t (a⁻¹ • z)) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    set M : ℝ := max 1 a⁻¹
    have hM1 : 1 ≤ M := le_max_left _ _
    have hLsn : ‖Ls‖ ≤ M := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hM1) fun z => ?_)
      rw [hLsa, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    refine ⟨|c| * a ^ L * M ^ k * C, fun t ht z j hj => ?_⟩
    have hC0 : 0 ≤ C := (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans
      (hC t ht 0 0 (Nat.zero_le _))
    have hj' : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    rw [hgc t, iteratedFDeriv_const_smul_apply
      (((hsl t ht).comp Ls.contDiff).contDiffAt.of_le hj'), norm_smul, Real.norm_eq_abs]
    have h1 : ‖iteratedFDeriv ℝ j (f t ∘ Ls) z‖ ≤ ‖iteratedFDeriv ℝ j (f t) (a⁻¹ • z)‖ * ‖Ls‖ ^ j := by
      rw [Ls.iteratedFDeriv_comp_right (hsl t ht) z hj', hLsa]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hz : ‖z‖ ^ L = a ^ L * ‖a⁻¹ • z‖ ^ L := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha), mul_pow, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, one_mul]
    have hMj : ‖Ls‖ ^ j ≤ M ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) hLsn j).trans (pow_le_pow_right₀ hM1 hj)
    have hX := hC t ht (a⁻¹ • z) j hj
    calc ‖z‖ ^ L * (|c| * ‖iteratedFDeriv ℝ j (f t ∘ Ls) z‖)
        ≤ ‖z‖ ^ L * (|c| * (‖iteratedFDeriv ℝ j (f t) (a⁻¹ • z)‖ * ‖Ls‖ ^ j)) := by
          gcongr
      _ = |c| * a ^ L * ‖Ls‖ ^ j * (‖a⁻¹ • z‖ ^ L * ‖iteratedFDeriv ℝ j (f t) (a⁻¹ • z)‖) := by
          rw [hz]; ring
      _ ≤ |c| * a ^ L * M ^ k * C := by
          have h0 : 0 ≤ |c| * a ^ L := mul_nonneg (abs_nonneg _) (pow_nonneg ha.le _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hMj h0) hX
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
            (mul_nonneg h0 (pow_nonneg (zero_le_one.trans hM1) _))
  have hdecf : ∀ t ∈ Icc t0 t1, ∀ k L : ℕ, ∃ C : ℝ, ∀ z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C := fun t ht k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun z => hC t ht z k le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smooth
    have hmap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × Phase d => (p.1, a⁻¹ • p.2)) :=
      contDiff_fst.prodMk ((contDiff_const_smul a⁻¹).comp contDiff_snd)
    have h := hf'.smooth.comp hmap.contDiffOn (fun p (hp : p ∈ Icc t0 t1 ×ˢ (univ : Set (Phase d))) =>
      (show (p.1, a⁻¹ • p.2) ∈ Icc t0 t1 ×ˢ (univ : Set (Phase d)) from ⟨hp.1, mem_univ _⟩))
    have e : Function.uncurry (fun t => pushDens (phaseScale d ha.ne' ha.ne') (f t)) =
        fun p : ℝ × Phase d => c * (Function.uncurry f ∘ fun p : ℝ × Phase d => (p.1, a⁻¹ • p.2)) p := by
      funext p; simp only [Function.uncurry, hg, Function.comp]
    rw [e]
    exact contDiffOn_const.mul h
  · -- initial
    show pushDens (phaseScale d ha.ne' ha.ne') (f 0) = pushDens (phaseScale d ha.ne' ha.ne') fc
    rw [hf'.initial]
  · -- decay
    intro k L
    obtain ⟨C, hC⟩ := hdecg k L
    exact ⟨C, fun t ht z j hj => by rw [hg t]; exact hC t ht z j hj⟩
  · -- density integrable
    intro t ht x
    rw [hg t]
    have h := ((hf'.density_integrable t ht (a⁻¹ • x)).comp_smul (inv_ne_zero ha.ne')).const_mul c
    exact h
  · -- force integrable
    intro t ht x
    have hφ : ∀ i : Icc t0 t1, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (pushDens (phaseScale d ha.ne' ha.ne') (f i)) := fun i => by rw [hg]; exact hgs i i.2
    have hdecU : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc t0 t1) z,
        ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (pushDens (phaseScale d ha.ne' ha.ne') (f i)) z‖ ≤ C :=
      fun k L => by
        obtain ⟨C, hC⟩ := hdecg k L
        exact ⟨C, fun i z => by rw [hg]; exact hC i i.2 z k le_rfl⟩
    have hGD := (decayAll_gradient_spatialDensity hφ hdecU (d + 2)).single ⟨t, ht⟩
    obtain ⟨β, c', hβ, hc', hk⟩ := abs_rieszPotential_le_kernel hs
    obtain ⟨CG, hCG⟩ := hGD.bound
    exact integrable_conv_integrand (one_le_d hs) (measurable_rieszPotential s) hβ hc' hk
      (N := ((d + 2 : ℕ) : ℝ)) (by push_cast; linarith) hGD.continuous hCG x
  · -- equation
    intro t ht z
    have h := (hf'.equation t ht (a⁻¹ • z)).const_mul c
    have hfd : HasFDerivAt (fun z => c * f t (a⁻¹ • z))
        (c • (fderiv ℝ (f t) (a⁻¹ • z)).comp Ls) z := by
      have h1 : HasFDerivAt (fun z : Phase d => Ls z) Ls z := Ls.hasFDerivAt
      have h2 := ((hsl t ht).differentiable (by simp) (Ls z)).hasFDerivAt.comp z h1
      exact h2.const_mul c
    have hF := rieszFieldSmooth_pushDens hs ha (hsl t ht) (hdecf t ht) z.1
    have hlam : a⁻¹ * (a ^ (s + 1))⁻¹ = lam := by
      have h2 : a ^ (s + 2) = a ^ (s + 1) * a := by
        rw [show s + 2 = (s + 1) + 1 by ring, Real.rpow_add_one ha.ne']
      have hl : lam = (a ^ (s + 2))⁻¹ := by
        rw [one_pow, mul_one] at hrel; exact eq_inv_of_mul_eq_one_left hrel
      rw [hl, h2, mul_inv, mul_comm]
    refine (h.congr_deriv ?_).congr (fun u _ => ?_) ?_
    · show c * -(fderiv ℝ (f t) (a⁻¹ • z) ((a⁻¹ • z).2,
          lam • rieszFieldSmooth s (f t) (a⁻¹ • z).1 + 0)) =
        -(fderiv ℝ (pushDens (phaseScale d ha.ne' ha.ne') (f t)) z
          (z.2, (1 : ℝ) • rieszFieldSmooth s (pushDens (phaseScale d ha.ne' ha.ne') (f t)) z.1 + 0))
      rw [hF, hg t, hfd.fderiv]
      simp only [add_zero, one_smul, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, hLsa]
      have hw : a⁻¹ • ((z.2, (a ^ (s + 1))⁻¹ • rieszFieldSmooth s (f t) (a⁻¹ • z.1)) : Phase d) =
          ((a⁻¹ • z).2, lam • rieszFieldSmooth s (f t) (a⁻¹ • z).1) := by
        show (a⁻¹ • z.2, a⁻¹ • (a ^ (s + 1))⁻¹ • rieszFieldSmooth s (f t) (a⁻¹ • z.1)) =
          (a⁻¹ • z.2, lam • rieszFieldSmooth s (f t) (a⁻¹ • z.1))
        rw [smul_smul, hlam]
      rw [hw]; ring
    · show pushDens (phaseScale d ha.ne' ha.ne') (f u) z = c * f u (a⁻¹ • z)
      rw [hg u]
    · show pushDens (phaseScale d ha.ne' ha.ne') (f t) z = c * f t (a⁻¹ • z)
      rw [hg t]

end KineticRiesz.Impl.LaneG.Failure
