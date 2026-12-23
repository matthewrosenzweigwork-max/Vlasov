module

public import KineticRiesz.LaneH.Gibbs

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Set Real KineticRiesz Filter
open KineticRiesz.LaneH
open scoped ENNReal NNReal ContDiff

/-- The measurability and bound implicit in the historical near/far proof of
`modEnergyWellDefined_of_bounded`, exposed for the Gibbs marginal convergence. -/
theorem potP_data {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (hfm : Measurable f₀)
    (hM : ∀ x, spatialDensity f₀ x ≤ M) :
      Measurable (potP s f₀) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |potP s f₀ x| ≤ C := by
  have hd : 0 < d := by
    have : (0 : ℝ) < d := hs.trans hsd
    exact_mod_cast this
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hρm : Measurable (spatialDensity f₀) := by
    have h := (hfm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
    exact h
  have hint' : Integrable f₀ ((volume : Measure (Pos d)).prod volume) := hf.2.1
  have hρi : Integrable (spatialDensity f₀) := hint'.integral_prod_left
  have hρnn : ∀ y, 0 ≤ spatialDensity f₀ y := spatialDensity_nonneg hf.1
  have hone : ∫ x, spatialDensity f₀ x = 1 := by
    rw [← hf.2.2]
    exact (integral_prod f₀ hint').symm
  set K0 := truncKernel s 1 (0 : Pos d) with hK0
  obtain ⟨hT, -⟩ := integrable_tailKernel (d := d) hs hsd one_pos
  set T := ∫ y : Pos d, tailKernel s 1 ‖y‖ with hTdef
  have hTx : ∀ x : Pos d, Integrable fun y => tailKernel s 1 ‖x - y‖ := fun x =>
    hT.comp_sub_left x
  have hg : ∀ x : Pos d, Integrable fun y =>
      K0 * spatialDensity f₀ y + M * tailKernel s 1 ‖x - y‖ := fun x =>
    (hρi.const_mul K0).add ((hTx x).const_mul M)
  have hVm := measurable_rieszPotential (d := d) hs
  have hb : ∀ x : Pos d, ∀ᵐ y : Pos d, ‖rieszPotential s (x - y) * spatialDensity f₀ y‖ ≤
      K0 * spatialDensity f₀ y + M * tailKernel s 1 ‖x - y‖ := by
    intro x
    have hae : ∀ᵐ y : Pos d, y ≠ x := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    filter_upwards [hae] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    have e := rieszPotential_sub_truncKernel hs 1 hxy
    have h1 := truncKernel_le_zero hs 1 (x - y)
    have h2 := tailKernel_nonneg hs 1 ‖x - y‖
    have h3 : spatialDensity f₀ y ≤ M := hM y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszPotential_nonneg hs _) (hρnn y))]
    have hsplit : rieszPotential s (x - y) = truncKernel s 1 (x - y) + tailKernel s 1 ‖x - y‖ := by
      linarith
    rw [hsplit, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (hρnn y))
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3 h2)
  have hpb : ∀ x, ‖potP s f₀ x‖ ≤ K0 * 1 + M * T := fun x => by
    have h := norm_integral_le_of_norm_le (hg x) (hb x)
    rw [integral_add (hρi.const_mul K0) ((hTx x).const_mul M), integral_const_mul,
      integral_const_mul, hone,
      integral_sub_left_eq_self (fun y : Pos d => tailKernel s 1 ‖y‖) volume x] at h
    exact h
  refine ⟨?_, K0 * 1 + M * T, (norm_nonneg (potP s f₀ 0)).trans (hpb 0), ?_⟩
  · have hpair : Measurable fun P : Pos d × Pos d =>
        rieszPotential s (P.1 - P.2) * spatialDensity f₀ P.2 :=
      (hVm.comp (measurable_fst.sub measurable_snd)).mul (hρm.comp measurable_snd)
    exact (hpair.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · intro x
    rw [← Real.norm_eq_abs]
    exact hpb x

end KineticRiesz.Impl.LaneH.GibbsUltra
