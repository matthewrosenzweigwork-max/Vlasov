module
public import KineticRiesz.Ext.KRField.Moments
public import KineticRiesz.Frozen.LaneE.CenterSecond
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

private theorem jointOfRows {d : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {b : Phase d → Phase d → Pos d} (hm : Measurable (Function.uncurry b))
    {A : ℝ≥0∞} (hb : ∀ z, eLpNorm (b z) 2 μ ≤ A) :
    eLpNorm (Function.uncurry b) 2 (μ.prod μ) ≤ A := by
  have he (z : Phase d) :
      ∫⁻ y, ‖b z y‖ₑ ^ (2:ℝ) ∂μ ≤ A ^ (2:ℝ) := by
    have hz : Measurable (b z) := hm.comp measurable_prodMk_left
    have h := hb z
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      hz.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at h
    simpa only [ENNReal.rpow_inv_rpow (show (2:ℝ) ≠ 0 by norm_num)] using
      ENNReal.rpow_le_rpow h (show (0:ℝ) ≤ 2 by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    hm.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
    lintegral_prod _ (hm.enorm.pow_const (2:ℝ)).aemeasurable]
  refine (ENNReal.rpow_le_rpow (lintegral_mono he) (by positivity : 0 ≤ (2:ℝ)⁻¹)).trans ?_
  rw [lintegral_const, measure_univ, mul_one, ENNReal.rpow_rpow_inv (by norm_num)]

theorem centerRows {d : ℕ} {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    (B : Phase d → Phase d → Pos d) {L : ℝ≥0} (hB : LipschitzWith L (Function.uncurry B))
    {C : ℝ} (hbd : ∀ z z', ‖B z z'‖ ≤ C) {A : ℝ≥0∞}
    (hrow : ∀ z, eLpNorm (B z) 2 (densMeas ρ) +
      eLpNorm (fun z' => B z' z) 2 (densMeas ρ) ≤ A) :
    let μ := densMeas ρ
    let b := centerSecond ρ B
    (∀ z, Integrable (fun z' => ρ z' • B z z')) ∧
    AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) ∧
    (∀ z, AEStronglyMeasurable (b z) μ ∧ AEStronglyMeasurable (fun z' => b z' z) μ) ∧
    (∀ z, eLpNorm (b z) 2 μ + eLpNorm (fun z' => b z' z) 2 μ ≤ 4*A) ∧
    eLpNorm (Function.uncurry b) 2 (μ.prod μ) ≤ 4*A := by
  intro μ b
  haveI : IsProbabilityMeasure μ := densMeas_isProbabilityMeasure' hρ
  have hm := hB.continuous.measurable
  have hr (z : Phase d) : Measurable (B z) := hm.comp measurable_prodMk_left
  have hi (z : Phase d) : Integrable (fun y => ρ y • B z y) := by
    refine (hρ.2.1.mul_const C).mono'
      (hρ.2.1.aestronglyMeasurable.smul (hr z).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρ.1 y)]
    exact mul_le_mul_of_nonneg_left (hbd z y) (hρ.1 y)
  let g (z : Phase d) := ∫ y, B z y ∂μ
  have hg : Measurable g := hm.stronglyMeasurable.integral_prod_right.measurable
  have he (z : Phase d) : g z = ∫ y, ρ y • B z y := by
    unfold g μ densMeas
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.2.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ENNReal.toReal_ofReal (hρ.1 y)]
  have hb : b = fun z y => B z y - g z := by
    funext z y
    rw [he]
    rfl
  have hb' : Measurable (Function.uncurry b) := by
    rw [hb]
    exact hm.sub (hg.comp measurable_fst)
  have h₁ (z : Phase d) : eLpNorm (B z) 2 μ ≤ A :=
    le_trans le_self_add (hrow z)
  have h₂ (z : Phase d) : eLpNorm (fun y => B y z) 2 μ ≤ A :=
    le_trans le_add_self (hrow z)
  have hgb (z : Phase d) : ‖g z‖ₑ ≤ A := by
    refine (enorm_integral_le_lintegral_enorm (B z) (μ := μ)).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm (hr z).aestronglyMeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (h₁ z)
  have hgc : eLpNorm g 2 μ ≤ A := by
    simpa using eLpNorm_le_of_ae_enorm_bound (p := 2) (μ := μ) hg.aestronglyMeasurable
      (Eventually.of_forall hgb)
  have hgr (z : Phase d) : eLpNorm (fun _ : Phase d => g z) 2 μ ≤ A := by
    simpa using eLpNorm_le_of_ae_enorm_bound (p := 2) (μ := μ)
      (f := fun _ : Phase d => g z) aestronglyMeasurable_const (Eventually.of_forall fun _ => hgb z)
  have hc (z : Phase d) :
      eLpNorm (b z) 2 μ + eLpNorm (fun y => b y z) 2 μ ≤ 4 * A := by
    rw [hb]
    calc
      _ ≤ (A + A) + (A + A) := add_le_add
        ((eLpNorm_sub_le (f := B z) (g := fun _ => g z) one_le_two).trans
          (add_le_add (h₁ z) (hgr z)))
        ((eLpNorm_sub_le (f := fun y => B y z) (g := g) one_le_two).trans
          (add_le_add (h₂ z) hgc))
      _ = _ := by rw [← two_mul, ← two_mul, ← mul_assoc]; norm_num
  refine ⟨hi, hb'.aestronglyMeasurable, fun z =>
    ⟨(hb'.comp measurable_prodMk_left).aestronglyMeasurable,
      (hb'.comp measurable_prodMk_right).aestronglyMeasurable⟩, hc,
    jointOfRows hb' (fun z => le_trans le_self_add (hc z))⟩

#print axioms centerRows
end KineticRiesz.Pro.Fluct
