module
public import KineticRiesz.Pro.ClassTrim
public import KineticRiesz.Impl.LaneE.CriterionHellinger

/-! Submeasure estimates for a conditioned sample. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneE.Criterion
attribute [local instance] phaseHaar configHaar

theorem product_condition {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → γ} (hF : Measurable F)
    (h : ∀ᵐ x ∂μ, ν.map (fun y => F (x,y)) ≤ ρ) : (μ.prod ν).map F ≤ ρ := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply hF hB, Measure.prod_apply (hF hB)]
  refine le_trans ?_ (show (∫⁻ _x, ρ B ∂μ) = ρ B by simp).le
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  have hh := hx B
  rw [Measure.map_apply (show Measurable (fun y => F (x,y)) from hF.comp measurable_prodMk_left) hB] at hh
  exact hh

theorem product_condition' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → γ} (hF : Measurable F)
    (h : ∀ᵐ y ∂ν, μ.map (fun x => F (x,y)) ≤ ρ) : (μ.prod ν).map F ≤ ρ := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply hF hB, Measure.prod_apply_symm (hF hB)]
  refine le_trans ?_ (show (∫⁻ _y, ρ B ∂ν) = ρ B by simp).le
  apply lintegral_mono_ae
  filter_upwards [h] with y hy
  have hh := hy B
  rw [Measure.map_apply (show Measurable (fun x => F (x,y)) from hF.comp measurable_prodMk_right) hB] at hh
  exact hh

variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {u c : ℝ}

theorem config_supported {P : Config d k → ℝ} (h : Measurable P) :
    ∀ᵐ x ∂configMeas P, P x ≠ 0 := by
  rw [configMeas,ae_withDensity_iff h.ennreal_ofReal]
  exact ae_of_all _ fun x hx he => hx (by simp [he])

theorem rep_supported {r : Phase d → ℝ} (h : Measurable r) (hr : IsProbDensity r) (n : ℕ) :
    ∀ᵐ x ∂prodLaw r n, ∀ i, r (x i) ≠ 0 := by
  have := restore_densMeas_isProb hr
  rw [ae_all_iff]
  intro i
  have h0 : ∀ᵐ x ∂densMeas r, r x ≠ 0 := by
    rw [densMeas,ae_withDensity_iff h.ennreal_ofReal]
    exact ae_of_all _ fun x hx he => hx (by simp [he])
  exact (measurePreserving_eval (fun _ : Fin n => densMeas r) i).quasiMeasurePreserving.ae h0

theorem above_floor {P : Measure (Config d k)} (hm : Measurable μ) (hp : IsProbDensity μ)
    {u : ℝ} (hu : 0 < u) {D : ℝ≥0∞} (hD : P ≤ D • volume)
    (h : ∀ᵐ Z ∂P, ∀ j, u ≤ μ (Z j)) :
    P ≤ (D * ((ENNReal.ofReal u)^k)⁻¹) • prodLaw μ k := by
  let B : Set (Config d k) := {Z | ∀ j, u ≤ μ (Z j)}
  have hB : MeasurableSet B := measurableSet_setOfPred.2
    (Measurable.forall fun j => measurableSet_setOfPred.1 (measurableSet_le measurable_const
      (hm.comp (measurable_pi_apply j))))
  apply Measure.le_iff.mpr
  intro A hA
  rw [prodLaw_eq_withDensity hp, Measure.smul_apply, smul_eq_mul,withDensity_apply _ hA,
    mul_assoc]
  have hsub : P A ≤ (D • (volume : Measure (Config d k))) (A ∩ B) := by
    refine le_trans ?_ (hD (A ∩ B))
    rw [← Measure.restrict_apply hA,Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ Z ∂P, Z ∈ B from h)]
  rw [Measure.smul_apply,smul_eq_mul] at hsub
  refine hsub.trans (mul_le_mul_right ?_ _)
  have h0 : (ENNReal.ofReal u)^k ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hu).ne'
  have ht : (ENNReal.ofReal u)^k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    _ = ((ENNReal.ofReal u)^k)⁻¹ * (∫⁻ _Z in A ∩ B, (ENNReal.ofReal u)^k) := by
      rw [setLIntegral_const, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht,one_mul]
    _ ≤ _ := by
      refine mul_le_mul_right ?_ _
      refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono (show A ∩ B ⊆ A from inter_subset_left) le_rfl) le_rfl)
      refine setLIntegral_mono' (hA.inter hB) fun z hz => ?_
      rw [← ENNReal.ofReal_pow hu.le, show u^k = ∏ _j : Fin k, u by simp]
      exact ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun _ _ => hu.le) (fun j _ => hz.2 j))

end KineticRiesz.Pro.Class
