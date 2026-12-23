module
public import KineticRiesz.Ext.KRReview.Sum

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}


theorem near_one {s r L c h B t C : ℝ} {M : ℝ≥0∞}
    (hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) (hrL : r ≤ L)
    (hB : 0 < B) (hc : 0 < c) (hh : 0 < h)
    {μ : Measure (Fin n → Param d)} [IsProbabilityMeasure μ]
    {ρ : Measure (Param d)} [IsProbabilityMeasure ρ]
    (hd : ∀ i l : Fin n, i ≠ l → μ.map (fun ω => (ω i,ω l)) ≤ (4 : ℝ≥0∞) • ρ.prod ρ)
    (hb : ∀ b : Fin 2, ρ.map (fun q => broken h q b t) ≤ M • volume)
    {F : (Fin n → Param d) → Config d (2 * n)} (hF : AEMeasurable F μ)
    (he : ∀ᵐ ω ∂μ, EndpointClose h t c B L ω (F ω))
    (hC : 0 ≤ C) (hcross : 4 * M * (∫⁻ x : Pos d, ENNReal.ofReal (crossCost s r x)) ≤ ENNReal.ofReal C) :
    ∫⁻ Z, nearMean s r L Z ∂(μ.map F) ≤ ENNReal.ofReal (((((2*n:ℕ):ℝ)^2)⁻¹) *
      (2^2 * (n * |gRad s (c*h)| + (n:ℝ)^2 * C))) := by
  have hm : ∀ i l : Fin (2*n), Measurable (fun Z : Config d (2*n) =>
      ENNReal.ofReal (nearError s r L (Z i,Z l))) := by
    intro i l
    have hp : Measurable (fun Z : Config d (2*n) => (Z i,Z l)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (((measurable_rieszPotential_diff (d := d) s).comp hp).sub
      ((measurable_potTr (d := d) s r L).comp hp)).abs
  apply near_sum_le s r L _ (abs_nonneg _) hC
  · intro i a b hab
    rw [lintegral_map' (hm _ _).aemeasurable hF]
    refine le_trans (b := ∫⁻ _ω, ENNReal.ofReal |gRad s (c*h)| ∂μ)
      (lintegral_mono_ae ?_) (by simp)
    filter_upwards [he] with ω hp
    exact ENNReal.ofReal_le_ofReal (abs_gRad_sub_clamp_le_within hs.le hr hr1 hrL
      (mul_pos hc hh) (hp.within i a b hab) (hp.diam _ _))
  · intro i l a b hil
    rw [lintegral_map' (hm _ _).aemeasurable hF]
    refine le_trans ?_ ((cost_pair (μ:=μ) (fun ω => ω i) (fun ω => ω l)
      (measurable_pi_apply i) (measurable_pi_apply l)
      (hd i l hil) a b (hb b) s r).trans hcross)
    apply lintegral_mono_ae
    filter_upwards [he] with ω hp
    exact ENNReal.ofReal_le_ofReal (cost_cross hs hr hr1 hrL hB hp i l a b hil)

theorem near_both (s r L : ℝ) {ν ν' : Measure (Config d (2*n))} {C : ℝ≥0∞}
    (hν : ∫⁻ Z, nearMean s r L Z ∂ν ≤ C) (hν' : ∫⁻ Z, nearMean s r L Z ∂ν' ≤ C) :
    ∫⁻ Z, nearMean s r L Z ∂(symmLaw (mixLaw ν ν')) ≤ C := by
  obtain ⟨hm, hp, -⟩ := nearField_functional_props (d:=d) (N:=2*n) s r L
  have hm' : Measurable (nearMean (d:=d) (N:=2*n) s r L) := hm
  rw [lintegral_symmLaw hm' hp, mixLaw, lintegral_smul_measure, smul_eq_mul,
    lintegral_add_measure]
  refine le_trans (mul_le_mul_right (add_le_add hν hν') _) ?_
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end KineticRiesz.Pro.Round

