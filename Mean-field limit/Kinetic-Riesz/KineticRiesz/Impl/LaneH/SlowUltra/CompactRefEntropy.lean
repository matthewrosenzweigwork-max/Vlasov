module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactReference

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff
variable {d N : ℕ} {f : Phase d → ℝ} {K : Set (Phase d)}

theorem CutReference.weight_measurable (A : CutReference f K) :
    Measurable (fun Z : Config d N => ENNReal.ofReal (prodDensity A.χ Z/A.a^N)) :=
  ((Finset.measurable_prod _ (fun i _ => A.hχc.continuous.measurable.comp
    (measurable_pi_apply i))).div_const _).ennreal_ofReal

theorem CutReference.le_weight (A : CutReference f K) (Z : Config d N) :
    prodDensity A.χ Z / A.a^N ≤ (A.a^N)⁻¹ := by
  have hh : prodDensity A.χ Z ≤ 1 := by
    unfold prodDensity
    calc
      _ ≤ ∏ _ : Fin N, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => (A.hχ01 (Z i)).1) (fun i _ => (A.hχ01 (Z i)).2)
      _ = 1 := by simp
  simpa only [one_div] using div_le_div_of_nonneg_right hh (pow_nonneg A.ha.le _)

theorem CutReference.prodLaw_dom (A : CutReference f K) (hf : IsProbDensity f) (hfm : Measurable f) :
    prodLaw A.q N ≤ ENNReal.ofReal ((A.a^N)⁻¹) • prodLaw f N := by
  rw [A.prodLaw_shape hf hfm,← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun Z => ENNReal.ofReal_le_ofReal (A.le_weight Z))

theorem CutReference.shift_cost_nonneg (A : CutReference f K) :
    0 ≤ Real.log ((A.a^N)⁻¹) :=
  Real.log_nonneg ((one_le_inv₀ (pow_pos A.ha _)).2 (pow_le_one₀ A.ha.le A.ha1))

theorem CutReference.klDiv_offset (A : CutReference f K) (hf : IsProbDensity f) (hfm : Measurable f)
    (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (hPK : ∀ᵐ Z ∂P, Z ∈ everyLabel N K) (hKL : klDiv P (prodLaw A.q N) ≠ ⊤) :
    klDiv P (prodLaw f N) =
      klDiv P (prodLaw A.q N) + ENNReal.ofReal (Real.log ((A.a^N)⁻¹)) := by
  have hQ := LaneE.prodLaw_isProbabilityMeasure (isProbDensity_of_isCcProbDensity A.hq) N
  have hS := LaneE.prodLaw_isProbabilityMeasure hf N
  have hQS : prodLaw A.q N ≪ prodLaw f N := by
    rw [A.prodLaw_shape hf hfm]; exact withDensity_absolutelyContinuous _ _
  obtain ⟨hPQ,_⟩ := klDiv_ne_top_iff.1 hKL
  have hRN : (prodLaw A.q N).rnDeriv (prodLaw f N) =ᵐ[prodLaw f N]
      (fun Z => ENNReal.ofReal (prodDensity A.χ Z/A.a^N)) := by
    rw [A.prodLaw_shape hf hfm]
    exact Measure.rnDeriv_withDensity _ A.weight_measurable
  have hA : 0 ≤ Real.log ((A.a^N)⁻¹) := A.shift_cost_nonneg
  have hllr : ∀ᵐ Z ∂P, llr (prodLaw A.q N) (prodLaw f N) Z = Real.log ((A.a^N)⁻¹) := by
    filter_upwards [hPK,(hPQ.trans hQS).ae_le hRN] with Z hZ hz
    have he : prodDensity A.χ Z = 1 := by
      unfold prodDensity
      exact Finset.prod_eq_one (fun i _ => A.hχK (Z i) (hZ i))
    rw [llr,hz,he,one_div,ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg A.ha.le _))]
  rw [klDiv_ref_shift_of_constant P _ _ hKL hQS hllr,ENNReal.ofReal_add ENNReal.toReal_nonneg hA,
    ENNReal.ofReal_toReal hKL]

theorem CutReference.klDiv_upper (A : CutReference f K) (hf : IsProbDensity f) (hfm : Measurable f)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] :
    klDiv P (prodLaw f N) ≤
      klDiv P (prodLaw A.q N) + ENNReal.ofReal (Real.log ((A.a^N)⁻¹)) := by
  have hQ := LaneE.prodLaw_isProbabilityMeasure (isProbDensity_of_isCcProbDensity A.hq) N
  have hS := LaneE.prodLaw_isProbabilityMeasure hf N
  exact klDiv_ref_upper_of_domination P _ _ ((one_le_inv₀ (pow_pos A.ha _)).2 (pow_le_one₀ A.ha.le A.ha1))
    (A.prodLaw_dom hf hfm)

theorem CutReference.klDiv_compare (A : CutReference f K) (hf : IsProbDensity f) (hfm : Measurable f)
    (P R : Measure (Config d N)) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hPK : ∀ᵐ Z ∂P, Z ∈ everyLabel N K) (hKL : klDiv P (prodLaw A.q N) ≠ ⊤) {δ : ℝ≥0∞}
    (hR : klDiv R (prodLaw A.q N) ≤ klDiv P (prodLaw A.q N) + δ) :
    klDiv R (prodLaw f N) ≤ klDiv P (prodLaw f N) + δ := by
  refine (A.klDiv_upper hf hfm R).trans ((add_le_add_left hR _).trans ?_)
  rw [A.klDiv_offset hf hfm P hPK hKL]
  exact le_of_eq (add_right_comm _ _ _)

end KineticRiesz.Impl.LaneH.SlowUltra
