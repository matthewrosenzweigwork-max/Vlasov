module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyDominated
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyKernel

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]

/-- A capped change of reference costs at most the log of the exact density
cap, even when the old reference's llr is not a priori integrable. -/
theorem klDiv_ref_upper_of_domination (P Q S : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    {A : ℝ} (hA : 1 ≤ A) (hdom : Q ≤ ENNReal.ofReal A • S) :
    klDiv P S ≤ klDiv P Q + ENNReal.ofReal (Real.log A) := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hAlog : 0 ≤ Real.log A := Real.log_nonneg hA
  rw [klDiv_eq_iSup_measurable]
  refine iSup_le fun ψ => ?_
  let g := fun x => ψ.1 x - Real.log A
  have hg : IsBoundedTest g := by
    obtain ⟨hm,M,hM,hB⟩ := ψ.2
    exact ⟨hm.sub measurable_const,M+Real.log A,add_nonneg hM hAlog,
      fun x => (abs_sub (ψ.1 x) (Real.log A)).trans (by rw [abs_of_nonneg hAlog]; gcongr; exact hB x)⟩
  have hip := bounded_prob_integrable ψ.2 P
  have hiQ := bounded_prob_integrable (bounded_exp_test ψ.2) Q
  have hiS := bounded_prob_integrable (bounded_exp_test ψ.2) S
  have he : (∫ x, Real.exp (ψ.1 x) ∂Q) ≤ A*(∫ x, Real.exp (ψ.1 x) ∂S) := by
    have h := integral_mono_measure hdom (ae_of_all _ fun x => (Real.exp_pos (ψ.1 x)).le)
      (hiS.smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure,ENNReal.toReal_ofReal hApos.le,smul_eq_mul] at h
    exact h
  have heg : (∫ x, Real.exp (g x) ∂Q) = A⁻¹*(∫ x, Real.exp (ψ.1 x) ∂Q) := by
    have hEq (x : X) : Real.exp (g x) = A⁻¹*Real.exp (ψ.1 x) := by
      change Real.exp (ψ.1 x - Real.log A) = _
      rw [Real.exp_sub,Real.exp_log hApos,div_eq_inv_mul]
    simp_rw [hEq,integral_const_mul]
  have hiGe : (∫ x, Real.exp (g x) ∂Q) ≤ ∫ x, Real.exp (ψ.1 x) ∂S := by
    rw [heg]
    exact (mul_le_mul_of_nonneg_left he (inv_nonneg.2 hApos.le)).trans_eq (by rw [← mul_assoc,inv_mul_cancel₀ hApos.ne',one_mul])
  have hMean : (∫ x, g x ∂P) = (∫ x, ψ.1 x ∂P)-Real.log A := by
    unfold g
    rw [integral_sub hip (integrable_const _),integral_const,probReal_univ,one_smul]
  have hE : entropyScore P S ψ.1 ≤ entropyScore P Q g + Real.log A := by
    unfold entropyScore
    rw [hMean]; linarith
  exact ((ENNReal.ofReal_le_ofReal hE).trans ENNReal.ofReal_add_le).trans
    (add_le_add_left (score_le_klDiv (μ:=P) (ν:=Q) hg) _)

/-- When the original configuration is supported on the flat part of the
cutoff, the reference-change cost is exactly its log normalization. -/
theorem klDiv_ref_shift_of_constant (P Q S : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (hKL : klDiv P Q ≠ ∞) (hQS : Q ≪ S) {a : ℝ}
    (h : ∀ᵐ z ∂P, llr Q S z = a) :
    klDiv P S = ENNReal.ofReal ((klDiv P Q).toReal+a) := by
  obtain ⟨hPQ,hi⟩ := klDiv_ne_top_iff.1 hKL
  have hEq : llr Q S =ᵐ[P] (fun _ => a) := h
  have hI : Integrable (llr Q S) P := (integrable_const a).congr hEq.symm
  have hh := llr_three_measures hPQ hQS
  have hSum : (∫ z, (llr P Q+llr Q S) z ∂P) = (∫ z, llr P Q z ∂P)+(∫ z,llr Q S z ∂P) :=
    integral_add hi hI
  rw [klDiv_of_ac_of_integrable (hPQ.trans hQS) ((hi.add hI).congr hh.symm),
    integral_congr_ae hh,hSum,integral_congr_ae hEq,integral_const,probReal_univ,one_smul,
    measureReal_def,measure_univ,ENNReal.toReal_one,add_sub_cancel_right]
  have he : klDiv P Q = ENNReal.ofReal (∫ z, llr P Q z ∂P) := by
    rw [klDiv_of_ac_of_integrable hPQ hi]
    simp [measureReal_def]
  have hn : 0 ≤ ∫ z, llr P Q z ∂P := by
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,add_sub_cancel_right] using
      integral_llr_add_sub_measure_univ_nonneg hPQ hi
  rw [he,ENNReal.toReal_ofReal hn]

end KineticRiesz.Impl.LaneH.SlowUltra
