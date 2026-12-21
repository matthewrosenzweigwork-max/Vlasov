module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.LaneH.ObservedEntropy
public import KineticRiesz.Frozen.LaneH.ObservedGibbsEntropy
public import KineticRiesz.Frozen.LaneH.RoundX
public import KineticRiesz.Frozen.LaneH.RoundV
public import Mathlib.MeasureTheory.Function.Floor

/-! # Lane H checked helpers: the `observed` node of pr:gibbs (l.8381-8411), abstract part
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
Imports lane H's FROZEN definitions (`gibbsRef`, `observedEntropy`, `observedGibbsEntropy`, FREEZE-3).
The filled law `Q̂ = P₀ · R(D^N)` with `R = d(D^N)_#Q / d(D^N)_#P₀` (l.8389-8399): its observation law is
`(D^N)_#Q`, `H(Q̂|P₀) = H((D^N)_#Q | (D_#f₀)^{⊗N})` (l.8400-8404), and data processing gives
`H((D^N)_#Q | (D^N)_#Γ) ≤ H(Q̂|Γ)` (l.8407-8411). The energy step `E_{Q̂} 𝒟_N = o(N)` (l.8381-8406) is
construction-specific and not part of this file. -/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneH

open MeasureTheory Filter Topology InformationTheory KineticRiesz
open scoped ENNReal NNReal

section Fill

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The filled law `P · R(T)`, `R = d(T_#μ)/d(T_#P)` (l.8389-8399). -/
@[expose] noncomputable def fillLaw (P : Measure α) (T : α → β) (μ : Measure α) : Measure α :=
  P.withDensity fun a => (μ.map T).rnDeriv (P.map T) (T a)

variable {P μ : Measure α} {T : α → β}

theorem map_fillLaw [SigmaFinite (P.map T)] [SigmaFinite (μ.map T)] (hT : Measurable T)
    (hac : μ.map T ≪ P.map T) : (fillLaw P T μ).map T = μ.map T := by
  ext B hB
  rw [Measure.map_apply hT hB, fillLaw, withDensity_apply _ (hT hB),
    ← setLIntegral_map hB (Measure.measurable_rnDeriv _ _) hT, ← withDensity_apply _ hB,
    Measure.withDensity_rnDeriv_eq _ _ hac]

theorem fillLaw_ac : fillLaw P T μ ≪ P := withDensity_absolutelyContinuous _ _

theorem isProbabilityMeasure_fillLaw [SigmaFinite (P.map T)] [IsProbabilityMeasure μ]
    (hT : Measurable T) (hac : μ.map T ≪ P.map T) : IsProbabilityMeasure (fillLaw P T μ) := by
  constructor
  have h := congrArg (fun ν : Measure β => ν Set.univ) (map_fillLaw hT hac)
  simp only [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ] at h
  exact h

theorem llr_fillLaw [SigmaFinite P] (hT : Measurable T) :
    llr (fillLaw P T μ) P =ᵐ[fillLaw P T μ] fun a => llr (μ.map T) (P.map T) (T a) := by
  have hm : Measurable fun a => (μ.map T).rnDeriv (P.map T) (T a) :=
    (Measure.measurable_rnDeriv _ _).comp hT
  filter_upwards [fillLaw_ac.ae_le (Measure.rnDeriv_withDensity P hm)] with a ha
  rw [llr, llr, fillLaw, ha]

/-- `H(Q̂|P) = H(T_#μ | T_#P)` (l.8400-8404). -/
theorem klDiv_fillLaw [IsProbabilityMeasure P] [IsProbabilityMeasure μ] (hT : Measurable T)
    (hac : μ.map T ≪ P.map T) : klDiv (fillLaw P T μ) P = klDiv (μ.map T) (P.map T) := by
  have := isProbabilityMeasure_fillLaw (μ := μ) hT hac
  have hmap := map_fillLaw hT hac
  have hmT : AEMeasurable T (fillLaw P T μ) := hT.aemeasurable
  have hsm : AEStronglyMeasurable (llr (μ.map T) (P.map T)) ((fillLaw P T μ).map T) :=
    (measurable_llr _ _).aestronglyMeasurable
  have hiff : Integrable (llr (fillLaw P T μ) P) (fillLaw P T μ) ↔
      Integrable (llr (μ.map T) (P.map T)) (μ.map T) := by
    have h := integrable_map_measure hsm hmT
    rw [hmap] at h
    rw [integrable_congr (llr_fillLaw hT)]
    exact h.symm
  have hint : ∫ a, llr (fillLaw P T μ) P a ∂(fillLaw P T μ) =
      ∫ y, llr (μ.map T) (P.map T) y ∂(μ.map T) := by
    have h := integral_map hmT hsm
    rw [hmap] at h
    rw [integral_congr_ae (llr_fillLaw hT)]
    exact h.symm
  by_cases hI : Integrable (llr (μ.map T) (P.map T)) (μ.map T)
  · rw [klDiv_of_ac_of_integrable fillLaw_ac (hiff.mpr hI), klDiv_of_ac_of_integrable hac hI, hint]
    simp
  · rw [klDiv_of_not_integrable (fun h => hI (hiff.mp h)), klDiv_of_not_integrable hI]

/-- Data processing through the fill (l.8407-8411). -/
theorem klDiv_map_le_fillLaw [SigmaFinite (P.map T)] [IsProbabilityMeasure μ]
    (Γ : Measure α) [IsFiniteMeasure Γ] (hT : Measurable T) (hac : μ.map T ≪ P.map T) :
    klDiv (μ.map T) (Γ.map T) ≤ klDiv (fillLaw P T μ) Γ := by
  have := isProbabilityMeasure_fillLaw (μ := μ) hT hac
  rw [← map_fillLaw hT hac]
  exact klDiv_map_le _ _ hT

end Fill

/-- `Γ_{N,β}` is a probability measure when `0 < Z_{N,β} < ∞`. -/
theorem isProbabilityMeasure_gibbsRef {d N : ℕ} {s β : ℝ} {f₀ : Phase d → ℝ}
    (h0 : partitionFn s N f₀ β ≠ 0) (htop : partitionFn s N f₀ β ≠ ⊤) :
    IsProbabilityMeasure (gibbsRef s N f₀ β) := by
  constructor
  rw [gibbsRef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr h0)]
  exact ENNReal.mul_inv_cancel h0 htop

/-- The `observed` node, abstract part (proof of pr:gibbs, l.8389-8411): if the observed entropy
`H((D^N)_#μ | (D_#f₀)^{⊗N})` is finite, the filled law `Q̂ = fillLaw P₀ D^N μ` is a probability measure with
`(D^N)_#Q̂ = (D^N)_#μ`, `H(Q̂|P₀) = observedEntropy D μ f₀`, and for `0 < Z_{N,β} < ∞`,
`observedGibbsEntropy s D μ f₀ β ≤ H(Q̂|Γ_{N,β})`. -/
theorem observed_fill {d N : ℕ} {s β : ℝ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    {D : Phase d → Phase d} (hD : Measurable D) (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hobs : observedEntropy D μ f₀ ≠ ⊤) :
    let T : Config d N → Config d N := fun Z i => D (Z i)
    IsProbabilityMeasure (fillLaw (prodLaw f₀ N) T μ) ∧
      (fillLaw (prodLaw f₀ N) T μ).map T = μ.map T ∧
      klDiv (fillLaw (prodLaw f₀ N) T μ) (prodLaw f₀ N) = observedEntropy D μ f₀ ∧
      (partitionFn s N f₀ β ≠ 0 → partitionFn s N f₀ β ≠ ⊤ →
        observedGibbsEntropy s D μ f₀ β ≤ klDiv (fillLaw (prodLaw f₀ N) T μ) (gibbsRef s N f₀ β)) := by
  intro T
  have hdm : IsProbabilityMeasure (densMeas f₀) := by
    obtain ⟨hnn, hint, hone⟩ := hf
    constructor
    rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), hone,
      ENNReal.ofReal_one]
  have hP : IsProbabilityMeasure (prodLaw f₀ N) := by
    unfold prodLaw
    infer_instance
  have hT : Measurable T := by
    unfold T
    fun_prop
  have hpi : (prodLaw f₀ N).map T = Measure.pi fun _ : Fin N => (densMeas f₀).map D := by
    unfold prodLaw T
    exact Measure.pi_map_pi (fun _ => hD.aemeasurable)
  have hobs' : observedEntropy D μ f₀ = klDiv (μ.map T) ((prodLaw f₀ N).map T) := by
    rw [observedEntropy, hpi]
  have hac : μ.map T ≪ (prodLaw f₀ N).map T := (klDiv_ne_top_iff.mp (hobs' ▸ hobs)).1
  refine ⟨isProbabilityMeasure_fillLaw hT hac, map_fillLaw hT hac,
    (klDiv_fillLaw hT hac).trans hobs'.symm, fun h0 htop => ?_⟩
  have := isProbabilityMeasure_gibbsRef h0 htop
  exact klDiv_map_le_fillLaw (gibbsRef s N f₀ β) hT hac

/-! ## Measurability of the rounding maps `D^x_u`, `D^v_u` (l.6903-6907), used for `observed_fill` -/

theorem measurable_lastCoord {d : ℕ} : Measurable (lastCoord (d := d)) := by
  unfold lastCoord
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)
  · exact measurable_const

theorem measurableSet_roundedIndex {d : ℕ} (Iplus : Finset (Fin d)) (j : Fin d) :
    MeasurableSet {z : Phase d | roundedIndex Iplus z.2 j} := by
  unfold roundedIndex
  by_cases hj : j.val = d - 1
  · simp [hj]
  · by_cases hI : j ∈ Iplus
    · simp only [hj, hI, ne_eq, not_false_eq_true, true_iff, true_and]
      exact measurableSet_le measurable_const (measurable_lastCoord.comp measurable_snd)
    · simp only [hj, hI, ne_eq, not_false_eq_true, false_iff, true_and, not_le]
      exact measurableSet_lt (measurable_lastCoord.comp measurable_snd) measurable_const

theorem measurable_roundX {d : ℕ} (Iplus : Finset (Fin d)) (u : ℝ) :
    Measurable (roundX (d := d) Iplus u) := by
  have hc : ∀ j : Fin d, Measurable fun x : Pos d => x j := fun j =>
    (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)
  unfold roundX
  refine Measurable.prodMk ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j => ?_))
    measurable_snd
  classical
  exact Measurable.ite (measurableSet_roundedIndex Iplus j)
    (measurable_const.mul ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (((hc j).comp measurable_fst).div_const u).floor))
    ((hc j).comp measurable_fst)

theorem measurable_roundV {d : ℕ} (Iplus : Finset (Fin d)) (u : ℝ) :
    Measurable (roundV (d := d) Iplus u) := by
  have hc : ∀ j : Fin d, Measurable fun x : Pos d => x j := fun j =>
    (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)
  unfold roundV
  refine Measurable.prodMk measurable_fst
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j => ?_))
  classical
  exact Measurable.ite (measurableSet_roundedIndex Iplus j)
    (measurable_const.mul ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (((hc j).comp measurable_snd).div_const u).floor))
    ((hc j).comp measurable_snd)

end KineticRiesz.LaneH
