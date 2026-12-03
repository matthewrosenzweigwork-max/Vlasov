import Mathlib
import TerminalFieldCoulomb.Frozen.IsStandardLaunch
import TerminalFieldCoulomb.Existence.Basic

/-!
# The initial sample starts collision-free a.s. (supporting estimate `wellposed_full`, SOURCE_GAP note)

The positions `X₀ᵢ` are independent with an absolutely continuous joint law on phase space, so
`P(X₀ᵢ = X₀ⱼ) = 0` for `i ≠ j`.  (Only the law `densityLaw f₀` and independence are used.)
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Position component of a phase point. -/
def posOf (z : Phase) : Space := (WithLp.ofLp z).1

theorem measurable_posOf : Measurable posOf :=
  measurable_fst.comp (WithLp.measurable_ofLp 2 (Space × Space))

theorem volume_posOf_eq (a : Space) : volume {z : Phase | posOf z = a} = 0 := by
  have h := (WithLp.volume_preserving_ofLp (U := Space) (V := Space)).measure_preimage
    (s := ({a} : Set Space) ×ˢ (univ : Set Space))
    ((measurableSet_singleton a).prod MeasurableSet.univ).nullMeasurableSet
  have e : (WithLp.ofLp ⁻¹' (({a} : Set Space) ×ˢ (univ : Set Space)) : Set Phase) =
      {z : Phase | posOf z = a} := by
    ext z; simp [posOf]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

theorem densityLaw_posOf_eq (f₀ : Phase → ℝ) (a : Space) :
    densityLaw f₀ {z : Phase | posOf z = a} = 0 :=
  withDensity_absolutelyContinuous _ _ (volume_posOf_eq a)

/-- Under the standard launch, two distinct particles start at distinct positions a.s. -/
theorem measure_pos_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space}
    {W : Fin N → ℝ≥0 → Ω → Space} (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {i j : Fin N}
    (hij : i ≠ j) : P {ω | X₀ ω i = X₀ ω j} = 0 := by
  obtain ⟨hm, -, -, -, hlaw, hind, -⟩ := hL
  set Z : Fin N → Ω → Phase := fun i ω => phase (X₀ ω i) (V₀ ω i) with hZ
  have hZm : ∀ i, Measurable (Z i) := by
    intro i
    have h1 : Measurable fun ω => X₀ ω i := (measurable_pi_apply i).comp (measurable_fst.comp hm)
    have h2 : Measurable fun ω => V₀ ω i := (measurable_pi_apply i).comp (measurable_snd.comp hm)
    exact (WithLp.measurable_toLp 2 (Space × Space)).comp (h1.prodMk h2)
  have hI : IndepFun (Z i) (Z j) P := hind.indepFun hij
  have : IsProbabilityMeasure (densityLaw f₀) := by
    rw [← (hlaw i).map_eq]; infer_instance
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hZm i).aemeasurable
    (hZm j).aemeasurable).1 hI
  rw [(hlaw i).map_eq, (hlaw j).map_eq] at hmap
  set D : Set (Phase × Phase) := {p | posOf p.1 = posOf p.2} with hD
  have hDm : MeasurableSet D :=
    measurableSet_eq_fun (measurable_posOf.comp measurable_fst)
      (measurable_posOf.comp measurable_snd)
  have e : {ω | X₀ ω i = X₀ ω j} = (fun ω => (Z i ω, Z j ω)) ⁻¹' D := by
    ext ω; simp [hD, hZ, posOf, phase]
  rw [e, ← Measure.map_apply ((hZm i).prodMk (hZm j)) hDm, hmap,
    Measure.prod_apply hDm]
  have : ∀ z : Phase, densityLaw f₀ (Prod.mk z ⁻¹' D) = 0 := by
    intro z
    have e2 : Prod.mk z ⁻¹' D = {z' : Phase | posOf z' = posOf z} := by
      ext z'; simp [hD, eq_comm]
    rw [e2]; exact densityLaw_posOf_eq f₀ _
  simp [this]

/-- Under the standard launch, the initial positions are a.s. pairwise distinct. -/
theorem ae_noColl_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space}
    {W : Fin N → ℝ≥0 → Ω → Space} (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    ∀ᵐ ω ∂P, ((X₀ ω, V₀ ω) : PS N) ∈ noColl N := by
  have h : ∀ i j : Fin N, ∀ᵐ ω ∂P, i ≠ j → X₀ ω i ≠ X₀ ω j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · have := measure_pos_eq_zero hL hij
      rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) this
      simp only [Set.mem_ofPred_eq, not_imp, not_not] at hω
      exact hω.2
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with ω hω
  exact fun i j hij => hω i j hij

end TerminalFieldCoulomb.Existence
