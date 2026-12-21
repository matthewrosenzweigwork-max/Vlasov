module

public import KineticRiesz.LaneG.FailureDisjoint
public import KineticRiesz.Impl.LaneC.FailIII.PosOne
public import KineticRiesz.LaneG.FailureDataReg

/-!
# th:failure, F20-main (a), triples (`d = 1`): `S`-disjointness of the support of `f°`

Triples analogue of `FailureDisjoint.failF_hdisj`. For `d = 1` (`IsFailData`, `IsFailData1Reg`), every point of
`tsupport (failF δ s)` has `x + v = C + P + u` with `‖C‖ ≤ ρC`, `‖P‖ ≤ ρP` and `u` one of the limiting incoming
velocities `U₋(Y)_a`, `Y ∈ tsupport χ` (`FailIII.triUSet`, compact under `IsFailData1Reg`); `failUSupport δ s` at `d = 1` is
exactly that set, so the disjointness clause of `IsFailData` gives the hypothesis `hdisj` of F19c. Unconditional (premises
`IsFailData`, `IsFailData1Reg`). Author G; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open scoped Pointwise

theorem triUSet_subset_failUSupport {s : ℝ} (δ : FailData 1) :
    KineticRiesz.Impl.LaneC.FailIII.triUSet δ s ⊆ failUSupport δ s := by
  intro u hu
  obtain ⟨a, Y, hY, rfl⟩ := Set.mem_iUnion.1 hu
  simp only [failUSupport, show ¬ (2 ≤ 1) by omega, ite_false]
  exact ⟨Y, hY, a, rfl⟩

theorem tsupport_failF_subset_triple {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hreg : IsFailData1Reg 1 s δ) :
    tsupport (failF δ s) ⊆ Metric.closedBall (0 : Pos 1) δ.ρC ×ˢ
      (Metric.closedBall (0 : Pos 1) δ.ρP + KineticRiesz.Impl.LaneC.FailIII.triUSet δ s) := by
  have hK := KineticRiesz.Impl.LaneC.FailIII.isCompact_triUSet hδ hreg
  obtain ⟨-, -, -, -, -, hrC0, -, hrP0, -, -, -, -, -⟩ := hδ
  refine closure_minimal (fun z hz => ?_)
    (((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).add hK)).isClosed)
  rw [Function.mem_support, KineticRiesz.Impl.LaneC.FailIII.failF_one] at hz
  have hC : δ.rC ‖z.1‖ ≠ 0 := left_ne_zero_of_mul hz
  have hI := right_ne_zero_of_mul hz
  have hsum : ∑ a : Fin 3, ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y ≠ 0 :=
    right_ne_zero_of_mul hI
  obtain ⟨a, -, ha⟩ : ∃ a ∈ (Finset.univ : Finset (Fin 3)),
      ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y ≠ 0 := by
    by_contra h
    push Not at h
    exact hsum (Finset.sum_eq_zero h)
  obtain ⟨Y, hY⟩ : ∃ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (by simp [h])
  have hχY : δ.χ Y ≠ 0 := right_ne_zero_of_mul hY
  have hP : δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ ≠ 0 := left_ne_zero_of_mul hY
  refine ⟨?_, z.2 - tripleU s (meanZeroLift Y) a, ?_, tripleU s (meanZeroLift Y) a, ?_, by simp⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h; exact hC (hrC0 _ (le_of_lt (not_le.1 h)))
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h; exact hP (hrP0 _ (le_of_lt (not_le.1 h)))
  · exact Set.mem_iUnion.2 ⟨a, Y, subset_tsupport _ hχY, rfl⟩

/-- F20-main (a), triples: the hypothesis `hdisj` of F19c for `fc = failF δ s`, `d = 1`. -/
theorem failF_hdisj_triple {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hreg : IsFailData1Reg 1 s δ) :
    ∀ z ∈ tsupport (failF δ s), ∀ z' ∈ tsupport (failF δ s),
      z.1 + z.2 ≠ srcS 1 (z'.1 + z'.2) := by
  have hsub := tsupport_failF_subset_triple hδ hreg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hdisj, -⟩ := hδ
  intro z hz z' hz'
  obtain ⟨hz1, w, hw, u, hu, hz2⟩ := hsub hz
  obtain ⟨hz1', w', hw', u', hu', hz2'⟩ := hsub hz'
  rw [Metric.mem_closedBall, dist_zero_right] at hz1 hz1' hw hw'
  have e : z.1 + z.2 = z.1 + w + u := by rw [← hz2]; abel_nf
  have e' : z'.1 + z'.2 = z'.1 + w' + u' := by rw [← hz2']; abel_nf
  rw [e, e']
  exact hdisj _ _ _ _ u (triUSet_subset_failUSupport δ hu) u' (triUSet_subset_failUSupport δ hu')
    hz1 hz1' hw hw'

end KineticRiesz.Impl.LaneG.Failure
