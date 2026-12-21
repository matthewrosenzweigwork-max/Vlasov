module

public import KineticRiesz.Impl.LaneC.UniformRows
public import KineticRiesz.Impl.LaneC.PartitionSplit

/-! The power kernel requires no compact support. Only for the logarithm do
we choose a bounded representative of the position map, agreeing almost surely. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Radial
open MeasureTheory Real Set Filter
open KineticRiesz.Impl.LaneC.Elimination
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : ℕ} {ρ : Measure (Space d)} [IsProbabilityMeasure ρ] {s δ : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem position_version {posMap₀ : X → Space d} (hm : Measurable posMap₀)
    (hposMap₀ : μ.map posMap₀ = ρ)
    (hlog : s = 0 → ∃ R : ℝ, ∀ᵐ x ∂ρ, ‖x‖ ≤ R) :
    ∃ posMap : X → Space d, Measurable posMap ∧ μ.map posMap = ρ ∧ posMap =ᵐ[μ] posMap₀ ∧
      (s = 0 → ∃ R : ℝ, 0 ≤ R ∧ ∀ z, ‖posMap z‖ ≤ R) := by
  by_cases hs : s = 0
  · obtain ⟨R,hR⟩ := hlog hs
    let S := {z : X | ‖posMap₀ z‖ ≤ R}
    let posMap := S.indicator posMap₀
    have hmS : MeasurableSet S := measurableSet_le hm.norm measurable_const
    have HE : ∀ᵐ z ∂μ, ‖posMap₀ z‖ ≤ R := ae_of_ae_map hm.aemeasurable (by rwa [hposMap₀])
    have he : posMap =ᵐ[μ] posMap₀ := HE.mono fun z hz => indicator_of_mem (show z ∈ S from hz) _
    refine ⟨posMap,hm.indicator hmS,(Measure.map_congr he).trans hposMap₀,he,
      fun _ => ⟨max R 0, le_max_right _ _,fun z => ?_⟩⟩
    by_cases hz : z ∈ S
    · rw [show posMap z = posMap₀ z from indicator_of_mem hz _]
      exact le_trans (show ‖posMap₀ z‖ ≤ R from hz) (le_max_left _ _)
    · rw [show posMap z = 0 from indicator_of_notMem hz _,norm_zero]
      exact le_max_right _ _
  · exact ⟨posMap₀,hm,hposMap₀,EventuallyEq.rfl,fun h => (hs h).elim⟩

omit [MeasurableSpace X] in
theorem regular_bound (hδ : 0 < δ) (hs : 0 ≤ s) {posMap : X → Space d}
    (hlog : s = 0 → ∃ R : ℝ, 0 ≤ R ∧ ∀ z, ‖posMap z‖ ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y, |low s δ (posMap x) (posMap y)| ≤ D := by
  rcases hs.eq_or_lt with h | h
  · subst s
    obtain ⟨R,hR,hx⟩ := hlog rfl
    refine ⟨1 + |Real.log δ| + |Real.log ((R+R)^2+δ)|,by positivity,fun x y => ?_⟩
    have H : ‖posMap x-posMap y‖ ≤ R + R :=
      (norm_sub_le _ _).trans (add_le_add (hx x) (hx y))
    have h1 := Real.log_le_log hδ (le_add_of_nonneg_left (sq_nonneg ‖posMap x-posMap y‖))
    have h2 := Real.log_le_log (show 0 < ‖posMap x-posMap y‖ ^ 2 + δ by positivity)
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) H 2) le_rfl)
    rw [low,ite_eq_left rfl,abs_le]
    constructor <;> linarith [abs_nonneg (Real.log δ),neg_le_abs (Real.log δ),
      abs_nonneg (Real.log ((R+R)^2+δ)),le_abs_self (Real.log ((R+R)^2+δ))]
  · refine ⟨s⁻¹ * δ ^ (-(s/2)),by positivity,fun x y => ?_⟩
    rw [low,ite_eq_right h.ne',abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ (le_add_of_nonneg_left (sq_nonneg _)) (by linarith))
      (by positivity)

def lo (s δ : ℝ) (posMap : X → Space d) (x y : X) := low s δ (posMap x) (posMap y)

def hi (s δ : ℝ) (posMap : X → Space d) (x y : X) := gap s δ ‖posMap x - posMap y‖

theorem split_rows {posMap : X → Space d} (hm : Measurable posMap) (hposMap : μ.map posMap = ρ)
    {M : ℝ≥0∞} (hρ : ρ ≤ M • volume) (hM : M ≠ ∞)
    (hs : 0 ≤ s) (hsd : s < (d : ℝ) / 2)
    (hlog : s = 0 → ∃ R : ℝ, 0 ≤ R ∧ ∀ z, ‖posMap z‖ ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ D : ℝ, 0 < δ ∧ Rows μ (lo s δ posMap) D ∧ (∀ x, lo s δ posMap x x ≤ D) ∧
      Rows μ (hi s δ posMap) ε ∧ (∀ x y, 0 ≤ hi s δ posMap x y) := by
  obtain ⟨δ,hδ,hhi⟩ := gap_rows posMap hm hposMap hρ hM hs hsd hε
  obtain ⟨D,hD,hlo⟩ := regular_bound hδ hs hlog
  refine ⟨δ,D,hδ,Rows.bounded hD ?_ ?_ hlo,fun x => le_of_abs_le (hlo x x),hhi,?_⟩
  · change Measurable (fun w : X × X => low s δ (posMap w.1) (posMap w.2))
    unfold low
    by_cases hz : s = 0 <;> simp only [hz,ite_true,ite_false] <;> fun_prop
  · intro x y
    simp only [lo,low,norm_sub_rev (posMap x) (posMap y)]
  · intro x y
    exact (gap_rate hs hδ one_pos le_rfl (norm_nonneg _)).1

end KineticRiesz.Impl.LaneC.Radial
