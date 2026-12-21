module

public import KineticRiesz.Pro.ClassExitYoung

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz.Impl.LaneA.ThClass

variable {X : Type*} [MeasurableSpace X]

/-- Exit through a moving boundary, using the previous mesh time strictly
before stopping. The law estimate is needed only on the comparison interval. -/
theorem moving_exit_measure (ν : ℝ → Measure X) (Y : ℝ → X → X) (σ : X → ℝ)
    (B : ℝ → Set X) (E : Set X) {c A : ℝ≥0∞} {h T L : ℝ}
    (hh : 0 < h) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hY : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (Y t) ((ν 0).restrict {z | t < σ z}))
    (hlaw : ∀ t ∈ Icc (0 : ℝ) T, ((ν 0).restrict {z | t < σ z}).map (Y t) ≤ c • ν t)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, MeasurableSet (B t) ∧ ν t (B t) ≤ A)
    (hE : ∀ z ∈ E, z ∈ B 0 ∨ (0 < σ z ∧ σ z ≤ T ∧ ∃ f : ℝ → ℝ, f (σ z) ≤ 0 ∧
      (∀ a ∈ Icc 0 (σ z), ∀ b ∈ Icc 0 (σ z), |f a - f b| ≤ L * |a - b|) ∧
      ∀ t ∈ Ico 0 (σ z), f t ≤ L*h → Y t z ∈ B t)) :
    ν 0 E ≤ A + (⌈T/h⌉₊ : ℝ≥0∞) * (c * A) := by
  let F := fun t => (Y t ⁻¹' B t) ∩ {z | t < σ z}
  have hsub : E ⊆ B 0 ∪ ⋃ j ∈ Finset.range ⌈T/h⌉₊, F (j * h) := by
    intro z hz
    rcases hE z hz with h0 | ⟨hσ0, hσT, f, hf, hlip, hbad⟩
    · exact Or.inl h0
    · right
      obtain ⟨j, hj, _, hf'⟩ := exists_mesh_before hh hσ0 hlip hL hf
      rw [zero_add] at hf'
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_ceil.mpr ((lt_div_iff₀ hh).mpr
        (hj.trans_le hσT))), hbad _ ⟨by positivity, hj⟩ hf', hj⟩
  have hF : ∀ j ∈ Finset.range ⌈T/h⌉₊, ν 0 (F (j * h)) ≤ c * A := by
    intro j hj
    have ht : (j : ℝ) * h ∈ Icc 0 T := ⟨by positivity,
      ((lt_div_iff₀ hh).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hj))).le⟩
    refine (Measure.le_restrict_apply _ _).trans ?_
    rw [← Measure.map_apply_of_aemeasurable (hY _ ht) (hB _ ht).1]
    refine (Measure.le_iff'.mp (hlaw _ ht) _).trans ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (hB _ ht).2 _
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (hB 0 ⟨le_rfl,hT⟩).2 ?_))
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hF).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A simultaneous mesh for the cut-score and correction boundaries. -/
def movingBad {n : ℕ} (b r : ℝ) (H : Fin n → X → ℝ) (Q : X → ℝ) :=
  {z | ∃ i, H i z ≤ 2*b} ∪ {z | r/2 < |Q z|}

theorem moving_exit {n : ℕ} (ν : ℝ → Measure X) (Y : ℝ → X → X) (σ : X → ℝ)
    (H : ℝ → Fin n → X → ℝ) (Q : ℝ → X → ℝ) (E : Set X)
    {b r h T L : ℝ} {c A U : ℝ≥0∞} (hh : 0 < h) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hb : L*h ≤ b) (hr : L*h < r/2)
    (hY : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (Y t) ((ν 0).restrict {z | t < σ z}))
    (hlaw : ∀ t ∈ Icc (0 : ℝ) T, ((ν 0).restrict {z | t < σ z}).map (Y t) ≤ c • ν t)
    (hH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, Measurable (H t i) ∧ ν t {x | H t i x ≤ 2*b} ≤ A)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, Measurable (Q t) ∧ ν t {x | r/2 < |Q t x|} ≤ U)
    (hE : ∀ z ∈ E, z ∈ movingBad b r (H 0) (Q 0) ∨ (0 < σ z ∧ σ z ≤ T ∧
      ((∃ i, H (σ z) i (Y (σ z) z) ≤ b ∧
        ∀ a ∈ Icc 0 (σ z), ∀ u ∈ Icc 0 (σ z),
          |H a i (Y a z) - H u i (Y u z)| ≤ L * |a-u|) ∨
       (r ≤ |Q (σ z) (Y (σ z) z)| ∧
        ∀ a ∈ Icc 0 (σ z), ∀ u ∈ Icc 0 (σ z),
          |Q a (Y a z) - Q u (Y u z)| ≤ L * |a-u|)))) :
    ν 0 E ≤ ((n : ℝ≥0∞)*A + U) + (⌈T/h⌉₊ : ℝ≥0∞) * (c * ((n : ℝ≥0∞)*A + U)) := by
  refine moving_exit_measure ν Y σ (fun t => movingBad b r (H t) (Q t)) E hh hL hT hY hlaw ?_ ?_
  · intro t ht
    have hu : {z | ∃ i, H t i z ≤ 2*b} = ⋃ i ∈ Finset.univ, {z | H t i z ≤ 2*b} := by ext; simp
    unfold movingBad
    rw [hu]
    refine ⟨MeasurableSet.union (MeasurableSet.biUnion (Finset.univ.countable_toSet)
      (fun i _ => measurableSet_le (hH t ht i).1 measurable_const))
      (measurableSet_lt measurable_const (hQ t ht).1.abs), ?_⟩
    refine (measure_union_le _ _).trans (add_le_add ?_ (hQ t ht).2)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => (hH t ht i).2)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro z hz
    rcases hE z hz with hz' | ⟨h0, ht, h⟩
    · exact Or.inl hz'
    refine Or.inr ⟨h0,ht,?_⟩
    rcases h with ⟨i, h1, h2⟩ | ⟨h1,h2⟩
    · refine ⟨fun u => H u i (Y u z) - b, sub_nonpos.mpr h1, ?_, ?_⟩
      · intro a ha u hu
        rw [sub_sub_sub_cancel_right]
        exact h2 a ha u hu
      · intro u _ hu
        exact Or.inl ⟨i, by linarith⟩
    · refine ⟨fun u => r - |Q u (Y u z)|, sub_nonpos.mpr h1, ?_, ?_⟩
      · intro a ha u hu
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact (abs_abs_sub_abs_le _ _).trans (h2 a ha u hu)
      · intro u _ hu
        exact Or.inr (show r/2 < |Q u (Y u z)| by linarith)

end KineticRiesz.Pro.Class
