module
public import KineticRiesz.Ext.KRImpulse.Lusin
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged

variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
  {Q : (n : ℕ) → Measure (S n)} [∀ n, IsProbabilityMeasure (Q n)]

variable {D : Type} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] {μ : Measure D} [IsProbabilityMeasure μ]
  {X : (n : ℕ) → S n → D}

open TopologicalSpace
variable {V : Type} [MetricSpace V] [SecondCountableTopology V] [Nonempty V]

theorem caratheodory_lusin (R : D → V → E)
    (hm : ∀ v, Measurable (fun z => R z v))
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ z v w, dist (R z v) (R z w) ≤ C * dist v w)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ L : Set D, IsClosed L ∧ μ Lᶜ ≤ ε ∧
      ContinuousOn (Function.uncurry R) (Prod.fst ⁻¹' L) := by
  let F (z : D) (n : ℕ) := R z (denseSeq V n)
  obtain ⟨L,hL,hb,hf⟩ := label_lusin (μ := μ)
    (show Measurable F from Measurable.of_eval fun n => hm (denseSeq V n)) he
  refine ⟨L,hL,hb,Metric.continuousOn_iff.mpr ?_⟩
  intro p hp r hr
  let a := r / (6 * (C+1))
  have ha : 0 < a := by unfold a; positivity
  have heq : a * (6 * (C+1)) = r := div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,hn⟩ := (denseRange_denseSeq V).exists_dist_lt p.2 ha
  have hn' : ContinuousOn (fun z => R z (denseSeq V n)) L :=
    (continuous_apply n).comp_continuousOn hf
  obtain ⟨δ,hd,hx⟩ := Metric.continuousOn_iff.mp hn' p.1 hp (r/2) (by positivity)
  refine ⟨min a δ,lt_min ha hd,fun x hxl hh => ?_⟩
  have hv : dist x.2 p.2 < a := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) (lt_min_iff.mp hh).1
  have hz : dist x.1 p.1 < δ := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) (lt_min_iff.mp hh).2
  have hh1 := hx x.1 hxl hz
  have hh2 := (hu x.1 x.2 (denseSeq V n)).trans
    (mul_le_mul_of_nonneg_left ((dist_triangle _ p.2 _).trans
      (add_le_add hv.le hn.le)) hC)
  have hh3 := (hu p.1 (denseSeq V n) p.2).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hn.le) hC)
  change dist (R x.1 x.2) (R p.1 p.2) < r
  refine (dist_triangle4 _ (R x.1 (denseSeq V n)) (R p.1 (denseSeq V n)) _).trans_lt ?_
  linarith

#print axioms caratheodory_lusin
end KineticRiesz.Pro.Tagged
