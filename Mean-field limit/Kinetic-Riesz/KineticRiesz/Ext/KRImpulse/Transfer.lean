module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import KineticRiesz.Ext.KRTight.Cauchy

/-! Portmanteau with common finite particle targets. -/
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

def Near (Q : (n : ℕ) → Measure (S n)) (X : (n : ℕ) → S n → D)
    (A : (n : ℕ) → S n → E) (g : D → E) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ᶠ n in atTop, Q n {x | ε ≤ dist (g (X n x)) (A n x)} ≤ δ

theorem tail_tri (P : Measure Ω) (f g h : Ω → E) {ε : ℝ} {δ : ℝ≥0∞}
    (hf : P {x | ε/2 ≤ dist (f x) (h x)} ≤ δ/2)
    (hg : P {x | ε/2 ≤ dist (g x) (h x)} ≤ δ/2) :
    P {x | ε ≤ dist (f x) (g x)} ≤ δ := by
  refine (measure_mono (t := {x | ε/2 ≤ dist (f x) (h x)} ∪ {x | ε/2 ≤ dist (g x) (h x)})
    ?_).trans ((measure_union_le _ _).trans ((add_le_add hf hg).trans (ENNReal.add_halves δ).le))
  intro x hx
  simp only [mem_union, mem_ofPred_eq] at hx ⊢
  by_contra! h1
  linarith [dist_triangle (f x) (h x) (g x), dist_comm (h x) (g x)]

theorem near_pair (hX : TendstoInDistribution X atTop id Q μ)
    {A : (n : ℕ) → S n → E} {g h : D → E} (hg : Continuous g) (hh : Continuous h)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞}
    (h1 : Near Q X A g (ε/2/2) (δ/2)) (h2 : Near Q X A h (ε/2/2) (δ/2)) :
    μ {x | ε ≤ dist (g x) (h x)} ≤ δ := by
  let U : Set D := {x | ε/2 < dist (g x) (h x)}
  have ho : IsOpen U := isOpen_lt continuous_const (hg.dist hh)
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hX.tendsto ho
  change μ.map id U ≤ liminf (fun n => ((Q n).map (X n)) U) atTop at ht
  rw [Measure.map_id] at ht
  refine (measure_mono (t := U) (fun x hx => (half_lt_self he).trans_le hx)).trans
    (ht.trans (le_trans (liminf_le_limsup) (limsup_le_of_le (h := ?_))))
  filter_upwards [h1,h2] with n hn hm
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) ho.measurableSet]
  apply le_trans _ (tail_tri (Q n) (g ∘ X n) (h ∘ X n) (A n) hn hm)
  exact measure_mono fun x hx => (show ε/2 < dist (g (X n x)) (h (X n x)) from hx).le

#print axioms near_pair
end KineticRiesz.Pro.Tagged
