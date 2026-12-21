module
public import KineticRiesz.Ext.KRTag.Star
public import KineticRiesz.Ext.KRTag.Impulse
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {X : ℕ → Type} [∀ n, MeasurableSpace (X n)] {Q : (n : ℕ) → Measure (X n)}
  {F G : (n : ℕ) → X n → ℝ≥0∞}

theorem prob_add
    (hf : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ F n Z}) atTop (𝓝 0))
    (hg : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ G n Z}) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ F n Z + G n Z}) atTop (𝓝 0) := by
  intro ε hε
  have hε2 : 0 < ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hh := (hf _ hε2).add (hg _ hε2)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono (t := {Z | ε/2 ≤ F n Z} ∪ {Z | ε/2 ≤ G n Z}) ?_).trans
    (measure_union_le _ _)
  intro z hz
  simp only [mem_union,mem_ofPred_eq] at hz ⊢
  by_contra! h
  exact not_lt.mpr hz ((ENNReal.add_lt_add h.1 h.2).trans_eq (ENNReal.add_halves ε))

theorem prob_const_mul {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hf : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ F n Z}) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ C * F n Z}) atTop (𝓝 0) := by
  intro ε hε
  by_cases hz : C = 0
  · simp [hz, not_le.mpr hε]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hf _ (ENNReal.div_pos hε.ne' hC)) (fun _ => zero_le) (fun n => measure_mono ?_)
  intro z h
  exact (ENNReal.div_le_iff hz hC).mpr (h.trans (mul_comm _ _).le)

theorem prob_sum {m : ℕ} (H : Fin m → (n : ℕ) → X n → ℝ≥0∞)
    (hh : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ H i n Z}) atTop (𝓝 0))
    (S : Finset (Fin m)) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ ∑ i ∈ S, H i n Z}) atTop (𝓝 0) := by
  induction S using Finset.induction_on with
  | empty => intro ε he; simp [not_le.mpr he]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact prob_add (hh i) ih

#print axioms prob_add
#print axioms prob_const_mul
#print axioms prob_sum
end KineticRiesz.Pro.Tagged
