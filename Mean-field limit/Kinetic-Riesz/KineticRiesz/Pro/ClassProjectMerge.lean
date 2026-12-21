module
public import KineticRiesz.Pro.ClassProjectBounds
/-! Averaging the pair contractions in both label orders. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {d n : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
variable {K : E → E → Pos d} {L : E → E → Pos d →L[ℝ] ℝ}
variable {B C M B' C' M' : ℝ≥0∞} {P Q : E → E → ℝ}

lemma Bounds.swap (h : Bounds μ ν P B C M) : Bounds ν μ (fun x y => P y x) B C M := by
  have hs : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  exact ⟨⟨hs.integrable_comp_of_integrable h.center.1,h.center.2.2,h.center.2.1⟩,
    h.meas.comp hs.measurable,
    (eLpNorm_comp_measurePreserving (p:=2) h.meas.aestronglyMeasurable hs).trans_le h.joint,
    h.col,h.row,hs.quasiMeasurePreserving.ae h.sup⟩

lemma Bounds.add (h : Bounds μ ν P B C M) (g : Bounds μ ν Q B' C' M') :
    Bounds μ ν (fun x y => P x y + Q x y) (B+B') (C+C') (M+M') := by
  refine ⟨⟨h.center.1.add g.center.1,?_,?_⟩,h.meas.add g.meas,
    (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add h.joint g.joint),?_,?_,?_⟩
  · filter_upwards [h.center.1.prod_right_ae,g.center.1.prod_right_ae,h.center.2.1,g.center.2.1]
      with x hp hq hp' hq'
    simp only [Function.uncurry] at hp hq
    rw [integral_add hp hq,hp',hq',zero_add]
  · filter_upwards [h.center.1.prod_left_ae,g.center.1.prod_left_ae,h.center.2.2,g.center.2.2]
      with x hp hq hp' hq'
    simp only [Function.uncurry] at hp hq
    rw [integral_add hp hq,hp',hq',zero_add]
  · filter_upwards [h.row,g.row] with x hx hy
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hx hy)
  · filter_upwards [h.col,g.col] with x hx hy
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hx hy)
  · filter_upwards [h.sup,g.sup] with p hp hq
    exact (enorm_add_le _ _).trans (add_le_add hp hq)

lemma Bounds.mul (h : Bounds μ ν P B C M) (a : ℝ) :
    Bounds μ ν (fun x y => a * P x y) (‖a‖ₑ*B) (‖a‖ₑ*C) (‖a‖ₑ*M) := by
  refine ⟨⟨h.center.1.const_mul a,?_,?_⟩,h.meas.const_mul a,
    (eLpNorm_const_smul a _ 2 _).trans_le (mul_le_mul_right h.joint _),?_,?_,?_⟩
  · filter_upwards [h.center.2.1] with x hx
    rw [integral_const_mul,hx,mul_zero]
  · filter_upwards [h.center.2.2] with x hx
    rw [integral_const_mul,hx,mul_zero]
  · filter_upwards [h.row] with x hx
    exact (eLpNorm_const_smul a _ 2 _).trans_le (mul_le_mul_right hx _)
  · filter_upwards [h.col] with x hx
    exact (eLpNorm_const_smul a _ 2 _).trans_le (mul_le_mul_right hx _)
  · filter_upwards [h.sup] with p hp
    rw [enorm_mul]
    exact mul_le_mul_right hp _

lemma bounds_sum (S : Finset (Fin n)) (F : Fin n → E → E → ℝ)
    (h : ∀ i ∈ S, Bounds μ ν (F i) B C M) :
    Bounds μ ν (fun x y => ∑ i ∈ S, F i x y) (S.card*B) (S.card*C) (S.card*M) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    refine ⟨⟨integrable_zero _ _ _,by simp,by simp⟩,measurable_const,?_,?_,?_,?_⟩ <;>
      simp
    exact eLpNorm_zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    exact (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))).add (h i (Finset.mem_insert_self i S)) |>
      fun h => by simpa only [add_comm] using h

#print axioms bounds_sum
end KineticRiesz.Pro.Class.Triple
