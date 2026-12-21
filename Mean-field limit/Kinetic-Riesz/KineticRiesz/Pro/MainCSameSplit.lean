module

public import KineticRiesz.Impl.LaneC.LemFieldderEuclid
public import KineticRiesz.Frozen.LaneC.Sec2.KRPair

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {s R α : ℝ}

def PairDecay (k : Pos d → ℝ≥0∞) (y : Pos d) (C : ℝ≥0∞) (α : ℝ) : Prop :=
  Measurable k ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    (∫⁻ x in closedBall y (2*r), k x) ≤ C * ENNReal.ofReal (r^d * r^(-α)) ∧
    (∀ x, 2*r ≤ ‖x-y‖ → k x ≤ C * ENNReal.ofReal (r^(-α)))

theorem current_near {k : Pos d → ℝ≥0∞} {y : Pos d} {C A : ℝ≥0∞}
    (hk : PairDecay k y C α) {F : Phase d → ℝ≥0∞} (hF : Measurable F)
    (hA : ∀ x, ∫⁻ v : Pos d, F (x,v) ≤ A) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∫⁻ z : Phase d, (closedBall y (2*r)).indicator k z.1 * F z ≤
      C * ENNReal.ofReal (r^d * r^(-α)) * A := by
  let S := closedBall y (2*r)
  have hm : Measurable (S.indicator k) := hk.1.indicator measurableSet_closedBall
  have hm' : Measurable (fun z : Phase d => S.indicator k z.1 * F z) :=
    (hm.comp measurable_fst).mul hF
  rw [Measure.volume_eq_prod,lintegral_prod _ hm'.aemeasurable]
  refine le_trans (lintegral_mono (g := fun x => S.indicator k x * A) ?_) ?_
  · intro x
    dsimp only
    rw [lintegral_const_mul _ (show Measurable (fun v : Pos d => F (x,v)) by fun_prop)]
    exact mul_le_mul' le_rfl (hA x)
  · rw [lintegral_mul_const _ hm,lintegral_indicator measurableSet_closedBall]
    exact mul_le_mul' (hk.2 r hr hr').1 le_rfl

theorem current_split {k : Pos d → ℝ≥0∞} {y : Pos d} {C A B : ℝ≥0∞}
    (hk : PairDecay k y C α) {F : Phase d → ℝ≥0∞} (hF : Measurable F)
    (hA : ∀ x, ∫⁻ v : Pos d, F (x,v) ≤ A) (hB : ∫⁻ z, F z ≤ B)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∫⁻ z : Phase d, k z.1 * F z ≤
      C * ENNReal.ofReal (r^d * r^(-α)) * A + C * ENNReal.ofReal (r^(-α)) * B := by
  let S := closedBall y (2*r)
  let D := C * ENNReal.ofReal (r^(-α))
  have he (x : Pos d) : k x ≤ S.indicator k x + D := by
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]; exact le_add_right le_rfl
    · rw [indicator_of_notMem h,zero_add]
      exact (hk.2 r hr hr').2 x (le_of_not_ge (by simpa [S,mem_closedBall,dist_eq_norm] using h))
  refine (lintegral_mono (g := fun z : Phase d => S.indicator k z.1 * F z + D * F z)
    (fun z => by dsimp only; rw [← add_mul]; exact mul_le_mul' (he _) le_rfl)).trans ?_
  rw [lintegral_add_right _ (hF.const_mul D), lintegral_const_mul _ hF]
  exact add_le_add (current_near hk hF hA hr hr') (mul_le_mul' le_rfl hB)

#print axioms current_split


theorem decay_of_envelope (hd : 1 ≤ d) (ha : 0 ≤ α) (had : α < d) {D : ℝ≥0∞} (hD : D ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (y : Pos d) (k : Pos d → ℝ≥0∞), Measurable k →
      (∀ x, k x ≤ D * (1+ENNReal.ofReal (‖x-y‖^(-α)))) → PairDecay k y C α := by
  obtain ⟨B,hB,h⟩ := ball_rpow_bound (d := d) ha had
  obtain ⟨A,hA,h'⟩ := ball_rpow_bound (d := d) (le_refl (0:ℝ))
    (show (0:ℝ) < d by exact_mod_cast hd)
  let C := D * (ENNReal.ofReal A + ENNReal.ofReal B + 2)
  refine ⟨C, by unfold C; finiteness, fun y k hm hk => ⟨hm,?_⟩⟩
  intro r hr hr'
  have hr1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr' (neg_nonpos.mpr ha)
  let J := ENNReal.ofReal (r^d*r^(-α))
  constructor
  · have h₀ : (∫⁻ _x in closedBall y (2*r), (1:ℝ≥0∞)) ≤ ENNReal.ofReal A * J := by
      have he := h' y y r hr
      simp only [neg_zero,Real.rpow_zero,ENNReal.ofReal_one,mul_one] at he
      unfold J
      rw [← ENNReal.ofReal_mul hA]
      exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity) hr1) hA))
    have h₁ : (∫⁻ x in closedBall y (2*r), ENNReal.ofReal (‖x-y‖^(-α))) ≤ ENNReal.ofReal B * J := by
      unfold J
      rw [← ENNReal.ofReal_mul hB,← mul_assoc]
      simpa only [sub_self,norm_zero,add_zero] using h y y r hr
    refine (lintegral_mono hk).trans ?_
    rw [lintegral_const_mul' _ _ hD,lintegral_add_left measurable_const]
    change D * _ ≤ C * J
    unfold C
    rw [mul_assoc,add_mul,add_mul]
    exact mul_le_mul' le_rfl (le_add_right (add_le_add h₀ h₁))
  · intro x hx
    have h1 : 1 ≤ ENNReal.ofReal (r^(-α)) := by simpa using ENNReal.ofReal_le_ofReal hr1
    have h2 := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr
      (show r ≤ ‖x-y‖ by linarith) (neg_nonpos.mpr ha))
    refine (hk x).trans ?_
    unfold C
    rw [mul_assoc]
    exact mul_le_mul' le_rfl ((add_le_add h1 h2).trans (by
      rw [← two_mul]; exact mul_le_mul' (le_add_left le_rfl) le_rfl))

end KineticRiesz.Pro.MainC
