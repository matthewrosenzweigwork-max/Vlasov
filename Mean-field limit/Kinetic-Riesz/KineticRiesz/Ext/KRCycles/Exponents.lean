module
public import KineticRiesz.Ext.KRObs.Rescale
public import KineticRiesz.Ext.KRCycles.Bridge
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH KRObs
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ}

@[expose] def width (a α b : ℝ) (N : ℕ) (V : Bool) :=
  if V then (N : ℝ)^(α-b)/a else (N : ℝ)^(-b)/a

theorem width_div (a α b : ℝ) {N : ℕ} (hN : 0 < N) (V : Bool) :
    width a α b N V / side V (stepH α N) = (N : ℝ) ^ (α-b) / a := by
  have h : (0 : ℝ) < N := by positivity
  cases V
  · simp only [width, side, Bool.false_eq_true, ↓reduceIte, stepH]
    rw [div_right_comm, ← Real.rpow_sub h, show -b - -α = α-b by ring]
  simp [width, side]

theorem mesh_power (hd : 2 ≤ d) {a : ℝ} (_ha : 0 < a)
    (α b C : ℝ) {N : ℕ} (hN : 0 < N) (V : Bool) :
    let h := stepH α N
    let u := width a α b N V
    C / (h^d*(u / side V h)^(d-1)) =
      (C * a^(d-1)) * (N : ℝ)^(α + ((d:ℝ)-1)*b) := by
  dsimp only
  rw [width_div a α b hN, div_pow, stepH, ← mul_div_assoc, div_div_eq_mul_div]
  have h : (0 : ℝ) < N := by positivity
  rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le, ← Real.rpow_add h,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, div_eq_mul_inv, ← Real.rpow_neg h.le,
    show -(-α * d + (α-b) * ((d:ℝ)-1)) = α + ((d:ℝ)-1)*b by ring]

theorem mesh_small (hd : 2 ≤ d) {a α b p : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hb : α < b) (hp : α + ((d:ℝ)-1)*b < p) (V : Bool) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop,
      let h := stepH α N
      let u := width a α b N V
      0 < h ∧ h ≤ 1 ∧ 0 < u ∧ 0 < u/side V h ∧ u/side V h ≤ 1 ∧
      (d+1) * (u/side V h) ≤ r ∧ C / (h^d*(u / side V h)^(d-1)) ≤ (N:ℝ)^p := by
  have e1 : Tendsto (fun N : ℕ => stepH α N) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  have e2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (α-b) / a) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub b α, zero_div] using
      (((tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop).div_const a)
  have e3 := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  have e4 := e2.const_mul ((d:ℝ)+1)
  rw [mul_zero] at e4
  filter_upwards [eventually_gt_atTop 0, e1.eventually (ge_mem_nhds zero_lt_one),
    e2.eventually (ge_mem_nhds zero_lt_one), e3.eventually (eventually_ge_atTop (C*a^(d-1))),
    e4.eventually (ge_mem_nhds hr)] with N hN hh hu hc he
  have h : (0 : ℝ) < N := by positivity
  dsimp only
  refine ⟨by unfold stepH; positivity,hh,by unfold width; split <;> positivity,?_,?_,?_,?_⟩
  · rw [width_div _ _ _ hN]; positivity
  · rwa [width_div _ _ _ hN]
  · rwa [width_div _ _ _ hN]
  rw [mesh_power hd ha α b C hN V]
  change _ ≤ (N:ℝ) ^ (p - _) at hc
  rwa [Real.rpow_sub h, le_div_iff₀ (by positivity)] at hc

end KRCycles
end
