module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import KineticRiesz.Frozen.LaneG.AccelA
public import KineticRiesz.Frozen.LaneG.StepH

/-!
# lem:perturb provider, piece P6b: the scale relations for `s > 0`

Consumer: `lem_perturb` assembly (l.6207-6222: `h = o(B)`, `h A_N + h² L_N = o(1)` "since
`h/B = N^{D-H}` and `N B^s = N^{1-Ds}`"; positions of the isolated groups stay `O(h) + O(ℓ) = o(B)`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

theorem tendsto_log_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => (1 + Real.log x) * x ^ (-ε)) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have h2 := tendsto_rpow_neg_atTop hε
  have h3 := h2.add h1
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_neg hx.le]
  ring

theorem tendsto_logsq_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => (1 + Real.log x) ^ 2 * x ^ (-ε)) atTop (𝓝 0) := by
  have h := (tendsto_log_mul_rpow (half_pos hε)).pow 2
  rw [zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [mul_pow, ← Real.rpow_natCast (x ^ (-(ε / 2))), ← Real.rpow_mul hx.le]
  congr 2
  push_cast; ring

theorem tendsto_nat_logsq_mul_rpow {e : ℝ} (he : e < 0) :
    Tendsto (fun N : ℕ => (1 + Real.log N) ^ 2 * (N : ℝ) ^ e) atTop (𝓝 0) := by
  have := (tendsto_logsq_mul_rpow (neg_pos.2 he)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using this

theorem tendsto_nat_rpow_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (neg_pos.2 he)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using this

/-- `h A_N → 0` (`s > 0`). -/
theorem tendsto_accelA_mul_stepH {d : ℕ} {s D H : ℝ} (hs : 0 < s) (hsd : s < d) (hD : 0 < D)
    (hDH : D < H) (hDs : D * s < 1) :
    Tendsto (fun N : ℕ => accelA d s D N * stepH H N) atTop (𝓝 0) := by
  set e₂ : ℝ := -(D * ((d : ℝ) - s - 1)) - H
  set e₃ : ℝ := -1 + -(D * (-s - 1)) - H
  have he₂ : e₂ < 0 := by
    simp only [e₂]
    rcases le_total ((d : ℝ) - s - 1) 0 with h | h
    · nlinarith
    · nlinarith
  have he₃ : e₃ < 0 := by simp only [e₃]; nlinarith
  have hH : -H < 0 := by linarith
  have hsum := ((tendsto_nat_logsq_mul_rpow hH).add (tendsto_nat_logsq_mul_rpow he₂)).add
    (tendsto_nat_logsq_mul_rpow he₃)
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : sepB D N ^ ((d : ℝ) - s - 1) * (N : ℝ) ^ (-H) = (N : ℝ) ^ e₂ := by
    rw [sepB, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    congr 1; simp only [e₂]; ring
  have h3 : (N : ℝ)⁻¹ * sepB D N ^ (-s - 1) * (N : ℝ) ^ (-H) = (N : ℝ) ^ e₃ := by
    rw [sepB, ← Real.rpow_mul hN0.le, ← Real.rpow_neg_one, ← Real.rpow_add hN0,
      ← Real.rpow_add hN0]
    congr 1; simp only [e₃]; ring
  simp only [accelA, stepH, hs.ne', ↓reduceIte]
  rw [← h2, ← h3]
  ring

/-- `h / B → 0`. -/
theorem tendsto_stepH_div_sepB {D H : ℝ} (hDH : D < H) :
    Tendsto (fun N : ℕ => stepH H N / sepB D N) atTop (𝓝 0) := by
  refine (tendsto_nat_rpow_neg (e := -H - -D) (by linarith)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [stepH, sepB]
  rw [Real.rpow_sub hN0]

/-- `N^{-1/s} / B → 0`. -/
theorem tendsto_ell_div_sepB {s D : ℝ} (hs : 0 < s) (hDs : D * s < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-1 / s) / sepB D N) atTop (𝓝 0) := by
  have h : -1 / s - -D < 0 := by
    rw [div_sub' hs.ne', div_neg_iff]; right; constructor <;> nlinarith
  refine (tendsto_nat_rpow_neg h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [sepB]
  rw [Real.rpow_sub hN0]

/-- `h² A_N / B → 0`. -/
theorem tendsto_accelA_mul_stepH_sq_div {d : ℕ} {s D H : ℝ} (hs : 0 < s) (hsd : s < d) (hD : 0 < D)
    (hDH : D < H) (hDs : D * s < 1) :
    Tendsto (fun N : ℕ => accelA d s D N * stepH H N ^ 2 / sepB D N) atTop (𝓝 0) := by
  have := (tendsto_accelA_mul_stepH hs hsd hD hDH hDs).mul (tendsto_stepH_div_sepB (D := D) hDH)
  rw [mul_zero] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  ring

end KineticRiesz.Impl.LaneG.Perturb
