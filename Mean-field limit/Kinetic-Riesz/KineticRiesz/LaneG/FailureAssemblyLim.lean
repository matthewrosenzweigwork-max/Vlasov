module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# th:failure, F20-main (CondB-1): real limits of the assembly bounds

Elementary limits used to pass from the per-`N` bounds of the witness laws (levels `γ_N → 0`,
smoothing errors `δ_N → 0`) to the limits of th:failure: the restriction levels `1/(κ+2)`, the
entropy corrections `γ log(1/γ)` and `h(γ)`, the energy bound, the marginal-KL bound, the C9 bound,
and the squeeze of `KL / (N log N)` for I4-J+.

Proof-internal helpers; unconditional; Mathlib only.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Filter Topology Real

theorem tendsto_level {ι : Type*} {l : Filter ι} {κ : ι → ℕ} (hκ : Tendsto κ l atTop) :
    Tendsto (fun i => 1 / ((κ i : ℝ) + 2)) l (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_const_nhds.div_atTop h).comp hκ

theorem tendsto_mul_log_one_div {ι : Type*} {l : Filter ι} {γ : ι → ℝ}
    (hγ : Tendsto γ l (𝓝 0)) : Tendsto (fun i => γ i * Real.log (1 / γ i)) l (𝓝 0) := by
  have e : ∀ x : ℝ, x * Real.log (1 / x) = Real.negMulLog x := fun x => by
    rw [one_div, Real.log_inv, Real.negMulLog]; ring
  simp only [e]
  have := (Real.continuous_negMulLog.tendsto 0).comp hγ
  rwa [Real.negMulLog_zero] at this

theorem tendsto_binEntropy_of_tendsto_zero {ι : Type*} {l : Filter ι} {γ : ι → ℝ}
    (hγ : Tendsto γ l (𝓝 0)) : Tendsto (fun i => Real.binEntropy (γ i)) l (𝓝 0) := by
  have := (Real.binEntropy_continuous.tendsto 0).comp hγ
  rwa [Real.binEntropy_zero] at this

theorem mul_log_one_div_nonneg {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    0 ≤ γ * Real.log (1 / γ) :=
  mul_nonneg h0.le (Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith))

theorem mul_log_one_div_le_one {γ : ℝ} (h0 : 0 < γ) : γ * Real.log (1 / γ) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.2 h0)
  calc γ * Real.log (1 / γ) ≤ γ * (1 / γ - 1) := mul_le_mul_of_nonneg_left h h0.le
    _ = 1 - γ := by field_simp
    _ ≤ 1 := by linarith

theorem tendsto_half_sub : Tendsto (fun N : ℕ => |((N : ℝ) - 1) / (2 * N) - 1 / 2|) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => -(1 / 2) * (1 / (N : ℝ))) atTop (𝓝 (-(1 / 2) * 0)) :=
    tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h
  have h' := h.abs
  rw [abs_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp
  ring

/-- Energy bound `(1-γ)(Aγ + Bγ + c|(N-1)/(2N) - 1/2|) + δ → 0`. -/
theorem tendsto_energy_bound {γ δ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) (A B c : ℝ) :
    Tendsto (fun N : ℕ => (1 - γ N) * (A * γ N + (B * γ N + c * |((N : ℝ) - 1) / (2 * N) - 1 / 2|)) +
      δ N) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (1 - γ N) * (A * γ N + (B * γ N +
      c * |((N : ℝ) - 1) / (2 * N) - 1 / 2|)) + δ N) atTop
      (𝓝 ((1 - 0) * (A * 0 + (B * 0 + c * 0)) + 0)) :=
    ((tendsto_const_nhds.sub hγ).mul ((tendsto_const_nhds.mul hγ).add
      ((tendsto_const_nhds.mul hγ).add (tendsto_const_nhds.mul tendsto_half_sub)))).add hδ
  simpa using h

/-- Marginal-KL bound `(1-γ)γ + kγ log(1/γ) + δ → 0`. -/
theorem tendsto_marg_bound {ι : Type*} {l : Filter ι} {γ δ : ι → ℝ} (hγ : Tendsto γ l (𝓝 0))
    (hδ : Tendsto δ l (𝓝 0)) (k : ℝ) :
    Tendsto (fun i => (1 - γ i) * γ i + k * (γ i * Real.log (1 / γ i)) + δ i) l (𝓝 0) := by
  have h : Tendsto (fun i => (1 - γ i) * γ i + k * (γ i * Real.log (1 / γ i)) + δ i) l
      (𝓝 ((1 - 0) * 0 + k * 0 + 0)) :=
    (((tendsto_const_nhds.sub hγ).mul hγ).add
      (tendsto_const_nhds.mul (tendsto_mul_log_one_div hγ))).add hδ
  simpa using h

/-- C9 bound `(1-γ)(1/2+γ) + γ + δ → 1/2`. -/
theorem tendsto_c9_bound {ι : Type*} {l : Filter ι} {γ δ : ι → ℝ} (hγ : Tendsto γ l (𝓝 0))
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => (1 - γ i) * (1 / 2 + γ i) + γ i + δ i) l (𝓝 (1 / 2)) := by
  have h : Tendsto (fun i => (1 - γ i) * (1 / 2 + γ i) + γ i + δ i) l
      (𝓝 ((1 - 0) * (1 / 2 + 0) + 0 + 0)) :=
    (((tendsto_const_nhds.sub hγ).mul (tendsto_const_nhds.add hγ)).add hγ).add hδ
  simpa using h

theorem tendsto_mul_log_atTop {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => N n * Real.log (N n)) atTop atTop :=
  hN.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hN)

/-- The I4-J+ squeeze: if `(1-γ)(L-γ) N log N ≤ t + h(γ) + δ` and
`t ≤ (1-γ)(L+γ) N log N + N γ log(1/γ) + δ` eventually, then `t / (N log N) → L`. -/
theorem tendsto_div_mul_log_of_bounds {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {γ δ t : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (L : ℝ)
    (hlo : ∀ᶠ n in atTop, (1 - γ n) * (L - γ n) * (N n * Real.log (N n)) ≤
      t n + (Real.binEntropy (γ n) + δ n))
    (hhi : ∀ᶠ n in atTop, t n ≤ (1 - γ n) * (L + γ n) * (N n * Real.log (N n)) +
      N n * (γ n * Real.log (1 / γ n)) + δ n) :
    Tendsto (fun n => t n / (N n * Real.log (N n))) atTop (𝓝 L) := by
  have hD := tendsto_mul_log_atTop hN
  have hlogN := Real.tendsto_log_atTop.comp hN
  have hD0 : Tendsto (fun n => (N n * Real.log (N n))⁻¹) atTop (𝓝 0) := hD.inv_tendsto_atTop
  have hL0 : Tendsto (fun n => (Real.log (N n))⁻¹) atTop (𝓝 0) := hlogN.inv_tendsto_atTop
  have hlo' : Tendsto (fun n => (1 - γ n) * (L - γ n) -
      (Real.binEntropy (γ n) + δ n) * (N n * Real.log (N n))⁻¹) atTop (𝓝 L) := by
    have h : Tendsto (fun n => (1 - γ n) * (L - γ n) -
        (Real.binEntropy (γ n) + δ n) * (N n * Real.log (N n))⁻¹) atTop
        (𝓝 ((1 - 0) * (L - 0) - (0 + 0) * 0)) :=
      ((tendsto_const_nhds.sub hγ).mul (tendsto_const_nhds.sub hγ)).sub
        (((tendsto_binEntropy_of_tendsto_zero hγ).add hδ).mul hD0)
    simpa using h
  have hhi' : Tendsto (fun n => (1 - γ n) * (L + γ n) +
      (γ n * Real.log (1 / γ n)) * (Real.log (N n))⁻¹ + δ n * (N n * Real.log (N n))⁻¹)
      atTop (𝓝 L) := by
    have h : Tendsto (fun n => (1 - γ n) * (L + γ n) +
        (γ n * Real.log (1 / γ n)) * (Real.log (N n))⁻¹ + δ n * (N n * Real.log (N n))⁻¹)
        atTop (𝓝 ((1 - 0) * (L + 0) + 0 * 0 + 0 * 0)) :=
      (((tendsto_const_nhds.sub hγ).mul (tendsto_const_nhds.add hγ)).add
        ((tendsto_mul_log_one_div hγ).mul hL0)).add (hδ.mul hD0)
    simpa using h
  have hpos : ∀ᶠ n in atTop, 0 < N n ∧ 0 < Real.log (N n) :=
    (hN.eventually_gt_atTop 0).and (hlogN.eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hhi' ?_ ?_
  · filter_upwards [hlo, hpos] with n h ⟨hN0, hl0⟩
    have hD0 : 0 < N n * Real.log (N n) := mul_pos hN0 hl0
    rw [← div_eq_mul_inv, sub_le_iff_le_add, ← add_div, le_div_iff₀ hD0]
    linarith
  · filter_upwards [hhi, hpos] with n h ⟨hN0, hl0⟩
    have hD0 : 0 < N n * Real.log (N n) := mul_pos hN0 hl0
    have e : ((1 - γ n) * (L + γ n) + (γ n * Real.log (1 / γ n)) * (Real.log (N n))⁻¹ +
        δ n * (N n * Real.log (N n))⁻¹) * (N n * Real.log (N n)) =
        (1 - γ n) * (L + γ n) * (N n * Real.log (N n)) + N n * (γ n * Real.log (1 / γ n)) +
          δ n := by
      have h1 : N n ≠ 0 := hN0.ne'
      have h2 : Real.log (N n) ≠ 0 := hl0.ne'
      field_simp
    rw [div_le_iff₀ hD0, e]
    exact h

end KineticRiesz.Impl.LaneG.Failure
