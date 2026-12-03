import Mathlib
import TerminalFieldCoulomb.Prep.Parameters
import TerminalFieldCoulomb.Comparison.KernelLp

/-!
# Large-`N` discharge of the barrier smallness hypotheses (nodes `cmp_barrier`, `lem_comparison`)

Source (the corresponding source passage, the corresponding source passage, the corresponding source passage): `lem:comparison` assumes `qκ²/ν = o(1)` and
`κ sup_s A₁(s) = o(1)` (for `eq:ordinary`, `qκ²(1+2R)^{16}/ν = o(1)`), with `κ = a^{1−3/q}`;
then `C(q/ν)κ²B(T)² + CκA₁B(T) ≤ 1` "for large `N`".

* `kappa_sq_le`: `κ² ≤ e⁶ a²` when `a^{−3/q} ≤ e³` (the third budget condition).
* `tendsto_q_kappa_sq_div`: from the `prep_parameters` budget, `qκ²(1+2R)^{16}/ν → 0` and
  `qκ²/ν → 0` with `κ = Comparison.kappa a q`, `a = aParam`, `q = qParam`, `R = RParam`.
* `eventually_barrier_small`: the two `o(1)` hypotheses give, for all large `N`, the smallness
  hypothesis `hsmall` of `eq_barrier_of_integrated(_int)` for every `A₁` bounded by the sup;
  `eventually_ordinary_small`: the same for `eq_ordinary_of_integrated`;
  `eventually_ordinary_small_budget`, `eventually_barrier_small_budget`: the budget instances
  (`Q = q/ν`, `κ = a^{1−3/q}`).
The rate hypothesis `κ sup A₁ = o(1)` is a hypothesis of `lem:comparison` in the source and stays
one here; `C_* = C(B_* + B_*²)` discharges `hCs` by choice.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology
open TerminalFieldCoulomb.Prep

theorem kappa_sq_le {a q : ℝ} (ha : 0 < a) (hb : a ^ (-3 / q) ≤ Real.exp 3) :
    Comparison.kappa a q ^ 2 ≤ Real.exp 6 * a ^ 2 := by
  unfold Comparison.kappa
  have e : a ^ (1 - 3 / q) = a * a ^ (-3 / q) := by
    rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one, neg_div]
  rw [e, mul_pow]
  have h0 : 0 ≤ a ^ (-3 / q) := Real.rpow_nonneg ha.le _
  have h2 : (a ^ (-3 / q)) ^ 2 ≤ Real.exp 6 := by
    calc (a ^ (-3 / q)) ^ 2 ≤ Real.exp 3 ^ 2 := pow_le_pow_left₀ h0 hb 2
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [sq_nonneg a]

/-- **`qκ²/ν = o(1)` and `qκ²(1+2R)^{16}/ν = o(1)` from the budget** (the corresponding source passage, the corresponding source passage). -/
theorem tendsto_q_kappa_sq_div {ν : ℕ → ℝ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hlim2 : Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) * aParam N (ν N) ^ 2 *
      (1 + 2 * RParam N (ν N)) ^ 16 / ν N) atTop (𝓝 0))
    (hb : ∀ᶠ N : ℕ in atTop, aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) ≤ Real.exp 3) :
    Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) *
        Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 *
        (1 + 2 * RParam N (ν N)) ^ 16 / ν N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) *
        Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 / ν N) atTop (𝓝 0) := by
  have hN1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hup : Tendsto (fun N : ℕ => Real.exp 6 * ((qParam N (ν N) : ℝ) * aParam N (ν N) ^ 2 *
      (1 + 2 * RParam N (ν N)) ^ 16 / ν N)) atTop (𝓝 0) := by
    simpa using hlim2.const_mul (Real.exp 6)
  have key : ∀ᶠ N : ℕ in atTop,
      0 ≤ (qParam N (ν N) : ℝ) * Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 / ν N ∧
      (qParam N (ν N) : ℝ) * Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 / ν N ≤
        (qParam N (ν N) : ℝ) * Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 *
          (1 + 2 * RParam N (ν N)) ^ 16 / ν N ∧
      (qParam N (ν N) : ℝ) * Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 *
          (1 + 2 * RParam N (ν N)) ^ 16 / ν N ≤
        Real.exp 6 * ((qParam N (ν N) : ℝ) * aParam N (ν N) ^ 2 *
          (1 + 2 * RParam N (ν N)) ^ 16 / ν N) := by
    filter_upwards [hN1, hb] with N hN hbN
    have hν : 0 < ν N := hpos N hN
    have ha : 0 < aParam N (ν N) := aParam_pos hN hν
    have hR : 0 < RParam N (ν N) := Real.exp_pos _
    have hq : (0 : ℝ) ≤ qParam N (ν N) := Nat.cast_nonneg _
    have hW : 1 ≤ (1 + 2 * RParam N (ν N)) ^ 16 := one_le_pow₀ (by linarith)
    have hk := kappa_sq_le ha hbN
    set κ2 := Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2
    have hκ0 : 0 ≤ κ2 := sq_nonneg _
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_div_iff_of_pos_right hν]
      nlinarith [mul_nonneg hq hκ0]
    · rw [mul_div_assoc', div_le_div_iff_of_pos_right hν]
      have := mul_le_mul_of_nonneg_left hk hq
      have hW0 : 0 ≤ (1 + 2 * RParam N (ν N)) ^ 16 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hW0]
  have h1 : Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) *
      Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 *
      (1 + 2 * RParam N (ν N)) ^ 16 / ν N) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (key.mono fun N h => h.1.trans h.2.1) (key.mono fun N h => h.2.2)
  exact ⟨h1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (key.mono fun N h => h.1) (key.mono fun N h => h.2.1)⟩

/-- **The barrier smallness "for large `N`"** (the corresponding source passage): if `Q_N κ_N² → 0` and
`κ_N Ā_N → 0`, then for all large `N`, every `A₁` with `0 ≤ A₁ ≤ Ā_N` on `[0, t]` satisfies
`C Q κ² B² + C κ A₁ B ≤ 1`. -/
theorem eventually_barrier_small {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) {Q κ Abar : ℕ → ℝ}
    (h1 : Tendsto (fun N => Q N * κ N ^ 2) atTop (𝓝 0))
    (h2 : Tendsto (fun N => κ N * Abar N) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, 0 ≤ κ N → ∀ (t : ℝ) (A1 : ℝ → ℝ), (∀ s ∈ Icc 0 t, 0 ≤ A1 s ∧ A1 s ≤ Abar N) →
      ∀ s ∈ Icc 0 t, C * Q N * κ N ^ 2 * B ^ 2 + C * κ N * A1 s * B ≤ 1 := by
  have hc1 : (0 : ℝ) < 1 / (2 * (C * B ^ 2 + 1)) := by positivity
  have hc2 : (0 : ℝ) < 1 / (2 * (C * B + 1)) := by positivity
  filter_upwards [h1.eventually (Iic_mem_nhds hc1), h2.eventually (Iic_mem_nhds hc2)]
    with N hN1 hN2 hκ t A1 hA s hs
  obtain ⟨hA0, hAs⟩ := hA s hs
  have e1 : C * Q N * κ N ^ 2 * B ^ 2 ≤ 1 / 2 := by
    have hCB : 0 ≤ C * B ^ 2 := by positivity
    calc C * Q N * κ N ^ 2 * B ^ 2 = (C * B ^ 2) * (Q N * κ N ^ 2) := by ring
      _ ≤ (C * B ^ 2) * (1 / (2 * (C * B ^ 2 + 1))) := mul_le_mul_of_nonneg_left hN1 hCB
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have e2 : C * κ N * A1 s * B ≤ 1 / 2 := by
    have hCB : 0 ≤ C * B := by positivity
    calc C * κ N * A1 s * B ≤ (C * B) * (κ N * Abar N) := by
          have := mul_le_mul_of_nonneg_left hAs hκ
          nlinarith [mul_le_mul_of_nonneg_left this hCB]
      _ ≤ (C * B) * (1 / (2 * (C * B + 1))) := mul_le_mul_of_nonneg_left hN2 hCB
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- **The ordinary smallness "for large `N`"** (the corresponding source passage, the corresponding source passage): if `Q_N κ_N² (1+2R_N)^{16} → 0` then
eventually `C Q κ² (B (1+2R)^8)² ≤ 1`. -/
theorem eventually_ordinary_small {C B : ℝ} (hC : 0 ≤ C) {Q κ R : ℕ → ℝ}
    (h1 : Tendsto (fun N => Q N * κ N ^ 2 * (1 + 2 * R N) ^ 16) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, C * Q N * κ N ^ 2 * (B * (1 + 2 * R N) ^ 8) ^ 2 ≤ 1 := by
  have hc : (0 : ℝ) < 1 / (C * B ^ 2 + 1) := by positivity
  filter_upwards [h1.eventually (Iic_mem_nhds hc)] with N hN
  have hCB : 0 ≤ C * B ^ 2 := by positivity
  calc C * Q N * κ N ^ 2 * (B * (1 + 2 * R N) ^ 8) ^ 2
      = (C * B ^ 2) * (Q N * κ N ^ 2 * (1 + 2 * R N) ^ 16) := by ring
    _ ≤ (C * B ^ 2) * (1 / (C * B ^ 2 + 1)) := mul_le_mul_of_nonneg_left hN hCB
    _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith

/-- **`eq:ordinary` smallness discharged by the budget** (the corresponding source passage, the corresponding source passage): with `Q = q/ν`,
`κ = a^{1−3/q}` and `R = RParam`, for all large `N`, `C Q κ² (B (1+2R)^8)² ≤ 1`. -/
theorem eventually_ordinary_small_budget {C B : ℝ} (hC : 0 ≤ C) {ν : ℕ → ℝ}
    (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hlim2 : Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) * aParam N (ν N) ^ 2 *
      (1 + 2 * RParam N (ν N)) ^ 16 / ν N) atTop (𝓝 0))
    (hb : ∀ᶠ N : ℕ in atTop, aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) ≤ Real.exp 3) :
    ∀ᶠ N : ℕ in atTop, C * ((qParam N (ν N) : ℝ) / ν N) *
      Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 *
        (B * (1 + 2 * RParam N (ν N)) ^ 8) ^ 2 ≤ 1 := by
  refine eventually_ordinary_small (B := B) hC ?_
  refine (tendsto_q_kappa_sq_div hpos hlim2 hb).1.congr fun N => ?_
  ring

/-- **`eq:barrier` smallness from the budget and the `A₁` rate** (the corresponding source passage, the corresponding source passage): with
`Q = q/ν` and `κ = a^{1−3/q}`, if `κ_N Ā_N → 0` (hypothesis of `lem:comparison`), then for all
large `N` the smallness hypothesis holds for every `0 ≤ A₁ ≤ Ā_N` on `[0, t]`. -/
theorem eventually_barrier_small_budget {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) {ν : ℕ → ℝ}
    (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hlim2 : Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) * aParam N (ν N) ^ 2 *
      (1 + 2 * RParam N (ν N)) ^ 16 / ν N) atTop (𝓝 0))
    (hb : ∀ᶠ N : ℕ in atTop, aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) ≤ Real.exp 3)
    {Abar : ℕ → ℝ}
    (hA : Tendsto (fun N => Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) * Abar N) atTop
      (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, ∀ (t : ℝ) (A1 : ℝ → ℝ), (∀ s ∈ Icc 0 t, 0 ≤ A1 s ∧ A1 s ≤ Abar N) →
      ∀ s ∈ Icc 0 t, C * ((qParam N (ν N) : ℝ) / ν N) *
        Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2 * B ^ 2 +
        C * Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) * A1 s * B ≤ 1 := by
  have h1 : Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) / ν N *
      Comparison.kappa (aParam N (ν N)) (qParam N (ν N)) ^ 2) atTop (𝓝 0) :=
    (tendsto_q_kappa_sq_div hpos hlim2 hb).2.congr fun N => by ring
  have hN1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  filter_upwards [eventually_barrier_small hC hB h1 hA, hN1] with N hN hN1 t A1 hA1
  have ha : 0 < aParam N (ν N) := aParam_pos hN1 (hpos N hN1)
  exact hN (Real.rpow_nonneg ha.le _) t A1 hA1

end TerminalFieldCoulomb.Hierarchy
