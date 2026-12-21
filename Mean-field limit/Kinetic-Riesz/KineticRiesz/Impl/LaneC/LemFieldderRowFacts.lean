module

public import KineticRiesz.Impl.LaneC.LemFieldderProvExps

/-!
# lem:fieldder provider support: per-row facts (eq:table, eq:params, eq:floor; l.1186-1198, l.1232-1234, l.1834-1844)

`row_facts`: for the rows `d = 3, 4, 5` of eq:table (the only rows allowed by `3 ≤ d ≤ 5`), the exponent facts used by
the provider: `e < 1/2`, `1 < α`, `1 + s ≤ α` (eq:range), `α + 1 < d`, `1 < ρ < α (d-1)`, `c₂ (α-1) < 1`, and the
eq:params inequalities in the second and third ranges (`prov_exps_d3/d4/d5`).
`bb_bounds`: `N^{-c₂β} ≤ b ≤ 1` for `b = max{r^β, λ^{2/3}}` (eq:floor) when `N^{-c₂} ≤ r ≤ 1` and `c₂(α-1+κ) ≤ 1`.
`rpow_neg_logdiv`: `N^{-(-log r/log N)} = r`. `eventually_rpow_neg_le`: `N^{-x} ≤ y` for all large `N`.
Consumer: the provider core `fieldder_core` (LemFieldderCore).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open Set Filter Topology KineticRiesz KineticRiesz.Exponents

/-- `N^{-c} = r` for the scale exponent `c = -log r / log N`. -/
theorem rpow_neg_logdiv {N r : ℝ} (hN : 1 < N) (hr : 0 < r) :
    N ^ (-(-Real.log r / Real.log N)) = r := by
  have hN0 : 0 < N := by linarith
  have hl : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  rw [Real.rpow_def_of_pos hN0, show Real.log N * -(-Real.log r / Real.log N) = Real.log r by
    field_simp, Real.exp_log hr]

/-- For `x, y > 0`, eventually `N^{-x} ≤ y`. -/
theorem eventually_rpow_neg_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-x) ≤ y := by
  have h := (tendsto_rpow_neg_atTop hx).comp tendsto_natCast_atTop_atTop
  exact ((tendsto_order.1 h).2 y hy).mono fun N hN => le_of_lt hN

/-- eq:floor: `N^{-c₂β} ≤ b ≤ 1`. -/
theorem bb_bounds {d : ℕ} {e κ c₂ N r : ℝ} (hN : 1 ≤ N) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hNr : N ^ (-c₂) ≤ r) (hc₂ : 0 ≤ c₂) (hβ : 0 ≤ beta e)
    (hακ : 0 ≤ alpha d e - 1 + κ) (hc : c₂ * (alpha d e - 1 + κ) ≤ 1) :
    N ^ (-(c₂ * beta e)) ≤ bb d e κ N r ∧ bb d e κ N r ≤ 1 := by
  have hN0 : 0 < N := by linarith
  have hNc : 0 < N ^ (-c₂) := Real.rpow_pos_of_pos hN0 _
  refine ⟨?_, max_le (Real.rpow_le_one hr0.le hr1 hβ) ?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    rw [neg_mul_eq_neg_mul, Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow hNc.le hNr hβ
  · have hlam0 : 0 ≤ lam d e κ N r := by unfold lam; positivity
    refine Real.rpow_le_one hlam0 ?_ (by norm_num)
    unfold lam
    have h1 : r ^ (1 - alpha d e - κ) ≤ (N ^ (-c₂)) ^ (1 - alpha d e - κ) :=
      Real.rpow_le_rpow_of_nonpos hNc hNr (by linarith)
    have h2 : (N ^ (-c₂)) ^ (1 - alpha d e - κ) ≤ N := by
      rw [← Real.rpow_mul hN0.le]
      calc N ^ (-c₂ * (1 - alpha d e - κ)) ≤ N ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)
        _ = N := Real.rpow_one N
    calc N⁻¹ * r ^ (1 - alpha d e - κ) ≤ N⁻¹ * N :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hN0.le)
      _ = 1 := inv_mul_cancel₀ hN0.ne'

/-- The per-row facts used by the provider (rows `d = 3, 4, 5` of eq:table). -/
theorem row_facts {d : ℕ} {s e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hrange : EqRange d s) (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    (d = 5 → 0 < xs ∧ xs < 1 / 4) ∧ 0 ≤ e ∧ e < 1 / 2 ∧ 1 < alpha d e ∧ 1 + s ≤ alpha d e ∧
    alpha d e + 1 < d ∧ 1 < rho d e ∧ rho d e < alpha d e * ((d : ℝ) - 1) ∧ 0 < a ∧ 0 < c₀ ∧
    0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ * (alpha d e - 1) < 1 ∧
    ∃ κS δ₁ mlo g : ℝ, 0 < κS ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧ 0 < mlo ∧ 0 < g ∧
      (∀ c q m₀ : ℝ, IsParamsRow d xs c₀ c₁ c q m₀ → c ≤ c₁ →
        mlo ≤ m₀ ∧ m₀ ≤ 1 ∧ q ≤ m₀ ∧ κS ≤ q ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
          -1 + δ - q + alpha d e * m₀ ≤ -κS ∧
          ((d : ℝ) - 1) * (-1 + δ - q) - m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)) ≤ -q ∧
          δ / 3 + κS ≤ 2 * q ∧ -1 + δ + alpha d e * q ≤ 0) ∧
      (∀ c q m₀ : ℝ, IsParamsRow d xs c₀ c₁ c q m₀ → c₁ < c →
        mlo ≤ m₀ ∧ m₀ ≤ 1 ∧ g ≤ m₀ - a * c₂ ∧ κS ≤ a * c₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
          -1 + δ - a * c₁ + alpha d e * m₀ ≤ -κS ∧
          ((d : ℝ) - 1) * (-1 + δ) - m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)) ≤ 0 ∧
          δ / 3 + κS ≤ 2 * (a * c₁) ∧ g ≤ 1 - δ - a * c₂ * alpha d e) := by
  rcases hrow with ⟨hd, -⟩ | ⟨hd, he, ha, h0, h1, h2⟩ | ⟨hd, he, ha, h0, h1, h2⟩ |
      ⟨hd, he, ha, h0, h1, h2⟩ | ⟨hd, -⟩
  · omega
  · -- d = 3
    subst hd he ha h0 h1 h2
    have hs : s ≤ 0.902 := by
      rcases hrange with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · norm_num at h
      · exact h
      · norm_num at h
      · norm_num at h
    refine ⟨fun h => by norm_num at h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      1 / 10000, 1 / 10000, 1 / 2, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, fun c q m₀ hp hc => (prov_exps_d3 hp).1 hc,
      fun c q m₀ hp hc => (prov_exps_d3 hp).2 hc⟩
    all_goals (try simp only [alpha, rho] at *)
    all_goals (try push_cast at *)
    all_goals (try norm_num at *)
    all_goals linarith
  · -- d = 4
    subst hd he ha h0 h1 h2
    have hs : s ≤ 1.455 := by
      rcases hrange with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · norm_num at h
      · norm_num at h
      · exact h
      · norm_num at h
    refine ⟨fun h => by norm_num at h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      1 / 100, 1 / 100, 3 / 10, 3 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, fun c q m₀ hp hc => (prov_exps_d4 hp).1 hc,
      fun c q m₀ hp hc => (prov_exps_d4 hp).2 hc⟩
    all_goals (try simp only [alpha, rho] at *)
    all_goals (try push_cast at *)
    all_goals (try norm_num at *)
    all_goals linarith
  · -- d = 5
    subst hd he ha h0 h1 h2
    obtain ⟨hx0, hx1, hs⟩ := hx le_rfl
    refine ⟨fun _ => ⟨hx0, hx1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hx0, ?_, ?_, ?_, ?_,
      a / 10, a / 10, 1 / 4, 1, by positivity, by positivity, by linarith, by norm_num,
      by norm_num, fun c q m₀ hp hc => (prov_exps_d5 hx0 hx1 hp).1 hc,
      fun c q m₀ hp hc => ((prov_exps_d5 hx0 hx1 hp).2 hc).elim⟩
    all_goals (try simp only [alpha, rho] at *)
    all_goals (try push_cast at *)
    all_goals (try norm_num at *)
    all_goals linarith
  · omega

end KineticRiesz.Impl.LaneC.LemFieldderAux
