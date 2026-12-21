module

public import KineticRiesz.Exponents.Defs
public import KineticRiesz.Exponents.Basic
public import KineticRiesz.Exponents.Dim2

/-!
# app:A#pair-params: exponent arithmetic for the assembly of lem:pair

Author: worker-D. Reviewer: worker-C (consumer). Quarantined impl helper
(namespace `KineticRiesz.Impl.LaneD.PairParams`), not an anchor.

Source: `Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex`.
* l.1185, l.1200-1201: `r = N^{-c}`, `h = h₀ r^a`, `r₀` so small that `r < h`.
* l.1278: `R = r^{.46}` (d = 2).
* l.1232-1233 (eq:floor): `λ = N⁻¹ r^{1-α-κ}`, `b = max{r^β, λ^{2/3}}`, `λ = o(1)` uniformly.
* l.1324-1325: `L ≤ C(1 + 1_{d=2} N⁻¹ R^{-α-1})`, `h²L ≪ 1`.
* l.1325-1331: displacement `≤ C 1_{d=2} N⁻¹ h R^{-α}`, and in dimension two
  `N⁻¹ h R^{-α} ≤ Cλ ≤ Cb` because `a - .46α + α - 1 > 0`.
* l.1410: `d + 1 - 2α = 2x_*`; l.1467: `p < d` and `r < h`.
* l.8465-8476 (App. A, d = 2 list): `.46(α+1) - 2a < 1/c₀`, `.46α - a < α - 1`, `.46ρ > 1 - ρ`,
  `.46α < ρ + a`.

The kernel exponent enters through `s ≤ α - 1` (the increase of the exponent, l.1136-1137); the
force of the other particle carries the normalization `(N-1)⁻¹` (eq:partner), so `N ≥ 2` and the
constant `2` absorbs `(N-1)⁻¹ ≤ 2N⁻¹`.
-/

set_option autoImplicit false

public section

open Set

namespace KineticRiesz.Impl.LaneD.PairParams

open KineticRiesz.Exponents

/-- `(N-1)⁻¹ ≤ 2 N⁻¹` for `N ≥ 2`. -/
theorem inv_sub_one_le_two_mul_inv {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ) - 1)⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← div_eq_mul_inv, inv_le_comm₀ (by linarith) (by positivity), inv_div,
    div_le_iff₀ (by linarith)]
  linarith

/-- `R^{-(1+s+j)} ≤ r^{-.46(α+j)}` for `R = r^{.46}`, `0 < r ≤ 1`, `s ≤ α - 1`, `j ≥ 0`. -/
theorem R_rpow_le {r s al j : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : s ≤ al - 1) :
    (r ^ (0.46 : ℝ)) ^ (-(1 + s) - j) ≤ r ^ (-(0.46 * (al + j))) := by
  rw [← Real.rpow_mul hr0.le]
  exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by nlinarith)

/-- l.1330-1331 (first inequality), d = 2: `(N-1)⁻¹ h R^{-(1+s)} ≤ 2 h₀ λ` with `h = h₀ r^a`,
`R = r^{.46}`, `λ = N⁻¹ r^{1-α-κ}`, for `0 < r ≤ 1`, `s ≤ α - 1`, `κ ≥ 0`, because
`a - .46α + α - 1 > 0`. (`N⁻¹hR^{-α} ≤ Cλ` with `C = 2h₀`.) -/
theorem pair_disp_le_lam {e a κ s h₀ r : ℝ} {N : ℕ} (hN : 2 ≤ N) (hh₀ : 0 ≤ h₀)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : s ≤ alpha 2 e - 1) (hκ : 0 ≤ κ)
    (hX8 : 0 < a - 0.46 * alpha 2 e + alpha 2 e - 1) :
    ((N : ℝ) - 1)⁻¹ * (h₀ * r ^ a) * (r ^ (0.46 : ℝ)) ^ (-(1 + s)) ≤
      2 * h₀ * lam 2 e κ N r := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hR : (r ^ (0.46 : ℝ)) ^ (-(1 + s)) ≤ r ^ (-(0.46 * alpha 2 e)) := by
    simpa using R_rpow_le (j := 0) hr0 hr1 hs
  have hpow : r ^ a * r ^ (-(0.46 * alpha 2 e)) ≤ r ^ (1 - alpha 2 e - κ) := by
    rw [← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
  have hinv := inv_sub_one_le_two_mul_inv hN
  have h1 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hra : 0 ≤ r ^ a := Real.rpow_nonneg hr0.le _
  have hRn : 0 ≤ (r ^ (0.46 : ℝ)) ^ (-(1 + s)) := Real.rpow_nonneg (Real.rpow_nonneg hr0.le _) _
  calc ((N : ℝ) - 1)⁻¹ * (h₀ * r ^ a) * (r ^ (0.46 : ℝ)) ^ (-(1 + s))
      ≤ (2 * (N : ℝ)⁻¹) * (h₀ * r ^ a) * r ^ (-(0.46 * alpha 2 e)) := by
        gcongr
    _ = 2 * h₀ * ((N : ℝ)⁻¹ * (r ^ a * r ^ (-(0.46 * alpha 2 e)))) := by ring
    _ ≤ 2 * h₀ * ((N : ℝ)⁻¹ * r ^ (1 - alpha 2 e - κ)) := by gcongr
    _ = 2 * h₀ * lam 2 e κ N r := by rw [lam]

/-- `λ = o(1)` on the range (l.1235, l.1330): `λ ≤ 1` when `N^{-c₀} ≤ r`, `N ≥ 1`,
`α - 1 + κ ≥ 0` and `c₀(α - 1 + κ) ≤ 1`. -/
theorem lam_le_one {d : ℕ} {e κ c₀ r : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hr : (N : ℝ) ^ (-c₀) ≤ r) (hk : 0 ≤ alpha d e - 1 + κ)
    (hX : c₀ * (alpha d e - 1 + κ) ≤ 1) : lam d e κ N r ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hpos : 0 < (N : ℝ) ^ (-c₀) := Real.rpow_pos_of_pos hNpos _
  have h1 : r ^ (1 - alpha d e - κ) ≤ ((N : ℝ) ^ (-c₀)) ^ (1 - alpha d e - κ) :=
    Real.rpow_le_rpow_of_nonpos hpos hr (by linarith)
  have h2 : ((N : ℝ) ^ (-c₀)) ^ (1 - alpha d e - κ) ≤ (N : ℝ) := by
    rw [← Real.rpow_mul hNpos.le]
    calc (N : ℝ) ^ (-c₀ * (1 - alpha d e - κ)) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
      _ = N := Real.rpow_one _
  rw [lam, inv_mul_le_iff₀ hNpos, mul_one]
  exact h1.trans h2

/-- l.1330-1331 (second inequality): `λ ≤ b` when `0 ≤ λ ≤ 1` (`b ≥ λ^{2/3} ≥ λ`). -/
theorem lam_le_bb {d : ℕ} {e κ N r : ℝ} (h0 : 0 ≤ lam d e κ N r) (h1 : lam d e κ N r ≤ 1) :
    lam d e κ N r ≤ bb d e κ N r := by
  refine le_trans ?_ (le_max_right _ _)
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact Real.rpow_nonneg le_rfl _
  · calc lam d e κ N r = lam d e κ N r ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ lam d e κ N r ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)

/-- `λ ≥ 0` for `N ≥ 0`, `r ≥ 0`. -/
theorem lam_nonneg {d : ℕ} {e κ N r : ℝ} (hN : 0 ≤ N) (hr : 0 ≤ r) : 0 ≤ lam d e κ N r :=
  mul_nonneg (inv_nonneg.2 hN) (Real.rpow_nonneg hr _)

/-- l.1324-1325 (`h²L ≪ 1`), d = 2: with `h = h₀ r^a`, `R = r^{.46}`, the `N`-dependent part of the
Lipschitz constant satisfies `h² (N-1)⁻¹ R^{-(1+s)-1} ≤ 2h₀²` on `N^{-c₀} ≤ r ≤ 1`, `s ≤ α - 1`,
because `.46(α+1) - 2a < 1/c₀` (App. A l.8465). -/
theorem pair_h2L_le {e a s h₀ c₀ r : ℝ} {N : ℕ} (hN : 2 ≤ N) (hc₀ : 0 < c₀)
    (hr : (N : ℝ) ^ (-c₀) ≤ r) (hr1 : r ≤ 1) (hs : s ≤ alpha 2 e - 1)
    (hX7 : 0.46 * (alpha 2 e + 1) - 2 * a < 1 / c₀) :
    (h₀ * r ^ a) ^ 2 * (((N : ℝ) - 1)⁻¹ * (r ^ (0.46 : ℝ)) ^ (-(1 + s) - 1)) ≤ 2 * h₀ ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hpos : 0 < (N : ℝ) ^ (-c₀) := Real.rpow_pos_of_pos hNpos _
  have hr0 : 0 < r := hpos.trans_le hr
  have hR := R_rpow_le (j := 1) hr0 hr1 hs
  set E := 2 * a - 0.46 * (alpha 2 e + 1) with hE
  have hkey : (N : ℝ)⁻¹ * r ^ E ≤ 1 := by
    rw [inv_mul_le_iff₀ hNpos, mul_one]
    rcases le_or_gt 0 E with hE0 | hE0
    · exact (Real.rpow_le_one hr0.le hr1 hE0).trans hN1
    · calc r ^ E ≤ ((N : ℝ) ^ (-c₀)) ^ E := Real.rpow_le_rpow_of_nonpos hpos hr hE0.le
        _ = (N : ℝ) ^ (-c₀ * E) := (Real.rpow_mul hNpos.le _ _).symm
        _ ≤ (N : ℝ) ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
            have : -E < 1 / c₀ := by rw [hE]; linarith
            rw [lt_div_iff₀ hc₀] at this
            nlinarith
        _ = N := Real.rpow_one _
  have hsplit : (r ^ a) ^ 2 * r ^ (-(0.46 * (alpha 2 e + 1))) = r ^ E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0, hE]
    norm_num
    ring_nf
  have hinv := inv_sub_one_le_two_mul_inv hN
  have h1 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hRn : 0 ≤ (r ^ (0.46 : ℝ)) ^ (-(1 + s) - 1) :=
    Real.rpow_nonneg (Real.rpow_nonneg hr0.le _) _
  calc (h₀ * r ^ a) ^ 2 * (((N : ℝ) - 1)⁻¹ * (r ^ (0.46 : ℝ)) ^ (-(1 + s) - 1))
      ≤ (h₀ * r ^ a) ^ 2 * ((2 * (N : ℝ)⁻¹) * r ^ (-(0.46 * (alpha 2 e + 1)))) := by
        gcongr
    _ = 2 * h₀ ^ 2 * ((N : ℝ)⁻¹ * ((r ^ a) ^ 2 * r ^ (-(0.46 * (alpha 2 e + 1))))) := by ring
    _ = 2 * h₀ ^ 2 * ((N : ℝ)⁻¹ * r ^ E) := by rw [hsplit]
    _ ≤ 2 * h₀ ^ 2 * 1 := by gcongr
    _ = 2 * h₀ ^ 2 := mul_one _

/-- `r < h` (l.1200-1201, l.1467): for `a < 1` and `h₀ > 0` there is `r̄ > 0` with `r < h₀ r^a`
for `0 < r ≤ r̄`. -/
theorem exists_lt_h {a h₀ : ℝ} (ha : a < 1) (hh₀ : 0 < h₀) :
    ∃ rbar > 0, ∀ r : ℝ, 0 < r → r ≤ rbar → r < h₀ * r ^ a := by
  refine ⟨(h₀ / 2) ^ (1 - a)⁻¹, Real.rpow_pos_of_pos (by positivity) _, fun r hr0 hr => ?_⟩
  have h1a : 0 < 1 - a := by linarith
  have hle : r ^ (1 - a) ≤ h₀ / 2 := by
    calc r ^ (1 - a) ≤ ((h₀ / 2) ^ (1 - a)⁻¹) ^ (1 - a) :=
          Real.rpow_le_rpow hr0.le hr h1a.le
      _ = h₀ / 2 := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1a.ne', Real.rpow_one]
  have hsplit : r = r ^ (1 - a) * r ^ a := by
    rw [← Real.rpow_add hr0]; simp
  have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr0 _
  calc r = r ^ (1 - a) * r ^ a := hsplit
    _ ≤ h₀ / 2 * r ^ a := by gcongr
    _ < h₀ * r ^ a := by nlinarith

/-- l.1410: `d + 1 - 2α = 2x_*`. -/
theorem dim_add_one_sub_two_alpha (d : ℕ) (e : ℝ) :
    (d : ℝ) + 1 - 2 * alpha d e = 2 * xStar e := by
  simp only [alpha, xStar]; ring

/-- l.1551-1552, d = 2: `3 - 2α = 2x_*` and `α + ρ = 2`. -/
theorem d2_identities (e : ℝ) : 3 - 2 * alpha 2 e = 2 * xStar e ∧ alpha 2 e + rho 2 e = 2 := by
  simp only [alpha, xStar, rho]; constructor <;> push_cast <;> ring

/-- l.1467: `p < d` for `1 < p < 2 ≤ d`. -/
theorem p_lt_dim {p : ℝ} {d : ℕ} (hp : p < 2) (hd : 2 ≤ d) : p < d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- `a < 1` for every row of eq:table (l.1186-1195) with `ε ≥ 0`, `e₂ > 0` and `x_* < 1`. -/
theorem tableRow_a_lt_one {d : ℕ} {e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hε : 0 ≤ ε) (he₂ : 0 < e₂)
    (hxs : xs < 1) (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) : a < 1 := by
  rcases hrow with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
  · simp only [xStar]; linarith
  · norm_num
  · norm_num
  · exact hxs
  · exact hxs

/-- app:A#pair-params, d = 2 (App. A l.8465-8476, with the quantifier order of eq:table and of
lem:pair: `e` close to `5 - √22`, then `ε`, then `κ`). For the `d = 2` row of eq:table:
`0 < a < 1`, `0 < c₀`, `.46(α+1) - 2a < 1/c₀` (`h²L ≪ 1`), `a - .46α + α - 1 > 0`
(`N⁻¹hR^{-α} ≤ Cλ`), `.46ρ > 1 - ρ`, `.46α < ρ + a`, `3 - 2α = 2x_*`, `α + ρ = 2`, and for small
`κ > 0`, `0 ≤ α - 1 + κ` and `c₀(α - 1 + κ) < 1` (`λ ≤ 1` on `N^{-c₀} ≤ r`). -/
theorem pair_params_d2 : ∃ θ₁ > 0, ∀ e₂ : ℝ, 5 - Real.sqrt 22 - θ₁ < e₂ → e₂ < 5 - Real.sqrt 22 →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ xs e a c₀ c₁ c₂ : ℝ, IsTableRow 2 e₂ xs ε e a c₀ c₁ c₂ →
      (0 < a ∧ a < 1 ∧ 0 < c₀ ∧
        0.46 * (alpha 2 e + 1) - 2 * a < 1 / c₀ ∧
        0 < a - 0.46 * alpha 2 e + alpha 2 e - 1 ∧
        1 - rho 2 e < 0.46 * rho 2 e ∧
        0.46 * alpha 2 e < rho 2 e + a ∧
        3 - 2 * alpha 2 e = 2 * xStar e ∧ alpha 2 e + rho 2 e = 2) ∧
      ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
        0 ≤ alpha 2 e - 1 + κ ∧ c₀ * (alpha 2 e - 1 + κ) < 1 := by
  obtain ⟨e₀, he₀, H⟩ := d2_exponents
  obtain ⟨hs1, hs2⟩ := five_sub_sqrt22_bounds
  refine ⟨5 - Real.sqrt 22 - max e₀ (3 / 10), by
    have := max_lt he₀ (show (3 / 10 : ℝ) < 5 - Real.sqrt 22 by linarith); linarith,
    fun e₂ he₂ he₂' => ?_⟩
  have hmax : max e₀ (3 / 10) < e₂ := by linarith
  have he3 : 3 / 10 < e₂ := lt_of_le_of_lt (le_max_right _ _) hmax
  obtain ⟨ε₀, hε₀, H2⟩ := H e₂ (lt_of_le_of_lt (le_max_left _ _) hmax) he₂'
  refine ⟨min ε₀ (1 / 1000), lt_min hε₀ (by norm_num), ?_⟩
  rintro ε ⟨hε, hεlt⟩ xs e a c₀ c₁ c₂ hrow
  have hrow2 : e = e₂ ∧ a = 2 * xStar e₂ - ε ∧ c₀ = 1 / rho 2 e₂ + ε := by
    rcases hrow with ⟨-, h1, h2, h3, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨h1, h2, h3⟩
    all_goals norm_num at h
  obtain ⟨rfl, rfl, rfl⟩ := hrow2
  have hε1 : ε < 1 / 1000 := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨⟨ha0, -, -, -, hc⟩, γ, hγ, hB⟩ := H2 ε hε (lt_of_lt_of_le hεlt (min_le_left _ _))
  obtain ⟨-, -, htb⟩ := hB 0 ⟨le_rfl, by
    have : (0 : ℝ) < rho 2 e := by simp only [rho, alpha]; push_cast; linarith
    have := one_div_pos.2 this
    linarith⟩
  have t0 := htb 0
  have t1 := htb 1
  have t2 := htb 2
  have t3 := htb 3
  simp only [twoBodyPowersD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] at t0 t1 t2 t3
  have hα : alpha 2 e = 1 + e := by rw [alpha]; push_cast; ring
  have hρ : rho 2 e = 1 - e := by rw [rho, alpha]; push_cast; ring
  have hρpos : 0 < rho 2 e := by rw [hρ]; linarith
  have hc0 : 0 < 1 / rho 2 e + ε := by have := one_div_pos.2 hρpos; linarith
  obtain ⟨hid1, hid2⟩ := d2_identities e
  refine ⟨⟨ha0, by simp only [xStar]; linarith, hc0, by linarith, by linarith, by linarith,
    by linarith, hid1, hid2⟩, ?_⟩
  -- κ₁ from the slack of `c₀(α - 1) < 1`
  have hs : 0 < 1 - (1 / rho 2 e + ε) * (alpha 2 e - 1) := by linarith
  refine ⟨(1 - (1 / rho 2 e + ε) * (alpha 2 e - 1)) / (1 / rho 2 e + ε), by positivity, ?_⟩
  rintro κ ⟨hκ0, hκ1⟩
  rw [lt_div_iff₀ hc0] at hκ1
  refine ⟨by rw [hα]; linarith, by nlinarith⟩

end KineticRiesz.Impl.LaneD.PairParams
