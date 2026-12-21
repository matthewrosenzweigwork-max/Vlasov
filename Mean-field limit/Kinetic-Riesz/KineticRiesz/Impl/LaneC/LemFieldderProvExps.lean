module

public import KineticRiesz.Impl.LaneC.ShiftsDefs

/-!
# lem:fieldder provider support: row exponents and the shift regime (eq:table, eq:params, l.1186-1198, l.1834-1844)

`prov_exps_d3/d4/d5`: exponent inequalities of the rows `d = 3, 4, 5` at scale exponent `c`.
`regime_range2/regime_range3`: the shift regime `ShiftRegime`, PRD-44 N4 (`N^{-1+δ} H^{-α} ≤ 1`) and the bound on
`H`, in the second (`H = N^{-q}`) and third (`H = h₀ r^a`) ranges. Consumer: the provider (LemFieldderV2).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Affine interpolation in normalised form. -/
theorem interp_eq_lam {c₀ c₁ y₀ y₁ c : ℝ} :
    interp c₀ c₁ y₀ y₁ c = y₀ + (c - c₀) / (c₁ - c₀) * (y₁ - y₀) := rfl

theorem lam_mem {c₀ c₁ c : ℝ} (h01 : c₀ < c₁) (h0 : c₀ ≤ c) (h1 : c ≤ c₁) :
    0 ≤ (c - c₀) / (c₁ - c₀) ∧ (c - c₀) / (c₁ - c₀) ≤ 1 := by
  refine ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- Exponent facts of the lem:fieldder provider, row `d = 3` (eq:table, eq:params). -/
theorem prov_exps_d3 {xs c q m₀ : ℝ}
    (hp : IsParamsRow 3 xs 0.38 0.703 c q m₀) :
    (c ≤ 0.703 → 1 / 2 ≤ m₀ ∧ m₀ ≤ 1 ∧ q ≤ m₀ ∧ 1 / 10000 ≤ q ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 10000 →
      -1 + δ - q + alpha 3 0.402 * m₀ ≤ -(1 / 10000) ∧
      ((3 : ℕ) - 1 : ℝ) * (-1 + δ - q) - m₀ * (rho 3 0.402 - alpha 3 0.402 * ((3 : ℕ) - 1 : ℝ)) ≤ -q ∧
      δ / 3 + 1 / 10000 ≤ 2 * q ∧ -1 + δ + alpha 3 0.402 * q ≤ 0) ∧
    (0.703 < c → 1 / 2 ≤ m₀ ∧ m₀ ≤ 1 ∧ 2 / 5 ≤ m₀ - 0.19598 * 0.915 ∧
      (1 / 10000 : ℝ) ≤ 0.19598 * 0.703 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 10000 →
      -1 + δ - 0.19598 * 0.703 + alpha 3 0.402 * m₀ ≤ -(1 / 10000) ∧
      ((3 : ℕ) - 1 : ℝ) * (-1 + δ) - m₀ * (rho 3 0.402 - alpha 3 0.402 * ((3 : ℕ) - 1 : ℝ)) ≤ 0 ∧
      δ / 3 + 1 / 10000 ≤ 2 * (0.19598 * 0.703) ∧
      2 / 5 ≤ 1 - δ - 0.19598 * 0.915 * alpha 3 0.402) := by
  simp only [alpha, rho]
  push_cast
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases hp with ⟨h0, -, h⟩ | ⟨h, -⟩
    · rcases h with ⟨-, hq, hm⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · obtain ⟨l0, l1⟩ := lam_mem (by norm_num) h0 hc
        rw [hq, hm, interp_eq_lam, interp_eq_lam]
        set l := (c - 0.38) / (0.703 - 0.38)
        refine ⟨by linarith, by linarith, by linarith, by linarith, fun δ hδ0 hδ1 => ?_⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · norm_num at h
      · norm_num at h
    · linarith
  · rcases hp with ⟨-, h1, -⟩ | ⟨-, h⟩
    · linarith
    · rcases h with ⟨-, hm⟩ | ⟨h, -⟩
      · rw [hm]
        have e : (0.19598 : ℝ) * 0.703 = 0.13777394 := by norm_num
        refine ⟨by norm_num, by norm_num, by norm_num, by rw [e]; norm_num, fun δ hδ0 hδ1 => ?_⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · norm_num at h

/-- Row `d = 4`. -/
theorem prov_exps_d4 {xs c q m₀ : ℝ}
    (hp : IsParamsRow 4 xs 0.338 0.58 c q m₀) :
    (c ≤ 0.58 → 3 / 10 ≤ m₀ ∧ m₀ ≤ 1 ∧ q ≤ m₀ ∧ 1 / 100 ≤ q ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
      -1 + δ - q + alpha 4 0.455 * m₀ ≤ -(1 / 100) ∧
      ((4 : ℕ) - 1 : ℝ) * (-1 + δ - q) - m₀ * (rho 4 0.455 - alpha 4 0.455 * ((4 : ℕ) - 1 : ℝ)) ≤ -q ∧
      δ / 3 + 1 / 100 ≤ 2 * q ∧ -1 + δ + alpha 4 0.455 * q ≤ 0) ∧
    (0.58 < c → 3 / 10 ≤ m₀ ∧ m₀ ≤ 1 ∧ 3 / 10 ≤ m₀ - 0.08998 * 0.65 ∧
      (1 / 100 : ℝ) ≤ 0.08998 * 0.58 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
      -1 + δ - 0.08998 * 0.58 + alpha 4 0.455 * m₀ ≤ -(1 / 100) ∧
      ((4 : ℕ) - 1 : ℝ) * (-1 + δ) - m₀ * (rho 4 0.455 - alpha 4 0.455 * ((4 : ℕ) - 1 : ℝ)) ≤ 0 ∧
      δ / 3 + 1 / 100 ≤ 2 * (0.08998 * 0.58) ∧
      3 / 10 ≤ 1 - δ - 0.08998 * 0.65 * alpha 4 0.455) := by
  simp only [alpha, rho]
  push_cast
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases hp with ⟨h0, -, h⟩ | ⟨h, -⟩
    · rcases h with ⟨h, -⟩ | ⟨-, hq, hm⟩ | ⟨h, -⟩
      · norm_num at h
      · obtain ⟨l0, l1⟩ := lam_mem (by norm_num) h0 hc
        rw [hq, hm, interp_eq_lam, interp_eq_lam]
        set l := (c - 0.338) / (0.58 - 0.338)
        refine ⟨by linarith, by linarith, by linarith, by linarith, fun δ hδ0 hδ1 => ?_⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · norm_num at h
    · linarith
  · rcases hp with ⟨-, h1, -⟩ | ⟨-, h⟩
    · linarith
    · rcases h with ⟨h, -⟩ | ⟨-, hm⟩
      · norm_num at h
      · rw [hm]
        have e : (0.08998 : ℝ) * 0.58 = 0.0521884 := by norm_num
        refine ⟨by norm_num, by norm_num, by norm_num, by rw [e]; norm_num, fun δ hδ0 hδ1 => ?_⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Row `d = 5` (`0 < x_* < 1/4`; only the second range occurs). -/
theorem prov_exps_d5 {xs c q m₀ : ℝ} (hx0 : 0 < xs) (hx1 : xs < 1 / 4)
    (hp : IsParamsRow 5 xs (1 / 3) (1 / 2) c q m₀) :
    (c ≤ 1 / 2 → 1 / 4 ≤ m₀ ∧ m₀ ≤ 1 ∧ q ≤ m₀ ∧ xs / 10 ≤ q ∧ ∀ δ : ℝ, 0 < δ → δ < xs / 10 →
      -1 + δ - q + alpha 5 (1 / 2 - xs) * m₀ ≤ -(xs / 10) ∧
      ((5 : ℕ) - 1 : ℝ) * (-1 + δ - q) -
        m₀ * (rho 5 (1 / 2 - xs) - alpha 5 (1 / 2 - xs) * ((5 : ℕ) - 1 : ℝ)) ≤ -q ∧
      δ / 3 + xs / 10 ≤ 2 * q ∧ -1 + δ + alpha 5 (1 / 2 - xs) * q ≤ 0) ∧
    (1 / 2 < c → False) := by
  simp only [alpha, rho]
  push_cast
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases hp with ⟨h0, -, h⟩ | ⟨h, -⟩
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hq, hm⟩
      · norm_num at h
      · norm_num at h
      · obtain ⟨l0, l1⟩ := lam_mem (by norm_num) h0 hc
        rw [hq, hm, interp_eq_lam, interp_eq_lam]
        set l := (c - 1 / 3) / (1 / 2 - 1 / 3)
        have hlx : 0 ≤ l * xs := mul_nonneg l0 hx0.le
        have hlx1 : l * xs ≤ xs := by nlinarith
        refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, fun δ hδ0 hδ1 => ?_⟩
        refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
        have hq0 : 0 ≤ 1 / 4 + xs / 3 + l * (0.6 * xs - (1 / 4 + xs / 3)) := by nlinarith
        have hq1 : 1 / 4 + xs / 3 + l * (0.6 * xs - (1 / 4 + xs / 3)) ≤ 1 / 4 + xs / 3 := by
          nlinarith
        have hα : 0 ≤ (5 : ℝ) / 2 + (1 / 2 - xs) := by linarith
        have := mul_le_mul_of_nonneg_left hq1 hα
        nlinarith
    · linarith
  · rcases hp with ⟨-, h1, -⟩ | ⟨-, h⟩
    · linarith
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num at h


theorem rpow_npow_eq {N x : ℝ} (hN : 0 < N) (k : ℕ) : (N ^ x) ^ k = N ^ (x * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]

theorem rpow_rpow_eq {N x y : ℝ} (hN : 0 < N) : (N ^ x) ^ y = N ^ (x * y) := by
  rw [← Real.rpow_mul hN.le]

/-- Second range (`H = N^{-q}`, `M = N^{-m₀}`): the shift regime, PRD-44 N4 and `H ≤ τ`. -/
theorem regime_range2 {d : ℕ} (hd2 : 2 ≤ d) {e κS r₀ δ q m₀ N τ mlo : ℝ} (hN : 2 ≤ N)
    (hρ1 : 1 < rho d e) (hρα : rho d e < alpha d e * ((d : ℝ) - 1)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmlo : mlo ≤ m₀) (hm1 : m₀ ≤ 1) (hqm : q ≤ m₀) (hκq : κS ≤ q)
    (h1 : -1 + δ - q + alpha d e * m₀ ≤ -κS)
    (h2 : ((d : ℝ) - 1) * (-1 + δ - q) - m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)) ≤ -q)
    (h3 : δ / 3 + κS ≤ 2 * q) (h4 : -1 + δ + alpha d e * q ≤ 0)
    (hr₀ : N ^ (-mlo) ≤ r₀) (hτ : N ^ (-κS) ≤ τ) :
    ShiftRegime d e κS 1 r₀ δ N (N ^ (-q)) (N ^ (-m₀)) ∧
      N ^ (-1 + δ) * (N ^ (-q)) ^ (-alpha d e) ≤ 1 ∧ N ^ (-q) ≤ τ := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have mono : ∀ x y : ℝ, x ≤ y → N ^ x ≤ N ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hN1 h
  have hd1 : (((d - 1 : ℕ) : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨⟨hN, hρ1, hρα, hδ0, hδ1, mono _ _ (by linarith), mono _ _ (by linarith),
    mono _ _ (by linarith), (mono _ _ (by linarith)).trans hr₀, ?_, ?_, ?_⟩, ?_,
    (mono _ _ (by linarith)).trans hτ⟩
  · show N ^ (-1 + δ) * N ^ (-q) * (N ^ (-m₀)) ^ (-alpha d e) ≤ N ^ (-κS)
    rw [rpow_rpow_eq hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact mono _ _ (by nlinarith)
  · rw [← Real.rpow_add hN0, rpow_npow_eq hN0, rpow_rpow_eq hN0, ← Real.rpow_add hN0, hd1]
    exact mono _ _ (by nlinarith)
  · rw [← Real.rpow_natCast, rpow_rpow_eq hN0]
    exact mono _ _ (by push_cast; linarith)
  · rw [rpow_rpow_eq hN0, ← Real.rpow_add hN0]
    calc N ^ (-1 + δ + -q * -alpha d e) ≤ N ^ (0 : ℝ) := mono _ _ (by nlinarith)
      _ = 1 := Real.rpow_zero N

/-- Third range (`H = h₀ r^a`, `r = N^{-c}`, `c₁ < c ≤ c₂`, `M = N^{-m₀}`). -/
theorem regime_range3 {d : ℕ} (hd2 : 2 ≤ d) {e κS r₀ δ m₀ N a c c₁ c₂ h₀ g mlo : ℝ}
    (hN : 2 ≤ N) (hρ1 : 1 < rho d e) (hρα : rho d e < alpha d e * ((d : ℝ) - 1))
    (hα1 : 1 ≤ alpha d e) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a) (hc₁0 : 0 < c₁) (hc1 : c₁ < c)
    (hc2 : c ≤ c₂)
    (hh0 : 0 < h₀) (hh1 : h₀ ≤ 1) (hmlo : mlo ≤ m₀) (hm1 : m₀ ≤ 1) (hgm : g ≤ m₀ - a * c₂)
    (hκ : κS ≤ a * c₁) (h1 : -1 + δ - a * c₁ + alpha d e * m₀ ≤ -κS)
    (h2 : ((d : ℝ) - 1) * (-1 + δ) - m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)) ≤ 0)
    (h3 : δ / 3 + κS ≤ 2 * (a * c₁)) (h4 : g ≤ 1 - δ - a * c₂ * alpha d e)
    (hr₀ : N ^ (-mlo) ≤ r₀) (hNg : N ^ (-g) ≤ h₀ ^ alpha d e) :
    ShiftRegime d e κS 1 r₀ δ N (h₀ * (N ^ (-c)) ^ a) (N ^ (-m₀)) ∧
      N ^ (-1 + δ) * (h₀ * (N ^ (-c)) ^ a) ^ (-alpha d e) ≤ 1 ∧
      h₀ * (N ^ (-c)) ^ a ≤ h₀ := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have mono : ∀ x y : ℝ, x ≤ y → N ^ x ≤ N ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hN1 h
  have hd1 : (((d - 1 : ℕ) : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc0 : 0 < c := hc₁0.trans hc1
  rw [rpow_rpow_eq hN0]
  have hHle : N ^ (-c * a) ≤ N ^ (-(a * c₁)) := mono _ _ (by nlinarith)
  have hHpos : 0 < N ^ (-c * a) := Real.rpow_pos_of_pos hN0 _
  have hHh : h₀ * N ^ (-c * a) ≤ N ^ (-c * a) := by nlinarith
  have hH1 : h₀ * N ^ (-c * a) ≤ 1 :=
    hHh.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith))
  have hHp : 0 < h₀ * N ^ (-c * a) := mul_pos hh0 hHpos
  have hhα : h₀ ^ alpha d e ≤ h₀ := by
    calc h₀ ^ alpha d e ≤ h₀ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hα1
      _ = h₀ := Real.rpow_one h₀
  refine ⟨⟨hN, hρ1, hρα, hδ0, hδ1, mono _ _ (by linarith), ?_, ?_,
    (mono _ _ (by linarith)).trans hr₀, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- M ≤ H
    calc N ^ (-m₀) = N ^ (-(m₀ - a * c₂)) * N ^ (-(a * c₂)) := by
          rw [← Real.rpow_add hN0]; ring_nf
      _ ≤ h₀ * N ^ (-c * a) := by
          refine mul_le_mul ((mono _ _ (by linarith)).trans (hNg.trans hhα))
            (mono _ _ (by nlinarith)) (Real.rpow_pos_of_pos hN0 _).le hh0.le
  · exact hHh.trans (hHle.trans (mono _ _ (by linarith)))
  · show N ^ (-1 + δ) * (h₀ * N ^ (-c * a)) * (N ^ (-m₀)) ^ (-alpha d e) ≤ N ^ (-κS)
    rw [rpow_rpow_eq hN0]
    calc N ^ (-1 + δ) * (h₀ * N ^ (-c * a)) * N ^ (-m₀ * -alpha d e)
        ≤ N ^ (-1 + δ) * N ^ (-(a * c₁)) * N ^ (-m₀ * -alpha d e) := by
          gcongr; exact hHh.trans hHle
      _ = N ^ (-1 + δ + -(a * c₁) + -m₀ * -alpha d e) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      _ ≤ N ^ (-κS) := mono _ _ (by nlinarith)
  · rw [mul_pow, rpow_npow_eq hN0, rpow_rpow_eq hN0, hd1]
    have hHd : (h₀ * N ^ (-c * a)) ^ (d - 1) ≤ h₀ * N ^ (-c * a) :=
      pow_le_of_le_one hHp.le hH1 (by omega)
    have hX : N ^ ((-1 + δ) * ((d : ℝ) - 1)) * N ^ (-m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)))
        ≤ 1 := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith)
    have hA : 0 ≤ N ^ ((-1 + δ) * ((d : ℝ) - 1)) := (Real.rpow_pos_of_pos hN0 _).le
    have hB : 0 ≤ N ^ (-m₀ * (rho d e - alpha d e * ((d : ℝ) - 1))) :=
      (Real.rpow_pos_of_pos hN0 _).le
    calc N ^ ((-1 + δ) * ((d : ℝ) - 1)) * (h₀ * N ^ (-c * a)) ^ (d - 1) *
          N ^ (-m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)))
        ≤ N ^ ((-1 + δ) * ((d : ℝ) - 1)) * (h₀ * N ^ (-c * a)) *
          N ^ (-m₀ * (rho d e - alpha d e * ((d : ℝ) - 1))) := by gcongr
      _ = (N ^ ((-1 + δ) * ((d : ℝ) - 1)) *
          N ^ (-m₀ * (rho d e - alpha d e * ((d : ℝ) - 1)))) * (h₀ * N ^ (-c * a)) := by ring
      _ ≤ 1 * (h₀ * N ^ (-c * a)) := by gcongr
      _ = _ := one_mul _
  · have hsq : (h₀ * N ^ (-c * a)) ^ 2 ≤ (N ^ (-(a * c₁))) ^ 2 :=
      pow_le_pow_left₀ hHp.le (hHh.trans hHle) 2
    refine hsq.trans ?_
    rw [← Real.rpow_natCast, rpow_rpow_eq hN0]
    exact mono _ _ (by push_cast; linarith)
  · rw [Real.mul_rpow hh0.le hHpos.le, rpow_rpow_eq hN0]
    have hca : c * a * alpha d e ≤ c₂ * a * alpha d e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 ha.le) (by linarith)
    have hg' : N ^ (-1 + δ) * N ^ (-c * a * -alpha d e) ≤ N ^ (-g) := by
      rw [← Real.rpow_add hN0]; exact mono _ _ (by linarith)
    have hhinv : 0 < h₀ ^ (-alpha d e) := Real.rpow_pos_of_pos hh0 _
    calc N ^ (-1 + δ) * (h₀ ^ (-alpha d e) * N ^ (-c * a * -alpha d e))
        = h₀ ^ (-alpha d e) * (N ^ (-1 + δ) * N ^ (-c * a * -alpha d e)) := by ring
      _ ≤ h₀ ^ (-alpha d e) * h₀ ^ alpha d e := by gcongr; exact hg'.trans hNg
      _ = 1 := by rw [← Real.rpow_add hh0]; simp
  · exact mul_le_of_le_one_right hh0.le
      (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith))

end KineticRiesz.Impl.LaneC.LemFieldderAux
