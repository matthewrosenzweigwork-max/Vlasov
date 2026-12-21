module

public import KineticRiesz.Impl.LaneC.LemFieldderRowFacts
public import KineticRiesz.Impl.LaneC.ShiftsDefs
public import KineticRiesz.Impl.LaneC.PropGradientExp

/-!
# prop:gradient G13, T conjunct, part T1 (author E, reviewer C): parameter discharge in the third range

Third range `N^{-c₂} ≤ r < N^{-c₁}` of a row `d ∈ {3,4,5}` of eq:table, with `c = -log r / log N`, `(q, m₀)` an eq:params pair
at `c`, `h = h₀ r^a`, `H = h`, `M = N^{-m₀}`: the shift regime `ShiftRegime d e κS 1 r₀ δ N h M` holds for all large `N`,
with `κS`, `δ₁` from the staged `row_facts` (third-range clause), `K₀ = 1` (from `m₀ ≤ 1`); `N₀` depends on `h₀` and `r₀` only
(`tasm_regime`). The rate (eq:Tbound) `𝒜 (Λ + h² + b^{3/2}) ≤ N^{-γ}` from the staged G10 `fine_table`/`fine_bound_le`
(`tasm_rate`), and the absorption of the main and bad-event terms of `E[T_ξ(Zdel)²]` into `(𝒜 (Λ + h² + b^{3/2}))²`
(`tasm_absorb`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open Filter Topology Set KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux

/-- In the third range, `c₁ < -log r / log N ≤ c₂`. -/
theorem logdiv_third {N r c₁ c₂ : ℝ} (hN : 1 < N) (hr2 : N ^ (-c₂) ≤ r) (hr1 : r < N ^ (-c₁)) :
    c₁ < -Real.log r / Real.log N ∧ -Real.log r / Real.log N ≤ c₂ := by
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hN0 _).trans_le hr2
  have he := rpow_neg_logdiv hN hr0
  constructor
  · rw [← he] at hr1
    have := (Real.rpow_lt_rpow_left_iff hN).1 hr1
    linarith
  · rw [← he] at hr2
    have := (Real.rpow_le_rpow_left_iff hN).1 hr2
    linarith

/-- **G13-T, T1a.** The shift regime at `H = h = h₀ r^a`, `M = N^{-m₀}` in the third range. -/
theorem tasm_regime {d : ℕ} {s e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hrange : EqRange d s) (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ κS : ℝ, 0 < κS ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∀ h₀ : ℝ, 0 < h₀ → h₀ ≤ 1 → ∀ r₀ : ℝ, 0 < r₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℝ, (N : ℝ) ^ (-c₂) ≤ r → r < (N : ℝ) ^ (-c₁) →
      ∀ q m₀ : ℝ, IsParamsRow d xs c₀ c₁ (-Real.log r / Real.log N) q m₀ →
        ShiftRegime d e κS 1 r₀ δ (N : ℝ) (h₀ * r ^ a) ((N : ℝ) ^ (-m₀)) := by
  obtain ⟨-, -, -, -, -, -, hρ1, hρ2, ha0, -, -, -, -, κS, δ₁, mlo, g, hκS, hδ₁, hδ₁1, hmlo, hg, -, hthird⟩ :=
    row_facts hd35 hrange hx hrow
  refine ⟨κS, hκS, δ₁, hδ₁, hδ₁1, fun δ hδ0 hδ1 h₀ hh₀ hh₀1 r₀ hr₀ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((eventually_rpow_neg_le hg hh₀).and
    (eventually_rpow_neg_le hmlo hr₀)).and (eventually_ge_atTop 2))
  refine ⟨N₀, fun N hN r hr2 hr1 q m₀ hp => ?_⟩
  obtain ⟨⟨hgN, hmN⟩, hN2⟩ := hN₀ N hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN1' : (1 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have mono : ∀ x y : ℝ, x ≤ y → (N : ℝ) ^ x ≤ (N : ℝ) ^ y := fun x y hxy =>
    Real.rpow_le_rpow_of_exponent_le hN1 hxy
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hN0 _).trans_le hr2
  obtain ⟨hc1, -⟩ := logdiv_third hN1' hr2 hr1
  obtain ⟨hm_lo, hm1, hgm, hκa, hmain⟩ := hthird _ q m₀ hp hc1
  obtain ⟨i1, i2, i3, -⟩ := hmain δ hδ0 hδ1
  have hm0 : 0 < m₀ := lt_of_lt_of_le hmlo hm_lo
  -- `r^a ≤ N^{-a c₁}` and `N^{-a c₂} ≤ r^a`
  have hra_up : r ^ a ≤ (N : ℝ) ^ (-(a * c₁)) := by
    have := Real.rpow_le_rpow hr0.le hr1.le ha0.le
    rwa [← Real.rpow_mul hN0.le, show -c₁ * a = -(a * c₁) by ring] at this
  have hra_lo : (N : ℝ) ^ (-(a * c₂)) ≤ r ^ a := by
    have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hN0 _).le hr2 ha0.le
    rwa [← Real.rpow_mul hN0.le, show -c₂ * a = -(a * c₂) by ring] at this
  have hra0 : 0 < r ^ a := Real.rpow_pos_of_pos hr0 _
  set H : ℝ := h₀ * r ^ a with hH
  have hH0 : 0 < H := mul_pos hh₀ hra0
  have hHup : H ≤ (N : ℝ) ^ (-(a * c₁)) :=
    (mul_le_of_le_one_left hra0.le hh₀1).trans hra_up
  have hH1 : H ≤ 1 := hHup.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith))
  have hM0 : 0 < (N : ℝ) ^ (-m₀) := Real.rpow_pos_of_pos hN0 _
  refine ⟨hN2', hρ1, hρ2, hδ0, by linarith, mono _ _ (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `M ≤ H`
    calc (N : ℝ) ^ (-m₀) ≤ (N : ℝ) ^ (-g + -(a * c₂)) := mono _ _ (by linarith)
      _ = (N : ℝ) ^ (-g) * (N : ℝ) ^ (-(a * c₂)) := Real.rpow_add hN0 _ _
      _ ≤ h₀ * r ^ a := mul_le_mul hgN hra_lo (Real.rpow_nonneg hN0.le _) hh₀.le
  · exact hHup.trans (mono _ _ (by linarith))
  · exact (mono _ _ (by linarith)).trans hmN
  · -- `deltaL ≤ N^{-κS}`
    unfold deltaL
    calc (N : ℝ) ^ (-1 + δ) * H * ((N : ℝ) ^ (-m₀)) ^ (-alpha d e)
        ≤ (N : ℝ) ^ (-1 + δ) * (N : ℝ) ^ (-(a * c₁)) * ((N : ℝ) ^ (-m₀)) ^ (-alpha d e) := by
          gcongr
      _ = (N : ℝ) ^ (-1 + δ - a * c₁ + alpha d e * m₀) := by
          rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
          congr 1; ring
      _ ≤ (N : ℝ) ^ (-κS) := mono _ _ i1
  · -- `(N^{-1+δ} H)^{d-1} M^{ρ - α(d-1)} ≤ H`
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hHp : H ^ (d - 1) ≤ H := pow_le_of_le_one hH0.le hH1 (by omega)
    have hNp : ((N : ℝ) ^ (-1 + δ)) ^ (d - 1) * ((N : ℝ) ^ (-m₀)) ^ (rho d e - alpha d e * ((d : ℝ) - 1)) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, hd1]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith)
    calc ((N : ℝ) ^ (-1 + δ) * H) ^ (d - 1) * ((N : ℝ) ^ (-m₀)) ^ (rho d e - alpha d e * ((d : ℝ) - 1))
        = (((N : ℝ) ^ (-1 + δ)) ^ (d - 1) * ((N : ℝ) ^ (-m₀)) ^ (rho d e - alpha d e * ((d : ℝ) - 1))) *
            H ^ (d - 1) := by rw [mul_pow]; ring
      _ ≤ 1 * H := mul_le_mul hNp hHp (pow_nonneg hH0.le _) zero_le_one
      _ = H := one_mul H
  · -- `H² ≤ N^{-δ/3 - κS}`
    calc H ^ 2 ≤ ((N : ℝ) ^ (-(a * c₁))) ^ 2 := pow_le_pow_left₀ hH0.le hHup 2
      _ = (N : ℝ) ^ (-(a * c₁) * 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
      _ ≤ (N : ℝ) ^ (-(δ / 3) - κS) := mono _ _ (by linarith)

/-- The three terms of `Λ` (third range, `H = h`) squared. -/
theorem tasm_lam_sq {d : ℕ} (hd : 1 ≤ d) {N r h : ℝ} (hN : 0 < N) (hr : 0 < r) (hh : 0 < h) :
    (1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h)) ^ 2 = 1 / (N ^ 2 * r ^ (d - 1) * h) ∧
    (1 / Real.sqrt N) ^ 2 = 1 / N ∧ Real.sqrt (h * h / (N * r)) ^ 2 = h * h / (N * r) := by
  refine ⟨?_, ?_, Real.sq_sqrt (by positivity)⟩
  · have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
    have e1 : (r ^ (((d : ℝ) - 1) / 2)) ^ 2 = r ^ (d - 1) := by
      rw [← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le, ← Real.rpow_natCast r, hd1]
      congr 1; push_cast; ring
    rw [div_pow, one_pow, mul_pow, mul_pow, e1, Real.sq_sqrt hh.le]
  · rw [div_pow, one_pow, Real.sq_sqrt hN.le]

/-- **G13-T, T1b.** Absorption of the main terms and of the bad-event term of `E[T_ξ(Zdel)²]` into
`L² = (𝒜 (Λ + h² + b^{3/2}))²` (third range, `H = h`). The bad-event coefficient `Pol` is polynomial and `P(bad)` is
`O(N^{-(p + 2 c₂ ρ)})`; `L² ≥ 𝒜²/N = N r^{2ρ} ≥ N^{-2 c₂ ρ}`. -/
theorem tasm_absorb {d : ℕ} (hd : 1 ≤ d) {e N r h b c₂ C₁ C₂ CB Pol P Kp Cs p X : ℝ} (hN : 2 ≤ N)
    (hr0 : 0 < r) (hrl : N ^ (-c₂) ≤ r) (hh : 0 < h) (hb : 0 < b) (hρ : 0 ≤ rho d e)
    (hC₁ : 0 ≤ C₁) (hCB : 0 ≤ CB) (hKp : 0 ≤ Kp) (hP0 : 0 ≤ P) (hPol : Pol ≤ Kp * N ^ p)
    (hP : P ≤ Cs * N ^ (-(p + 2 * c₂ * rho d e)))
    (hX : X ≤ C₁ * Acal d e N r ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
      N ^ 4 * (C₂ * (N - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ))) ^ 2 +
      CB * Acal d e N r ^ 2 * (h * h / (N * r)) + Pol * P) :
    X ≤ (C₁ + CB + 4 * C₂ ^ 2 + Kp * Cs) *
      (Acal d e N r * ((1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
        Real.sqrt (h * h / (N * r))) + h ^ 2 + b ^ (3 / 2 : ℝ))) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  obtain ⟨ex, ey, ez⟩ := tasm_lam_sq hd hN0 hr0 hh
  set x := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) with hx
  set y := 1 / Real.sqrt N with hy
  set z := Real.sqrt (h * h / (N * r)) with hz
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  set w := h ^ 2 + b ^ (3 / 2 : ℝ) with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set A := Acal d e N r with hA
  have hrρ : 0 < r ^ rho d e := Real.rpow_pos_of_pos hr0 _
  have hA0 : 0 < A := mul_pos hN0 hrρ
  set L := A * ((x + y + z) + w) with hL
  -- main terms
  have kx : x ^ 2 + y ^ 2 ≤ (x + y + z + w) ^ 2 := by
    have h1 : x + y ≤ x + y + z + w := by linarith
    have h2 : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := by nlinarith [mul_nonneg hx0 hy0]
    exact h2.trans (pow_le_pow_left₀ (add_nonneg hx0 hy0) h1 2)
  have kz : z ^ 2 ≤ (x + y + z + w) ^ 2 := pow_le_pow_left₀ hz0 (by linarith) 2
  have hLsq : L ^ 2 = A ^ 2 * (x + y + z + w) ^ 2 := by rw [hL, mul_pow]
  have m1 : C₁ * A ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) ≤ C₁ * L ^ 2 := by
    rw [← ex, ← ey, hLsq, add_comm (y ^ 2), mul_assoc C₁]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left kx (sq_nonneg A)) hC₁
  have m3 : CB * A ^ 2 * (h * h / (N * r)) ≤ CB * L ^ 2 := by
    rw [← ez, hLsq, mul_assoc CB]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left kz (sq_nonneg A)) hCB
  have m2 : N ^ 4 * (C₂ * (N - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * w) ^ 2 ≤ 4 * C₂ ^ 2 * L ^ 2 := by
    have hN1' : 0 < N - 1 := by linarith
    have hinv : N * (N - 1)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hN1']; linarith
    have hinv0 : 0 ≤ N * (N - 1)⁻¹ := by positivity
    have hρd : r ^ ((d : ℝ) - alpha d e) = r ^ rho d e := rfl
    have e2 : N ^ 4 * (C₂ * (N - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * w) ^ 2 =
        C₂ ^ 2 * (N * (N - 1)⁻¹) ^ 2 * (A * w) ^ 2 := by
      rw [hρd, hA, Acal]; ring
    rw [e2]
    have hAw : (A * w) ^ 2 ≤ L ^ 2 := by
      rw [hL]
      exact pow_le_pow_left₀ (mul_nonneg hA0.le hw0)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hA0.le) 2
    have h4 : (N * (N - 1)⁻¹) ^ 2 ≤ 4 := (pow_le_pow_left₀ hinv0 hinv 2).trans_eq (by norm_num)
    calc C₂ ^ 2 * (N * (N - 1)⁻¹) ^ 2 * (A * w) ^ 2 ≤ C₂ ^ 2 * 4 * L ^ 2 := by
          gcongr
      _ = 4 * C₂ ^ 2 * L ^ 2 := by ring
  -- bad term
  have hL2 : N ^ (-(2 * c₂ * rho d e)) ≤ L ^ 2 := by
    have hy2 : A ^ 2 * y ^ 2 ≤ L ^ 2 := by
      rw [hL, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
      exact pow_le_pow_left₀ hy0 (by linarith) 2
    refine le_trans ?_ hy2
    rw [ey, hA, Acal, mul_pow]
    have hr2 : (N ^ (-c₂)) ^ (2 * rho d e) ≤ (r ^ rho d e) ^ 2 := by
      rw [← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0.le]
      have := Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hrl (by linarith : 0 ≤ 2 * rho d e)
      convert this using 2; push_cast; ring
    rw [← Real.rpow_mul hN0.le] at hr2
    calc N ^ (-(2 * c₂ * rho d e)) = N ^ (-c₂ * (2 * rho d e)) := by ring_nf
      _ ≤ (r ^ rho d e) ^ 2 := hr2
      _ ≤ N ^ 2 * (r ^ rho d e) ^ 2 * (1 / N) := by
          rw [show N ^ 2 * (r ^ rho d e) ^ 2 * (1 / N) = N * (r ^ rho d e) ^ 2 by field_simp]
          exact le_mul_of_one_le_left (sq_nonneg _) hN1
  have hbad : Pol * P ≤ Kp * Cs * L ^ 2 := by
    have hCs : 0 ≤ Cs := by
      by_contra hc
      have : Cs * N ^ (-(p + 2 * c₂ * rho d e)) < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hc) (Real.rpow_pos_of_pos hN0 _)
      linarith
    calc Pol * P ≤ (Kp * N ^ p) * (Cs * N ^ (-(p + 2 * c₂ * rho d e))) :=
          mul_le_mul hPol hP hP0 (by positivity)
      _ = Kp * Cs * N ^ (-(2 * c₂ * rho d e)) := by
          rw [show Kp * N ^ p * (Cs * N ^ (-(p + 2 * c₂ * rho d e))) =
            Kp * Cs * (N ^ p * N ^ (-(p + 2 * c₂ * rho d e))) by ring, ← Real.rpow_add hN0]
          congr 2; ring
      _ ≤ Kp * Cs * L ^ 2 := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hKp hCs)
  calc X ≤ _ := hX
    _ ≤ C₁ * L ^ 2 + 4 * C₂ ^ 2 * L ^ 2 + CB * L ^ 2 + Kp * Cs * L ^ 2 := by
        gcongr
    _ = _ := by ring

/-- **G13-T, T1c.** eq:Tbound in the third range: `𝒜 (Λ + h² + b^{3/2}) ≤ N^{-γ}` with `γ > 0` fixed by the row,
uniformly in `0 < κ ≤ x_*`; `N₀` depends on `h₀` only. -/
theorem tasm_rate {d : ℕ} (hd35 : 3 ≤ d ∧ d ≤ 5) {e₂ xs ε e a c₀ c₁ c₂ : ℝ}
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ xStar e → ∀ h₀ : ℝ, 0 < h₀ → h₀ ≤ 1 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℝ, (N : ℝ) ^ (-c₂) ≤ r → r < (N : ℝ) ^ (-c₁) →
      ∀ q m₀ : ℝ, IsParamsRow d xs c₀ c₁ (-Real.log r / Real.log N) q m₀ →
        Acal d e N r * ((1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt (h₀ * r ^ a)) + 1 / Real.sqrt N +
          Real.sqrt (h₀ * r ^ a * (h₀ * r ^ a) / (N * r))) + (h₀ * r ^ a) ^ 2 + bb d e κ N r ^ (3 / 2 : ℝ)) ≤
          (N : ℝ) ^ (-γ) := by
  obtain ⟨γ, hγ, hfine⟩ := fine_table d hd35 hrow
  refine ⟨γ / 2, by linarith, fun κ hκ hκx h₀ hh₀ hh₀1 => ?_⟩
  have hK : 0 < (6 * h₀ ^ (-(1 / 2 : ℝ)))⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((eventually_rpow_neg_le (by linarith : 0 < γ / 2) hK).and
    (eventually_ge_atTop 2))
  refine ⟨N₀, fun N hN r hr2 hr1 q m₀ hp => ?_⟩
  obtain ⟨hNγ, hN2⟩ := hN₀ N hN
  have hN1' : (1 : ℝ) < N := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
                                linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hN0 _).trans_le hr2
  obtain ⟨hc1, hc2⟩ := logdiv_third hN1' hr2 hr1
  have key := fine_bound_le d e a κ (-Real.log r / Real.log N) h₀ γ N hN1' hh₀ hh₀1
    (hfine κ hκ hκx _ q m₀ hp hc1 hc2)
  simp only [rpow_neg_logdiv hN1' hr0] at key
  refine key.trans ?_
  have hc : 6 * h₀ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(γ / 2)) ≤ 1 := by
    have h6 : 0 < 6 * h₀ ^ (-(1 / 2 : ℝ)) := by positivity
    calc 6 * h₀ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(γ / 2)) ≤ 6 * h₀ ^ (-(1 / 2 : ℝ)) * (6 * h₀ ^ (-(1 / 2 : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left hNγ h6.le
      _ = 1 := mul_inv_cancel₀ h6.ne'
  calc 6 * h₀ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-γ)
      = (6 * h₀ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(γ / 2))) * (N : ℝ) ^ (-(γ / 2)) := by
        rw [mul_assoc (6 * h₀ ^ (-(1 / 2 : ℝ))), ← Real.rpow_add hN0]; ring_nf
    _ ≤ 1 * (N : ℝ) ^ (-(γ / 2)) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hN0.le _)
    _ = (N : ℝ) ^ (-(γ / 2)) := one_mul _

end KineticRiesz.Impl.LaneC.PropGradientAux
