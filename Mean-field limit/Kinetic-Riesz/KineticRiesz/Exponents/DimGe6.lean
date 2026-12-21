module

public import KineticRiesz.Exponents.Defs

/-!
# d ≥ 6 (l.1193, 8492-8503)

Witnesses x₀ = 1/1000, ε₀ = min(1/240, x/ρ²), γ = 1/120. CHECKED-HELPER candidate; not an anchor.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Exponents

theorem dge6_rows (D x ε R u : ℝ) (hD : 6 ≤ D) (hx : 0 < x) (hx0 : x < 1/1000)
    (hR : R = D/2 - 1/2 + x) (hu : u * R = 1) (hε : 0 < ε) (hεR : ε * R ^ 2 < x) :
    1 < (u + ε) * R ∧ (u + ε) * (R - 2 * x) < 1 := by
  have hRpos : 0 < R := by rw [hR]; linarith
  have hupos : 0 < u := by nlinarith
  have h1 : ε * R < x * u := by
    have := mul_lt_mul_of_pos_right hεR hupos
    nlinarith
  constructor <;> nlinarith

theorem dge6_z (x R c z w : ℝ) (hx : 0 < x) (hx0 : x < 1/1000) (hR : 5/2 ≤ R) (hc0 : 0 ≤ c)
    (hw : w * (R + 3 - 5 * x) = 1) (hwpos : 0 < w)
    (hz1 : z ≤ (2 - 2 * x) * c) (hz2 : z ≤ 2 / 3 * (1 - (R - 2 * x) * c)) :
    z ≤ (2 - 2 * x) * w := by
  rcases le_total c w with hcw | hcw
  · nlinarith
  · have : (R - 2 * x) * w ≤ (R - 2 * x) * c := mul_le_mul_of_nonneg_left hcw (by linarith)
    nlinarith

theorem dge6_B2 (x R c z w t : ℝ) (hx : 0 < x) (hx0 : x < 1/1000) (hR : 5/2 ≤ R) (hc0 : 0 ≤ c)
    (hw : w * (R + 3 - 5 * x) = 1) (hwpos : 0 < w) (ht1 : 1/2 ≤ t) (ht2 : t ≤ 7/12)
    (hz1 : z ≤ (2 - 2 * x) * c) (hz2 : z ≤ 2 / 3 * (1 - (R - 2 * x) * c)) :
    3 * t - 2 + (t - 1 - x * t) * c + (2 - 5 * t / 2) * z ≤ -1/120 := by
  have hk : 0 ≤ 2 - 5 * t / 2 := by linarith
  have hwle : w ≤ 1 / 5 := by nlinarith
  have hC1 : 0 ≤ 3 - 4 * t - x * (4 - 4 * t) := by nlinarith
  have hC1' : 3 - 4 * t - x * (4 - 4 * t) ≤ 1 := by nlinarith
  rcases le_total c w with hcw | hcw
  · have e1 := mul_le_mul_of_nonneg_left hz1 hk
    have e2 := mul_le_mul_of_nonneg_left hcw hC1
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left hz2 hk
    have hC2 : (t - 1 - x * t) - 2 / 3 * (2 - 5 * t / 2) * (R - 2 * x) ≤ 0 := by nlinarith
    have e2 := mul_le_mul_of_nonpos_left hcw hC2
    have e3 : 2 / 3 * (1 - (R - 2 * x) * w) = (2 - 2 * x) * w := by linear_combination (-2/3) * hw
    have e4 := mul_le_mul_of_nonneg_left hcw hC1
    nlinarith

theorem dge6_base (D x ε t u R c : ℝ) (hD : 6 ≤ D) (hx : 0 < x) (hx0 : x < 1/1000)
    (hR : R = D/2 - 1/2 + x) (hu : u * R = 1) (ht : t * D = D/2 + 1/2 - x)
    (hε : 0 < ε) (hε1 : ε < 1/240) (hc0 : 0 ≤ c) (hc1 : c ≤ u + ε) :
    3 * t - 2 + c * (t - (1 + t) * x) ≤ -1/120 := by
  have hRpos : 0 < R := by rw [hR]; linarith
  have hupos : 0 < u := by nlinarith
  have ht1 : 1/2 ≤ t := by nlinarith
  have ht2 : t ≤ 7/12 := by nlinarith
  have hK : 0 ≤ t - (1 + t) * x := by nlinarith
  have hK1 : t - (1 + t) * x ≤ t := by nlinarith
  have e1 := mul_le_mul_of_nonneg_right hc1 hK
  -- key: 3t - 2 + t u ≤ -1/60
  have key : 3 * t - 2 + t * u ≤ -1/60 := by
    have hDR : 0 < D * R := by positivity
    have : (3 * t - 2 + t * u) * (D * R) ≤ -1/60 * (D * R) := by
      have q : (3 * t - 2 + t * u) * (D * R) = 3 * R * (t * D) - 2 * D * R + (t * D) * (u * R) := by ring
      rw [q, ht, hu, hR]; nlinarith
    exact le_of_mul_le_mul_right (by linarith) hDR
  have e2 := mul_le_mul_of_nonneg_left hK1 hupos.le
  nlinarith

theorem dge6_exponents (d : ℕ) (hd : 6 ≤ d) : ∃ x₀ > 0, ∀ x : ℝ, 0 < x → x < x₀ →
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < x ∧ x < 2 * xStar (1 / 2 - x) ∧ 0 < rho d (1 / 2 - x) - 1 + 2 * x ∧
        1 < (1 / rho d (1 / 2 - x) + ε) * rho d (1 / 2 - x) ∧
        (1 / rho d (1 / 2 - x) + ε) * (alpha d (1 / 2 - x) - 1) < 1) ∧
      ∃ γ > 0, ∀ c ∈ Set.Icc (0 : ℝ) (1 / rho d (1 / 2 - x) + ε),
        (∀ i, bPowers d (1 / 2 - x) x c i ≤ -γ) ∧ basePower d (1 / 2 - x) x c ≤ -γ := by
  have hD : (6:ℝ) ≤ d := by exact_mod_cast hd
  have hd3 : d ≠ 3 := by omega
  refine ⟨1/1000, by norm_num, fun x hx hx0 => ?_⟩
  have hR : rho d (1/2 - x) = (d:ℝ)/2 - 1/2 + x := by rw [rho, alpha]; ring
  have hRpos : 0 < rho d (1/2 - x) := by rw [hR]; linarith
  refine ⟨min (1/240) (x / rho d (1/2 - x) ^ 2), lt_min (by norm_num) (by positivity),
    fun ε hε hε0 => ?_⟩
  have hε1 : ε < 1/240 := lt_of_lt_of_le hε0 (min_le_left _ _)
  have hε2 : ε < x / rho d (1/2 - x) ^ 2 := lt_of_lt_of_le hε0 (min_le_right _ _)
  have hεR : ε * rho d (1/2 - x) ^ 2 < x := by rwa [lt_div_iff₀ (by positivity)] at hε2
  have hxs : xStar (1/2 - x) = x := by rw [xStar]; ring
  have hα : alpha d (1/2 - x) - 1 = rho d (1/2 - x) - 2 * x := by rw [hR, alpha]; ring
  have hβ : beta (1/2 - x) = 2 - 2 * x := by rw [beta]; ring
  have hu : (1 / rho d (1/2 - x)) * rho d (1/2 - x) = 1 := one_div_mul_cancel hRpos.ne'
  have hDpos : (0:ℝ) < d := by linarith
  have ht : theta d (1/2 - x) * d = d/2 + 1/2 - x := by rw [theta, alpha]; field_simp; ring
  obtain ⟨hr1, hr2⟩ := dge6_rows d x ε (rho d (1/2 - x)) (1 / rho d (1/2 - x)) hD hx hx0 hR hu hε hεR
  refine ⟨⟨hx, by rw [hxs]; linarith, by rw [hR]; linarith, hr1, by rw [hα]; exact hr2⟩,
    1/120, by norm_num, ?_⟩
  rintro c ⟨hc0, hc1⟩
  have hw : (1 / (rho d (1/2 - x) + 3 - 5 * x)) * (rho d (1/2 - x) + 3 - 5 * x) = 1 :=
    one_div_mul_cancel (by rw [hR]; linarith)
  have hwpos : 0 < 1 / (rho d (1/2 - x) + 3 - 5 * x) := by rw [hR]; apply div_pos one_pos; linarith
  have hz1 : zExp d (1/2 - x) c ≤ beta (1/2 - x) * c := min_le_left _ _
  have hz2 : zExp d (1/2 - x) c ≤ 2 / 3 * (1 - (alpha d (1/2 - x) - 1) * c) := min_le_right _ _
  rw [hβ] at hz1; rw [hα] at hz2
  have hR52 : 5/2 ≤ rho d (1/2 - x) := by rw [hR]; linarith
  have ht1 : 1/2 ≤ theta d (1/2 - x) := by nlinarith
  have ht2 : theta d (1/2 - x) ≤ 7/12 := by nlinarith
  have hzw := dge6_z x _ c _ _ hx hx0 hR52 hc0 hw hwpos hz1 hz2
  have hwle : 1 / (rho d (1/2 - x) + 3 - 5 * x) ≤ 1/5 := by nlinarith
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · simp only [bPowers, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hxs]
      nlinarith [mul_nonneg hx.le hc0]
    · have := dge6_B2 x _ c _ _ _ hx hx0 hR52 hc0 hw hwpos ht1 ht2 hz1 hz2
      simp [bPowers]; linarith
  · simp only [basePower, hd3, ↓reduceIte, hxs]
    have := dge6_base d x ε _ _ _ c hD hx hx0 hR hu ht hε hε1 hc0 hc1
    linarith

end KineticRiesz.Exponents
