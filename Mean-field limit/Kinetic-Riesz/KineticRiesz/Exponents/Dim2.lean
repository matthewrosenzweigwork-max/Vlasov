module

public import KineticRiesz.Exponents.Defs

/-!
# d = 2 (l.1196-1198, 8459-8490)

Witnesses e₀ = 3/10, ε₀ = min(1/1000, P/100), γ = min(1/1000, P/10), P = e²-10e+3.
CHECKED-HELPER candidate; not an anchor.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Exponents

theorem d2_ub (e u : ℝ) (he : 3/10 < e) (he1 : e < 0.3096) (hu : u * (1 - e) = 1) :
    1.42 ≤ u ∧ u ≤ 1.45 := by
  constructor <;> nlinarith

theorem d2_wb (e w : ℝ) (he : 3/10 < e) (he1 : e < 0.3096) (hw : w * (3/2 + 4 * e) = 1) :
    0.365 ≤ w ∧ w ≤ 0.3705 := by
  constructor <;> nlinarith

theorem d2_B1 (e ε c z w : ℝ) (he : 3/10 < e) (he1 : e < 0.3096) (hε : 0 < ε) (hε1 : ε < 1/1000)
    (hc0 : 0 ≤ c) (hw : w * (3/2 + 4 * e) = 1)
    (hz1 : z ≤ (1 + 2 * e) * c) (hz2 : z ≤ 2 / 3 * (1 - e * c)) :
    -1/2 + z - (1/2 - e + (1 - 2 * e - ε) / 2) * c ≤ -1/1000 := by
  obtain ⟨hw1, hw2⟩ := d2_wb e w he he1 hw
  rcases le_total c w with hcw | hcw
  · have := mul_le_mul_of_nonneg_left hcw (show 0 ≤ 4 * e + ε / 2 by linarith)
    nlinarith
  · have := mul_le_mul_of_nonneg_left hcw (show 0 ≤ 1 - 4 * e / 3 - ε / 2 by linarith)
    nlinarith

theorem d2_B2 (e ε c z w : ℝ) (he : 3/10 < e) (he1 : e < 0.3096) (hε : 0 < ε) (hε1 : ε < 1/1000)
    (hc0 : 0 ≤ c) (hw : w * (3/2 + 4 * e) = 1)
    (hz1 : z ≤ (1 + 2 * e) * c) (hz2 : z ≤ 2 / 3 * (1 - e * c)) :
    3 * ((1 + e) / 2) - 2 + ((1 + e) / 2 - 1 - (1 - 2 * e - ε) * ((1 + e) / 2)) * c
      + (2 - 5 * ((1 + e) / 2) / 2) * z ≤ -1/1000 := by
  obtain ⟨hw1, hw2⟩ := d2_wb e w he he1 hw
  have hk : 0 ≤ 2 - 5 * ((1 + e) / 2) / 2 := by linarith
  have hmk : ((1 + e) / 2 - 1 - (1 - 2 * e - ε) * ((1 + e) / 2))
      + (2 - 5 * ((1 + e) / 2) / 2) * (1 + 2 * e) ≤ 0 := by nlinarith
  rcases le_total c w with hcw | hcw
  · have e1 := mul_le_mul_of_nonneg_left hz1 hk
    have e2 := mul_nonpos_of_nonpos_of_nonneg hmk hc0
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left hz2 hk
    have hC : ((1 + e) / 2 - 1 - (1 - 2 * e - ε) * ((1 + e) / 2))
        - 2 / 3 * (2 - 5 * ((1 + e) / 2) / 2) * e ≤ 0 := by nlinarith
    have e2 := mul_le_mul_of_nonpos_left hcw hC
    have e3 := mul_nonpos_of_nonpos_of_nonneg hmk (by linarith : (0:ℝ) ≤ w)
    have e4 : 2 / 3 * (1 - e * w) = (1 + 2 * e) * w := by linear_combination (-2/3) * hw
    nlinarith

theorem d2_base (e ε c u : ℝ) (he : 3/10 < e) (he1 : e < 0.3096) (hP : 0 < e ^ 2 - 10 * e + 3)
    (hε : 0 < ε) (hε1 : ε < 1/1000) (hεP : ε < (e ^ 2 - 10 * e + 3) / 100)
    (hu : u * (1 - e) = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ u + ε) :
    3 * ((1 + e) / 2) - 2 + c * ((1 + e) / 2 - (1 + (1 + e) / 2) * (1 - 2 * e - ε))
      ≤ -min (1/1000) ((e ^ 2 - 10 * e + 3) / 10) := by
  obtain ⟨hu1, hu2⟩ := d2_ub e u he he1 hu
  have hm1 := min_le_left (1/1000 : ℝ) ((e ^ 2 - 10 * e + 3) / 10)
  have hm2 := min_le_right (1/1000 : ℝ) ((e ^ 2 - 10 * e + 3) / 10)
  set K := (1 + e) / 2 - (1 + (1 + e) / 2) * (1 - 2 * e - ε) with hK
  rcases le_total K 0 with hK0 | hK0
  · have := mul_nonpos_of_nonneg_of_nonpos hc0 hK0
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_right hc1 hK0
    have hid : 3 * ((1 + e) / 2) - 2 + u * (e ^ 2 + 3 * e - 1)
        = -(u * (e ^ 2 - 10 * e + 3)) / 2 := by linear_combination (-(3 * e - 1) / 2) * hu
    have hKe : K = e ^ 2 + 3 * e - 1 + ε * (3 + e) / 2 := by rw [hK]; ring
    have e2 : u * (e ^ 2 - 10 * e + 3) ≥ 1.42 * (e ^ 2 - 10 * e + 3) :=
      mul_le_mul_of_nonneg_right hu1 hP.le
    have e3 : u * ε ≤ 1.45 * ε := mul_le_mul_of_nonneg_right hu2 hε.le
    have f2 : (u + ε) * K = u * (e ^ 2 + 3 * e - 1) + u * ε * (3 + e) / 2 + ε * K := by rw [hKe]; ring
    have f5 : u * ε * (3 + e) / 2 ≤ 2.4 * ε := by
      have := mul_le_mul_of_nonneg_right e3 (show (0:ℝ) ≤ 3 + e by linarith)
      nlinarith
    have hK3 : K ≤ 0.03 := by rw [hKe]; nlinarith
    have f6 : ε * K ≤ ε * 0.03 := mul_le_mul_of_nonneg_left hK3 hε.le
    linarith

theorem d2_inv (e ε u : ℝ) (he : 3/10 < e) (he1 : e < 0.3096) (hε : 0 < ε)
    (hu : u * (1 - e) = 1) : (1 - e) - ε ≤ 1 / (u + ε) := by
  obtain ⟨hu1, hu2⟩ := d2_ub e u he he1 hu
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem d2_T5 (e ε c z w u : ℝ) (he : 3/10 < e) (he1 : e < 0.3096) (hε : 0 < ε) (hε1 : ε < 1/1000)
    (hc0 : 0 ≤ c) (hc1 : c ≤ u + ε) (hu : u * (1 - e) = 1) (hw : w * (3/2 + 4 * e) = 1)
    (hz1 : z ≤ (1 + 2 * e) * c) (hz2 : z ≤ 2 / 3 * (1 - e * c)) :
    -1 / 2 + (0.46 * (1 + e) - (1 - e) - (1 - 2 * e - ε)) * c
      + max ((1 - (1 - 2 * e - ε)) * c) z ≤ -1/1000 := by
  obtain ⟨hu1, hu2⟩ := d2_ub e u he he1 hu
  obtain ⟨hw1, hw2⟩ := d2_wb e w he he1 hw
  have hA : (1 - (1 - 2 * e - ε)) * c ≤ -1/1000 + 1/2 - (0.46 * (1 + e) - (1 - e) - (1 - 2 * e - ε)) * c := by
    have := mul_le_mul_of_nonneg_left hc1 (show (0:ℝ) ≤ 5.46 * e - 1.54 + 2 * ε by linarith)
    nlinarith
  have hB : z ≤ -1/1000 + 1/2 - (0.46 * (1 + e) - (1 - e) - (1 - 2 * e - ε)) * c := by
    rcases le_total c w with hcw | hcw
    · have := mul_le_mul_of_nonneg_left hcw (show (0:ℝ) ≤ 5.46 * e - 0.54 + ε by linarith)
      nlinarith
    · have := mul_le_mul_of_nonneg_left hcw (show (0:ℝ) ≤ 1.54 - 3.46 * e - ε + 2 * e / 3 by linarith)
      nlinarith
  have := max_le hA hB
  linarith

theorem d2_exponents : ∃ e₀ < 5 - Real.sqrt 22, ∀ e : ℝ, e₀ < e → e < 5 - Real.sqrt 22 →
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 2 * xStar e - ε ∧ 2 * xStar e - ε < 2 * xStar e ∧
        0 < rho 2 e - 1 + 2 * (2 * xStar e - ε) ∧
        1 < (1 / rho 2 e + ε) * rho 2 e ∧ (1 / rho 2 e + ε) * (alpha 2 e - 1) < 1) ∧
      ∃ γ > 0, ∀ c ∈ Set.Icc (0 : ℝ) (1 / rho 2 e + ε),
        (∀ i, bPowers 2 e (2 * xStar e - ε) c i ≤ -γ) ∧
        basePower 2 e (2 * xStar e - ε) c ≤ -γ ∧
        (∀ i, twoBodyPowersD2 e (2 * xStar e - ε) (1 / rho 2 e + ε) c i ≤ -γ) := by
  have hs1 : Real.sqrt 22 < 4.6905 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2 : (4.6904:ℝ) < Real.sqrt 22 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨3/10, by linarith, fun e he he1 => ?_⟩
  have he2 : e < 0.3096 := by linarith
  have hP : 0 < e ^ 2 - 10 * e + 3 := by
    have h5 : Real.sqrt 22 < 5 - e := by linarith
    rw [Real.sqrt_lt' (by linarith)] at h5
    nlinarith
  refine ⟨min (1/1000) ((e ^ 2 - 10 * e + 3) / 100), lt_min (by norm_num) (by positivity),
    fun ε hε hε0 => ?_⟩
  have hε1 : ε < 1/1000 := lt_of_lt_of_le hε0 (min_le_left _ _)
  have hεP : ε < (e ^ 2 - 10 * e + 3) / 100 := lt_of_lt_of_le hε0 (min_le_right _ _)
  have hxs : xStar e = 1/2 - e := rfl
  have hα : alpha 2 e = 1 + e := by rw [alpha]; push_cast; ring
  have hρ : rho 2 e = 1 - e := by rw [rho, alpha]; push_cast; ring
  have hθ : theta 2 e = (1 + e) / 2 := by rw [theta, alpha]; push_cast; ring
  have hβ : beta e = 1 + 2 * e := rfl
  have hu : 1 / (1 - e) * (1 - e) = 1 := one_div_mul_cancel (by linarith)
  obtain ⟨hu1, hu2⟩ := d2_ub e _ (by linarith) he2 hu
  rw [hρ, hα, hxs]
  refine ⟨⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith⟩,
    min (1/1000) ((e ^ 2 - 10 * e + 3) / 10), lt_min (by norm_num) (by positivity), ?_⟩
  rintro c ⟨hc0, hc1⟩
  rw [show (2:ℝ) * (1/2 - e) - ε = 1 - 2 * e - ε by ring]
  have hm1 := min_le_left (1/1000 : ℝ) ((e ^ 2 - 10 * e + 3) / 10)
  have hw : 1 / (3/2 + 4 * e) * (3/2 + 4 * e) = 1 := one_div_mul_cancel (by linarith)
  have hz1 : zExp 2 e c ≤ beta e * c := min_le_left _ _
  have hz2 : zExp 2 e c ≤ 2 / 3 * (1 - (alpha 2 e - 1) * c) := min_le_right _ _
  rw [hβ] at hz1
  rw [hα, show 1 + e - 1 = e by ring] at hz2
  have he3 : (3:ℝ)/10 < e := he
  have b1 := d2_B1 e ε c _ _ he3 he2 hε hε1 hc0 hw hz1 hz2
  have b2 := d2_B2 e ε c _ _ he3 he2 hε hε1 hc0 hw hz1 hz2
  have b0 := d2_base e ε c _ he3 he2 hP hε hε1 hεP hu hc0 hc1
  have t5 := d2_T5 e ε c _ _ _ he3 he2 hε hε1 hc0 hc1 hu hw hz1 hz2
  have hinv := d2_inv e ε _ he3 he2 hε hu
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i
    · simp only [bPowers, hxs, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; linarith
    · simp [bPowers, hθ]; linarith
  · simp only [basePower, show ¬ ((2:ℕ) = 3) by norm_num, ↓reduceIte, hθ, hxs]
    linarith
  · fin_cases i <;> simp [twoBodyPowersD2, hα, hρ] <;> norm_num at hinv t5 ⊢ <;> linarith

end KineticRiesz.Exponents
