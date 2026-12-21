module

public import KineticRiesz.Impl.LaneD.PairParams
public import KineticRiesz.Frozen.Shared.EqRange

/-!
# lem:pair: the exponent facts used along eq:table (all dimensions)

`d = 2` from lane D's `pair_params_d2` (app:A#pair-params); `d ≥ 3` by direct arithmetic on the rows.
-/

set_option autoImplicit false

public section

open Set

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams

variable {d : ℕ}

theorem table_facts (hd : 2 ≤ d) {s : ℝ} (hrange : EqRange d s) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
      s ≤ alpha d e - 1 ∧ 0 < a ∧ a < 1 ∧ 0 < c₀ ∧ c₀ ≤ c₁ ∧
      (d = 2 → 0.46 * (alpha 2 e + 1) - 2 * a < 1 / c₀ ∧
        0 < a - 0.46 * alpha 2 e + alpha 2 e - 1) ∧
      ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁, 0 ≤ alpha d e - 1 + κ ∧ c₁ * (alpha d e - 1 + κ) ≤ 1 := by
  obtain ⟨θD, hθD, hD⟩ := pair_params_d2
  refine ⟨min θD (1 / 10), lt_min hθD (by norm_num), fun e₂ xs h2 h5 => ?_⟩
  have hθle : min θD (1 / 10) ≤ θD := min_le_left _ _
  have hθle' : min θD (1 / 10) ≤ 1 / 10 := min_le_right _ _
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨hse, he1, he2⟩ := h2 rfl
    obtain ⟨ε₁, hε₁, hε⟩ := hD e₂ (by linarith) he2
    refine ⟨ε₁, hε₁, fun ε hε' e a c₀ c₁ c₂ hrow => ?_⟩
    obtain ⟨⟨ha0, ha1, hc0, hX7, hX8, -, -, -, -⟩, κ₁, hκ₁, hκ⟩ := hε ε hε' xs e a c₀ c₁ c₂ hrow
    rcases hrow with ⟨-, rfl, -, -, rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨?_, ha0, ha1, hc0, le_rfl, fun _ => ⟨hX7, hX8⟩, κ₁, hκ₁, fun κ hκ' => ?_⟩
      · simp only [alpha]; push_cast; linarith
      · exact ⟨(hκ κ hκ').1, (hκ κ hκ').2.le⟩
    all_goals omega
  by_cases hd6 : 6 ≤ d
  · obtain ⟨hxs0, hxs1, hsx⟩ := h5 (by omega)
    set ρ : ℝ := rho d (1 / 2 - xs) with hρ
    have hd6r : (6 : ℝ) ≤ d := by exact_mod_cast hd6
    have hρv : ρ = (d : ℝ) / 2 - 1 / 2 + xs := by simp only [hρ, rho, alpha]; ring
    have hρpos : 0 < ρ := by rw [hρv]; linarith
    refine ⟨xs / ρ ^ 2, by positivity, fun ε hε e a c₀ c₁ c₂ hrow => ?_⟩
    rcases hrow with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, he, ha, hc0e, hc1e, -⟩
    · omega
    · omega
    · omega
    · omega
    rw [he, ha, hc1e, hc0e]
    have hαv : alpha d (1 / 2 - xs) = (d : ℝ) / 2 + 1 / 2 - xs := by simp only [alpha]; ring
    have hc0 : 0 < 1 / rho d (1 / 2 - xs) + ε := by rw [← hρ]; have := hε.1; positivity
    refine ⟨by rw [hαv]; linarith, hxs0, by linarith, hc0, le_rfl, fun h => by omega,
      xs / 2, by positivity, fun κ hκ => ⟨by rw [hαv]; linarith [hκ.1], ?_⟩⟩
    rw [hαv, ← hρ]
    have hA : (d : ℝ) / 2 + 1 / 2 - xs - 1 + κ = ρ - 2 * xs + κ := by rw [hρv]; ring
    rw [hA]
    have hAp : 0 < ρ - 2 * xs + κ := by rw [hρv]; linarith [hκ.1]
    have hAle : ρ - 2 * xs + κ ≤ ρ := by linarith [hκ.2]
    have hερ : ε * ρ ^ 2 < xs := by
      have := hε.2; rwa [lt_div_iff₀ (by positivity)] at this
    rw [add_mul, div_mul_eq_mul_div, one_mul, ← sub_nonneg]
    have key : (ρ - 2 * xs + κ) / ρ = 1 - (2 * xs - κ) / ρ := by field_simp; ring
    rw [key]
    have h1 : ε * (ρ - 2 * xs + κ) ≤ ε * ρ := mul_le_mul_of_nonneg_left hAle hε.1.le
    have h2 : ε * ρ ≤ xs / ρ := by rw [le_div_iff₀ hρpos]; nlinarith
    have h3 : (3 / 2 * xs) / ρ ≤ (2 * xs - κ) / ρ := by
      apply div_le_div_of_nonneg_right _ hρpos.le; linarith [hκ.2]
    have h4 : xs / ρ ≤ (3 / 2 * xs) / ρ := by
      apply div_le_div_of_nonneg_right _ hρpos.le; linarith
    linarith
  · refine ⟨1, one_pos, fun ε hε e a c₀ c₁ c₂ hrow => ?_⟩
    rcases hrow with ⟨h, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, -⟩ |
      ⟨hd5, he, ha, hc0e, hc1e, -⟩ | ⟨h, -⟩
    · omega
    · have hs : s ≤ 0.902 := by
        rcases hrange with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · norm_num at h
        · exact h
        · norm_num at h
        · norm_num at h
      refine ⟨by simp only [alpha]; norm_num at hs ⊢; linarith, by norm_num, by norm_num, by norm_num,
        by norm_num, fun h => by norm_num at h, 1 / 2, by norm_num, fun κ hκ => ?_⟩
      simp only [alpha]; norm_num
      constructor <;> nlinarith [hκ.1, hκ.2]
    · have hs : s ≤ 1.455 := by
        rcases hrange with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · norm_num at h
        · norm_num at h
        · exact h
        · norm_num at h
      refine ⟨by simp only [alpha]; norm_num at hs ⊢; linarith, by norm_num, by norm_num, by norm_num,
        by norm_num, fun h => by norm_num at h, 1 / 4, by norm_num, fun κ hκ => ?_⟩
      simp only [alpha]; norm_num
      constructor <;> nlinarith [hκ.1, hκ.2]
    · subst hd5
      rw [he, ha, hc0e, hc1e]
      obtain ⟨hxs0, hxs1, hsx⟩ := h5 le_rfl
      refine ⟨by simp only [alpha]; push_cast at hsx ⊢; linarith, hxs0, by linarith, by norm_num,
        by norm_num, fun h => by norm_num at h, xs, hxs0, fun κ hκ => ?_⟩
      simp only [alpha]; push_cast
      constructor <;> nlinarith [hκ.1, hκ.2]
    · omega

end KineticRiesz.Impl.LaneC.LemPairAux
