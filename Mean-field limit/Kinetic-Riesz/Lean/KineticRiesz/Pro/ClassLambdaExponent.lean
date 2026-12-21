module

public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.LaneF.PowersCond
public import Mathlib.Tactic

/-! TC-16. A power-loss estimate in dimension two of the quotient replaces the
logarithm by an arbitrarily small positive power. The strict gap in PowersCond
pays for this change. -/
set_option autoImplicit false
@[expose] public section
open KineticRiesz.LaneF
namespace KineticRiesz.Pro.Class

theorem lambda_exponents {p q : ℕ} {s e β η lam A A' A'' R θ : ℝ}
    (hp : 2 ≤ p) (he0 : 0 ≤ e) (he : e < 1 / 4)
    (hP : PowersCond p q s e β η lam A A' A'' R θ) :
    let a := (p : ℝ) / 2 + e
    ∃ b r : ℝ, 0 ≤ b ∧ b ≤ a + 1 ∧ 1 ≤ r ∧ r ≤ 2 ∧ b * r < p ∧
      A * (a + 1 - b) + (2 / r - 1) < 2 * R := by
  intro a
  obtain ⟨_, _, _, _, _, hAA, hAA', hA', hR, _, _, _, _, _, _, _, _, _, _, h2, h3⟩ := hP
  have hA : 0 < A := by linarith
  rcases hp.eq_or_lt with hp | hp
  · subst p
    have haa : a = 1 + e := by unfold a; norm_num
    have hgap := h2 rfl
    let ζ := min 1 ((2 * R - 1 - A * e) / (2 * A))
    have hζ : 0 < ζ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have hζ1 : ζ ≤ 1 := min_le_left _ _
    have hζ2 : ζ * (2 * A) ≤ 2 * R - 1 - A * e :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    refine ⟨2 - ζ, 1, by linarith, by linarith, le_rfl, by norm_num, ?_, ?_⟩
    · norm_num; linarith
    · rw [haa]; nlinarith
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hpa : a + 1 < p := by unfold a; linarith
    have ha : 0 < a + 1 := by unfold a; linarith
    have hr : 1 < (p : ℝ) / (a + 1) := (lt_div_iff₀ ha).mpr (by linarith)
    have hr2 : (p : ℝ) / (a + 1) ≤ 2 := (div_le_iff₀ ha).mpr (by unfold a; linarith)
    have hgap := (div_lt_iff₀ (by linarith : (0 : ℝ) < p)).mp (h3 (by omega))
    have hR' : 0 < 2 * R + 1 := by positivity
    have hx : 2 / (2 * R + 1) < (p : ℝ) / (a + 1) := by
      rw [div_lt_div_iff₀ hR' ha]; unfold a; linarith
    obtain ⟨r, hr0, hr1⟩ := exists_between (max_lt hr hx)
    obtain ⟨hr', hr''⟩ := max_lt_iff.mp hr0
    have hrp : 0 < r := by linarith
    have h1 := (div_lt_iff₀ hR').mp hr''
    have h2' : 2 / r < 2 * R + 1 := (div_lt_iff₀ hrp).mpr (by linarith)
    refine ⟨a + 1, r, ha.le, le_rfl, hr'.le, hr1.le.trans hr2, ?_, ?_⟩
    · rw [mul_comm]; exact (lt_div_iff₀ ha).mp hr1
    · rw [sub_self, mul_zero, zero_add]; linarith

end KineticRiesz.Pro.Class
