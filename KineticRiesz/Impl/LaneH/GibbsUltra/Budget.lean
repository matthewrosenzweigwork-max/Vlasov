module
public import KineticRiesz.Frozen.LaneH.EqGibbs
public import Mathlib.Order.Filter.AtTopBot.Field

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory InformationTheory Set Filter Topology KineticRiesz.LaneH
open scoped ENNReal NNReal

theorem half_budget_diverges {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun N => b N / 2) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [hb.eventually (eventually_ge_atTop (2*A))] with N hN
  linarith

theorem simultaneous_budget {d : ℕ} {s B : ℝ} {f₀ : Phase d → ℝ}
    {Q : (N : ℕ) → Measure (Config d N)} (hG : EqGibbs s f₀ Q B)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    (hQ : ∀ᶠ N in atTop, klDiv (Q N) (prodLaw f₀ N) ≤
      ENNReal.ofReal ((N : ℝ) * (b N / 2))) :
    (∀ᶠ N in atTop, klDiv (Q N) (prodLaw f₀ N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
    (∀ᶠ N in atTop, ∀ β ∈ Icc (0 : ℝ) B, klDiv (Q N) (gibbsRef s N f₀ β) ≤
      ENNReal.ofReal ((N : ℝ) * b N)) := by
  have hlarge : ∀ᶠ N in atTop, 2 ≤ b N := hb.eventually (eventually_ge_atTop 2)
  constructor
  · filter_upwards [hQ,hlarge] with N hN hbig
    exact hN.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)))
  · filter_upwards [hQ,hlarge,hG.2 1 one_pos,eventually_ge_atTop (1 : ℕ)] with N hN hbig hG' hN'
    intro β hβ
    obtain ⟨-, -, hx, -, hcomp⟩ := hG' β hβ
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hX : (klDiv (Q N) (prodLaw f₀ N)).toReal ≤ (N : ℝ) * (b N / 2) := by
      simpa only [ENNReal.toReal_ofReal (mul_nonneg hn.le (by linarith : 0 ≤ b N / 2))]
        using ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
    have hdiff : |(klDiv (Q N) (gibbsRef s N f₀ β)).toReal -
        (klDiv (Q N) (prodLaw f₀ N)).toReal| ≤ N := by
      rw [one_div, inv_mul_le_iff₀ hn] at hcomp
      simpa only [mul_one] using hcomp
    have hY := (le_abs_self ((klDiv (Q N) (gibbsRef s N f₀ β)).toReal -
        (klDiv (Q N) (prodLaw f₀ N)).toReal)).trans hdiff
    rw [← ENNReal.ofReal_toReal hx]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hn.le (show 0 ≤ b N / 2 - 1 by linarith)]

end KineticRiesz.Impl.LaneH.GibbsUltra
