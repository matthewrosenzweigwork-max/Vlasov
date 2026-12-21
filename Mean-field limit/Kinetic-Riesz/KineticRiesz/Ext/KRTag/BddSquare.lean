module
public import KineticRiesz.Ext.KRTag.Impulse
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged

theorem square_small {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (k : ℕ)
    (F G : (n : ℕ) → Ω n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ n x, 0 ≤ F n x)
    (hB : ∀ δ : ℝ≥0∞, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n in atTop, P n {x | B ≤ F n x} ≤ δ)
    (he : ∀ n x, G n x ≤ C * F n x ^ 2 / Real.sqrt (k+n:ℕ)) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P n {x | ε ≤ G n x}) atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨B,hB0,hB'⟩ := hB δ hδ
  have hn : Tendsto (fun n : ℕ => ((k+n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (f := fun n : ℕ => n) (g := fun n => k+n) (fun n => Nat.le_add_left _ _) tendsto_id)
  have hlim : Tendsto (fun n : ℕ => C * B ^ 2 / Real.sqrt (k+n:ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  filter_upwards [hB',hlim.eventually (eventually_lt_nhds hε)] with n h1 h2
  refine le_trans (measure_mono ?_) h1
  intro x hx
  exact le_of_not_gt (fun h => (not_le_of_gt h2) <|
    le_trans hx ((he n x).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hF n x) h.le 2) hC)
      (Real.sqrt_nonneg _))))

#print axioms square_small
end KineticRiesz.Pro.Tagged
