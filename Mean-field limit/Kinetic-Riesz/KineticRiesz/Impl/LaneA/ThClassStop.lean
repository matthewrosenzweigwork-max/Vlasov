module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# th:class TC-9 (l.4434-4447), author A: the law of the surviving trajectories

"On the image of trajectories with `σ > t`, the density ratio with respect to `ν_t` is bounded by `n^{3l}`.
Indeed this is precisely eq:change, since each of `|Q(t)|, |Q(0)|, I(t)` is bounded by `l log n`."

- `map_restrict_withDensity_le`: if the time-`t` map `Y` sends the survival set `S` into phase space without
  increasing volume (`(μ|_S).map Y ≤ μ`, volume preservation of the interacting flow on its domain) and
  `G₀ ≤ c · G_t ∘ Y` on `S`, then `Law_{G₀ μ}(Y, S) ≤ c · G_t μ` (restriction before the image).
- `ratio_le_of_change`: eq:change (`log(G₀(Z(0))/G_t(Z(t))) = Q(t) - Q(0) - ∫ 𝒟(log G + Q)`) with
  `|Q(t)|, |Q(0)| ≤ l log n` and `∫|𝒟(…)| ≤ l log n` gives the ratio bound `n^{3l}`.
- `stopped_law_le`: the two combined, in the source's form.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory Set
open scoped ENNReal

theorem map_restrict_withDensity_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : X → X)
    {S : Set X} (hS : MeasurableSet S) (hY : AEMeasurable Y (μ.restrict S))
    (hvol : (μ.restrict S).map Y ≤ μ) {G₀ Gt : X → ℝ≥0∞} (hG₀ : Measurable G₀) (hGt : Measurable Gt)
    {c : ℝ≥0∞} (hratio : ∀ z ∈ S, G₀ z ≤ c * Gt (Y z)) :
    ((μ.withDensity G₀).restrict S).map Y ≤ c • μ.withDensity Gt := by
  rw [Measure.le_iff]
  intro E hE
  rw [restrict_withDensity hS]
  have hY' : AEMeasurable Y ((μ.restrict S).withDensity G₀) := hY.mono_ac (withDensity_absolutelyContinuous _ _)
  have hind : Measurable (E.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hE
  have hcG : Measurable (E.indicator fun y => c * Gt y) := (hGt.const_mul c).indicator hE
  calc ((μ.restrict S).withDensity G₀).map Y E
      = ∫⁻ y, E.indicator 1 y ∂(((μ.restrict S).withDensity G₀).map Y) :=
        (lintegral_indicator_one hE).symm
    _ = ∫⁻ z, E.indicator 1 (Y z) ∂((μ.restrict S).withDensity G₀) :=
        lintegral_map' hind.aemeasurable hY'
    _ = ∫⁻ z, G₀ z * E.indicator 1 (Y z) ∂(μ.restrict S) :=
        lintegral_withDensity_eq_lintegral_mul₀ hG₀.aemeasurable (hind.comp_aemeasurable hY)
    _ ≤ ∫⁻ z, E.indicator (fun y => c * Gt y) (Y z) ∂(μ.restrict S) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun z hz => ?_))
        by_cases hYz : Y z ∈ E
        · rw [indicator_of_mem hYz, indicator_of_mem hYz, Pi.one_apply, mul_one]
          exact hratio z hz
        · rw [indicator_of_notMem hYz, indicator_of_notMem hYz, mul_zero]
    _ = ∫⁻ y, E.indicator (fun y => c * Gt y) y ∂((μ.restrict S).map Y) :=
        (lintegral_map' hcG.aemeasurable hY).symm
    _ ≤ ∫⁻ y, E.indicator (fun y => c * Gt y) y ∂μ := lintegral_mono' hvol le_rfl
    _ = c * ∫⁻ y in E, Gt y ∂μ := by
        rw [lintegral_indicator hE, lintegral_const_mul c hGt]
    _ = (c • μ.withDensity Gt) E := by
        rw [Measure.smul_apply, withDensity_apply _ hE, smul_eq_mul]

/-- eq:change with the three stopping bounds gives the density ratio `n^{3l}`. -/
theorem ratio_le_of_change {G₀ Gt Qt Q₀ Dint I l n : ℝ} (hG₀ : 0 < G₀) (hGt : 0 < Gt) (hn : 0 < n)
    (hchange : Real.log (G₀ / Gt) = Qt - Q₀ - Dint) (hDint : |Dint| ≤ I)
    (hQt : |Qt| ≤ l * Real.log n) (hQ₀ : |Q₀| ≤ l * Real.log n) (hI : I ≤ l * Real.log n) :
    G₀ ≤ n ^ (3 * l) * Gt := by
  have hlog : Real.log (G₀ / Gt) ≤ 3 * l * Real.log n := by
    rw [hchange]
    have h1 := le_abs_self Qt
    have h2 := neg_abs_le Q₀
    have h3 := neg_abs_le Dint
    linarith
  have hpos : 0 < G₀ / Gt := div_pos hG₀ hGt
  have h : G₀ / Gt ≤ Real.exp (3 * l * Real.log n) :=
    calc G₀ / Gt = Real.exp (Real.log (G₀ / Gt)) := (Real.exp_log hpos).symm
      _ ≤ _ := Real.exp_le_exp.2 hlog
  have hr : n ^ (3 * l) = Real.exp (3 * l * Real.log n) := by
    rw [Real.rpow_def_of_pos hn, mul_comm]
  rw [hr, ← div_le_iff₀ hGt]
  exact h

/-- **TC-9 (l.4441-4447).** `Law_{ν₀}(Z(t), σ > t) ≤ n^{3l} ν_t` with `ν₀ = G₀ μ`, `ν_t = G_t μ`, the survival
set `S = {σ > t}`, and the time-`t` map `Y` of the interacting flow on `S`. -/
theorem stopped_law_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : X → X) {S : Set X}
    (hS : MeasurableSet S) (hY : AEMeasurable Y (μ.restrict S)) (hvol : (μ.restrict S).map Y ≤ μ)
    {G₀ Gt : X → ℝ} (hG₀ : Measurable G₀) (hGt : Measurable Gt) {n l : ℝ} (hn : 0 < n)
    (hratio : ∀ z ∈ S, G₀ z ≤ n ^ (3 * l) * Gt (Y z)) :
    ((μ.withDensity fun z => ENNReal.ofReal (G₀ z)).restrict S).map Y ≤
      ENNReal.ofReal (n ^ (3 * l)) • μ.withDensity fun z => ENNReal.ofReal (Gt z) := by
  refine map_restrict_withDensity_le μ Y hS hY hvol hG₀.ennreal_ofReal hGt.ennreal_ofReal
    fun z hz => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _)]
  exact ENNReal.ofReal_le_ofReal (hratio z hz)

end KineticRiesz.Impl.LaneA.ThClass
