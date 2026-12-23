module

public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Frozen.Shared.spatialDensity

/-!
# B2 / X5b part 1 (route L, PRD-37): the law of a smooth solution

* `map_fst_withDensity`: the `x`-marginal of `F dz` is `(∫ F(x,v) dv) dx`.
* `pushDensity_eq_withDensity_sol`: for a smooth solution `f` (κ = 1) with its characteristic flow `Φ` on
  `[0,b]`, `pushDensity f₀ Φ t = f_t dz`. Reuses H's staged `charFlow_eq_flow_mp` and
  `lintegral_sol_comp_flow` (GavgFlow/GavgPush).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5b

open Set MeasureTheory
open scoped ENNReal

variable {d : ℕ}

theorem map_fst_withDensity {F : Phase d → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hFm : Measurable F)
    (hFi : ∀ x, Integrable (fun v => F (x, v))) :
    (volume.withDensity fun z => ENNReal.ofReal (F z)).map Prod.fst =
      volume.withDensity fun x => ENNReal.ofReal (spatialDensity F x) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA]
  have hpre : Prod.fst ⁻¹' A = A ×ˢ (univ : Set (Pos d)) := by ext; simp
  rw [hpre, show (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume from rfl,
    setLIntegral_prod (fun z => ENNReal.ofReal (F z))
      (ENNReal.measurable_ofReal.comp hFm).aemeasurable]
  refine setLIntegral_congr_fun hA (fun x _ => ?_)
  rw [Measure.restrict_univ, spatialDensity,
    ofReal_integral_eq_lintegral_ofReal (hFi x) (ae_of_all _ fun v => hF0 _)]

theorem pushDensity_eq_withDensity_sol {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    pushDensity f₀ Φ t = volume.withDensity (ENNReal.ofReal ∘ f t) := by
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ :=
    LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hYt : Continuous (Y t) := hYc.comp (continuous_const.prodMk continuous_id)
  have hΦt : Φ t = Y t := funext (hΦY t ht)
  have h := LaneH.lintegral_sol_comp_flow hs hb le_rfl hb.le hf hΦ ht
  ext A hA
  unfold pushDensity
  rw [hΦt, Measure.map_apply hYt.measurable hA, withDensity_apply _ (hYt.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (hYt.measurable hA), ← lintegral_indicator hA]
  have h1 := h (A.indicator 1)
  rw [hΦt] at h1
  have hl : ∀ w, (A.indicator (ENNReal.ofReal ∘ f t)) w = ENNReal.ofReal (f t w) * A.indicator 1 w :=
    fun w => by by_cases hw : w ∈ A <;> simp [hw]
  have hr : ∀ w, ((Y t ⁻¹' A).indicator fun z => ENNReal.ofReal (f₀ z)) w =
      ENNReal.ofReal (f₀ w) * A.indicator 1 (Y t w) :=
    fun w => by by_cases hw : Y t w ∈ A <;> simp [hw]
  simp_rw [hl, hr]
  exact h1.symm

end KineticRiesz.Impl.LaneE.X5b
