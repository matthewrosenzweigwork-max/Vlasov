module

public import KineticRiesz.Impl.LaneH.GavgPush

/-!
# X7g node GP.1s: label-restricted density bound (source l.8756-8763, used at l.8818-8826, l.9045-9047)

The spatial density at time `t` of the sources with labels in `S` is at most `sup f₀ · |V|` whenever their
velocities at time `t` lie in a measurable set `V` ("their velocities belong to two balls ... and the phase density
stays bounded", l.8819-8820). Stated in the dual form used by the consumers: for every nonnegative measurable
`φ` on positions, `∫_S f₀(z) φ(X_t z) dz ≤ M₀ |V| ∫ φ`. The constant is independent of the support of `f₀`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- **GP.1s (label-restricted density bound).** -/
theorem lintegral_label_le {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) {M₀ : ℝ}
    (hM₀ : ∀ z, f₀ z ≤ M₀) {S : Set (Phase d)} {V : Set (Pos d)} (hV : MeasurableSet V)
    (hSV : ∀ z ∈ S, f₀ z ≠ 0 → (Φ t z).2 ∈ V) (φ : Pos d → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (f₀ z)) z * φ (Φ t z).1 ≤
      ENNReal.ofReal M₀ * volume V * ∫⁻ x, φ x := by
  obtain ⟨Y, Yi, hYc, hYic, hinv, hconst, hΦY, hmp⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hYt : Continuous (Y t) := hYc.comp (continuous_const.prodMk continuous_id)
  have hYit : Continuous (Yi t) := hYic.comp (continuous_const.prodMk continuous_id)
  let e : Phase d ≃ₜ Phase d :=
    { toFun := Y t, invFun := Yi t, left_inv := (hinv t).1, right_inv := (hinv t).2,
      continuous_toFun := hYt, continuous_invFun := hYit }
  have hemb : MeasurableEmbedding (Y t) := e.measurableEmbedding
  set G : Phase d → ℝ≥0∞ := fun w =>
    S.indicator (fun z => ENNReal.ofReal (f₀ z)) (Yi t w) * φ w.1 with hG
  have hpush : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (f₀ z)) z * φ (Φ t z).1 = ∫⁻ w, G w := by
    rw [← (hmp t).lintegral_comp_emb hemb G]
    refine lintegral_congr fun z => ?_
    simp only [hG, (hinv t).1 z, hΦY t ht]
  rw [hpush]
  have hpt : ∀ w : Phase d, G w ≤ ENNReal.ofReal M₀ * (φ w.1 * V.indicator (fun _ => (1 : ℝ≥0∞)) w.2) :=
    fun w => by
      simp only [hG]
      by_cases hS : Yi t w ∈ S
      · rw [indicator_of_mem hS]
        by_cases h0 : f₀ (Yi t w) = 0
        · rw [h0, ENNReal.ofReal_zero, zero_mul]; exact bot_le
        · have hw : Y t (Yi t w) = w := (hinv t).2 w
          have hmem : w.2 ∈ V := by
            have := hSV (Yi t w) hS h0
            rwa [hΦY t ht, hw] at this
          rw [indicator_of_mem hmem, mul_one]
          gcongr
          exact hM₀ _
      · rw [indicator_of_notMem hS, zero_mul]; exact bot_le
  calc ∫⁻ w, G w ≤ ∫⁻ w : Phase d, ENNReal.ofReal M₀ *
        (φ w.1 * V.indicator (fun _ => (1 : ℝ≥0∞)) w.2) := lintegral_mono hpt
    _ = ENNReal.ofReal M₀ * ((∫⁻ x, φ x) * volume V) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [Measure.volume_eq_prod, lintegral_prod_mul (f := φ)
          (g := V.indicator (fun _ => (1 : ℝ≥0∞))) hφ.aemeasurable
          ((measurable_const.indicator hV).aemeasurable), lintegral_indicator_const hV, one_mul]
    _ = ENNReal.ofReal M₀ * volume V * ∫⁻ x, φ x := by ring

end KineticRiesz.Impl.LaneD.X7g
