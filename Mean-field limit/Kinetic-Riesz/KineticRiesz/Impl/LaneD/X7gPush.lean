module

public import KineticRiesz.Impl.LaneH.GavgPush

/-!
# X7g node GP.3, step (c5a): kernels integrated against the transported data (source l.8786-8789)

Along a smooth solution on `[0,b]` with characteristic flow `Φ = (X, V)` (κ = 1) and compactly supported
`f₀`: for every nonnegative measurable kernel `h`, uniformly in `u ∈ [0,b]` and `x`,
`∫ |f₀(z)| h(x - X_u(z)) dz ≤ C ∫ h`, with `C = sup |f₀| · |B_R|` (`R` bounding the transported support).
This is the bound `∫_{|y| ≤ 2r} |y|^{-1-s} ρ(x - y) dy ≤ ‖ρ‖_∞ ∫_{|y| ≤ 2r} |y|^{-1-s}` of l.8786-8787.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- **GP.3c5a (kernel against the transported data).** -/
theorem lintegral_flow_le {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) b, ∀ x : Pos d, ∀ h : Pos d → ℝ≥0∞, Measurable h →
      ∫⁻ z, ENNReal.ofReal |f₀ z| * h (x - (Φ u z).1) ≤ ENNReal.ofReal C * ∫⁻ y, h y := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, Yi, hYc, hYic, hinv, hconst, hΦY, hmp⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  obtain ⟨A0, hA0⟩ := hc₀.exists_bound_of_continuous hf0c
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ p ∈ Icc (0 : ℝ) b ×ˢ tsupport f₀, ‖Y p.1 p.2‖ ≤ R :=
    (isCompact_Icc.prod hc₀).exists_bound_of_continuousOn hYc.continuousOn
  set B : Set (Pos d) := closedBall 0 (max R 0) with hBdef
  have hBfin : volume B ≠ ⊤ := (isCompact_closedBall (0 : Pos d) (max R 0)).measure_lt_top.ne
  refine ⟨max A0 0 * volume.real B, mul_nonneg (le_max_right _ _) measureReal_nonneg,
    fun u hu x h hh => ?_⟩
  have hYt : Continuous (Y u) := hYc.comp (continuous_const.prodMk continuous_id)
  have hYit : Continuous (Yi u) := hYic.comp (continuous_const.prodMk continuous_id)
  let e : Phase d ≃ₜ Phase d :=
    { toFun := Y u, invFun := Yi u, left_inv := (hinv u).1, right_inv := (hinv u).2,
      continuous_toFun := hYt, continuous_invFun := hYit }
  have hemb : MeasurableEmbedding (Y u) := e.measurableEmbedding
  have hpush : ∫⁻ z, ENNReal.ofReal |f₀ z| * h (x - (Φ u z).1) =
      ∫⁻ w, ENNReal.ofReal |f u w| * h (x - w.1) := by
    rw [← (hmp u).lintegral_comp_emb hemb (fun w => ENNReal.ofReal |f u w| * h (x - w.1))]
    refine lintegral_congr fun z => ?_
    rw [hconst u hu, hΦY u hu]
  rw [hpush]
  have hpt : ∀ w : Phase d, ENNReal.ofReal |f u w| * h (x - w.1) ≤
      ENNReal.ofReal (max A0 0) * (h (x - w.1) * B.indicator (fun _ => (1 : ℝ≥0∞)) w.2) := fun w => by
    by_cases hw : f u w = 0
    · rw [hw, abs_zero, ENNReal.ofReal_zero, zero_mul]
      exact bot_le
    · have hYw : Y u (Yi u w) = w := (hinv u).2 w
      have hz : f₀ (Yi u w) ≠ 0 := by rwa [← hconst u hu, hYw]
      have hRw := hR (u, Yi u w) ⟨hu, subset_tsupport _ hz⟩
      rw [hYw] at hRw
      have h2 : w.2 ∈ B := by
        rw [hBdef, mem_closedBall, dist_zero_right]
        exact (norm_snd_le w).trans (hRw.trans (le_max_left _ _))
      have hfa : |f u w| ≤ max A0 0 := by
        have := hA0 (Yi u w)
        rw [Real.norm_eq_abs, ← hconst u hu, hYw] at this
        exact this.trans (le_max_left _ _)
      rw [indicator_of_mem h2, mul_one]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hfa) _
  calc ∫⁻ w, ENNReal.ofReal |f u w| * h (x - w.1)
      ≤ ∫⁻ w : Phase d, ENNReal.ofReal (max A0 0) *
          (h (x - w.1) * B.indicator (fun _ => (1 : ℝ≥0∞)) w.2) := lintegral_mono hpt
    _ = ENNReal.ofReal (max A0 0) * ((∫⁻ y, h (x - y)) * volume B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [Measure.volume_eq_prod, lintegral_prod_mul (f := fun y : Pos d => h (x - y))
          (g := B.indicator (fun _ => (1 : ℝ≥0∞)))
          (hh.comp (measurable_const.sub measurable_id)).aemeasurable
          ((measurable_const.indicator measurableSet_closedBall).aemeasurable),
          lintegral_indicator_const measurableSet_closedBall, one_mul]
    _ = ENNReal.ofReal (max A0 0 * volume.real B) * ∫⁻ y, h y := by
        rw [lintegral_sub_left_eq_self h x, ENNReal.ofReal_mul (le_max_right _ _),
          ofReal_measureReal hBfin]
        ring

end KineticRiesz.Impl.LaneD.X7g
