module

public import KineticRiesz.Impl.LaneC.PropGradientTreeAnti

/-!
# S6 (sec:geometry#forest), integrating against `ω²` (l.2130-2137)

"First restrict every integrated velocity to a unit cube ... Finally sum the suprema of
`sup_x w_t(x,v)` over the velocity cubes independently at each vertex." We use the continuous form
of this device: `ω²(x, v) ≤ μ(v_c)` for every centre `v_c` with `|v - v_c| ≤ 1`, average over the
centres, and exchange the integrals (Tonelli). The weighted integral is then bounded by
`(|B_1|⁻¹ ∫ μ)^m` times a volume bound that is uniform in the centres.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz
open scoped ENNReal NNReal

/-- Integral of a product of one-variable functions over `Fin m → α`. -/
theorem lintegral_pi_prod {α : Type} [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    ∀ (m : ℕ) (f : Fin m → α → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin m → α, ∏ i, f i (x i) = ∏ i, ∫⁻ a, f i a
  | 0, f, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      rw [volume_pi, Measure.pi_of_empty]
      simp
  | m + 1, f, hf => by
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
      rw [← (hmp.symm _).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      have e : ∀ p : α × (Fin m → α),
          ∏ i, f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0).symm p i) =
            f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := by
        intro p
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove]
      simp_rw [e]
      have hpm := lintegral_prod_mul (μ := (volume : Measure α))
        (ν := (volume : Measure (Fin m → α))) (f := f 0)
        (g := fun y : Fin m → α => ∏ i, f i.succ (y i)) (hf 0).aemeasurable
        (Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
      rw [Measure.volume_eq_prod, hpm,
        lintegral_pi_prod m (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

variable {d : ℕ}

/-- **Envelope averaging.** If `ω(x, v) ≤ μ(v_c)` whenever `|v - v_c| ≤ 1`, and the part of `S`
with velocities in the unit balls around any centres `vc` has volume `≤ Bd`, then
`∫_S ∏ ω(z_n) ≤ (|B_1|⁻¹ ∫ μ)^m Bd`. -/
theorem forest_int {m : ℕ} (ω : Phase d → ℝ) (μv : Pos d → ℝ) (hμm : Measurable μv)
    (hω : ∀ (x v vc : Pos d), ‖v - vc‖ ≤ 1 → ω (x, v) ≤ μv vc)
    (S : Set (Fin m → Phase d)) (hS : MeasurableSet S) (Bd : ℝ≥0∞)
    (hvol : ∀ vc : Fin m → Pos d,
      volume {z : Fin m → Phase d | z ∈ S ∧ ∀ i, ‖(z i).2 - vc i‖ ≤ 1} ≤ Bd) :
    ∫⁻ z, (∏ n, ENNReal.ofReal (ω (z n))) * S.indicator 1 z ≤
      ((volume (closedBall (0 : Pos d) 1))⁻¹ * ∫⁻ v, ENNReal.ofReal (μv v)) ^ m * Bd := by
  set c := volume (closedBall (0 : Pos d) 1) with hc
  have hc0 : c ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
  have hct : c ≠ ⊤ := measure_closedBall_lt_top.ne
  set f : Pos d → ℝ≥0∞ := fun v => ENNReal.ofReal (μv v) with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp hμm
  -- (P1) one point
  have P1 : ∀ p : Phase d, ENNReal.ofReal (ω p) ≤
      c⁻¹ * ∫⁻ v, (closedBall p.2 1).indicator f v := by
    intro p
    rw [lintegral_indicator measurableSet_closedBall]
    have h1 : ∫⁻ _ in closedBall p.2 1, ENNReal.ofReal (ω p) ≤ ∫⁻ v in closedBall p.2 1, f v := by
      refine setLIntegral_mono hfm fun v hv => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hv' : ‖p.2 - v‖ ≤ 1 := by rw [norm_sub_rev, ← dist_eq_norm]; exact hv
      simpa using hω p.1 p.2 v hv'
    rw [setLIntegral_const, Measure.addHaar_closedBall_center] at h1
    calc ENNReal.ofReal (ω p) = c⁻¹ * (ENNReal.ofReal (ω p) * c) := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hc0 hct, mul_one]
      _ ≤ c⁻¹ * ∫⁻ v in closedBall p.2 1, f v := by gcongr
  -- (P2) all points: product of averages = average over the product of centres
  set g : (Fin m → Phase d) → (Fin m → Pos d) → ℝ≥0∞ := fun z vc =>
    ∏ n, (closedBall (z n).2 1).indicator f (vc n) with hg
  have hgm : Measurable (Function.uncurry g) := by
    show Measurable fun p : (Fin m → Phase d) × (Fin m → Pos d) =>
      ∏ n, (closedBall (p.1 n).2 1).indicator f (p.2 n)
    refine Finset.measurable_prod _ fun n _ => ?_
    have hm' : Measurable ({p : (Fin m → Phase d) × (Fin m → Pos d) | dist (p.2 n) (p.1 n).2 ≤ 1}.indicator
        (fun p => f (p.2 n))) :=
      Measurable.indicator (hfm.comp ((measurable_pi_apply n).comp measurable_snd))
        (measurableSet_le (by fun_prop) measurable_const)
    convert hm' using 1
    funext p
    simp only [Set.indicator, mem_closedBall, Set.mem_setOf_eq]
  have P2 : ∀ z : Fin m → Phase d, ∏ n, ENNReal.ofReal (ω (z n)) ≤ c⁻¹ ^ m * ∫⁻ vc, g z vc := by
    intro z
    rw [hg, lintegral_pi_prod m (fun n => (closedBall (z n).2 1).indicator f)
      (fun n => hfm.indicator measurableSet_closedBall)]
    calc ∏ n, ENNReal.ofReal (ω (z n)) ≤ ∏ n, c⁻¹ * ∫⁻ v, (closedBall (z n).2 1).indicator f v :=
          Finset.prod_le_prod' fun n _ => P1 (z n)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- (P3) inner bound, uniform in the centres
  have P3 : ∀ vc : Fin m → Pos d, ∫⁻ z, g z vc * S.indicator 1 z ≤ (∏ n, f (vc n)) * Bd := by
    intro vc
    set T := {z : Fin m → Phase d | z ∈ S ∧ ∀ i, ‖(z i).2 - vc i‖ ≤ 1} with hT
    have hle : ∀ z, g z vc * S.indicator 1 z ≤ (∏ n, f (vc n)) * T.indicator 1 z := by
      intro z
      by_cases hall : ∀ n, dist (vc n) (z n).2 ≤ 1
      · have hgz : g z vc = ∏ n, f (vc n) := by
          refine Finset.prod_congr rfl fun n _ => ?_
          rw [Set.indicator_of_mem (by rw [mem_closedBall]; exact hall n)]
        rw [hgz]
        by_cases hzS : z ∈ S
        · have hzT : z ∈ T := ⟨hzS, fun i => by
            rw [norm_sub_rev, ← dist_eq_norm]; exact hall i⟩
          rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzT]
        · rw [Set.indicator_of_notMem hzS, mul_zero]; exact bot_le
      · push_neg at hall
        obtain ⟨n, hn⟩ := hall
        have hgz : g z vc = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
          rw [Set.indicator_of_notMem (by rw [mem_closedBall]; exact not_le.2 hn)]
        rw [hgz, zero_mul]; exact bot_le
    have hTm : MeasurableSet T := by
      have e : T = S ∩ ⋂ i, {z : Fin m → Phase d | ‖(z i).2 - vc i‖ ≤ 1} := by
        ext z; simp [hT]
      rw [e]
      exact hS.inter (MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const)
    calc ∫⁻ z, g z vc * S.indicator 1 z ≤ ∫⁻ z, (∏ n, f (vc n)) * T.indicator 1 z :=
          lintegral_mono hle
      _ = (∏ n, f (vc n)) * volume T := by
          rw [lintegral_const_mul _ (measurable_one.indicator hTm), lintegral_indicator_one hTm]
      _ ≤ (∏ n, f (vc n)) * Bd := by gcongr; exact hvol vc
  -- assemble
  have hSm : Measurable (S.indicator (1 : (Fin m → Phase d) → ℝ≥0∞)) := measurable_one.indicator hS
  calc ∫⁻ z, (∏ n, ENNReal.ofReal (ω (z n))) * S.indicator 1 z
      ≤ ∫⁻ z, c⁻¹ ^ m * ∫⁻ vc : Fin m → Pos d, g z vc * S.indicator 1 z := by
        refine lintegral_mono fun z => ?_
        rw [lintegral_mul_const' _ _ (by
          by_cases hz : z ∈ S
          · rw [Set.indicator_of_mem hz]; exact ENNReal.one_ne_top
          · rw [Set.indicator_of_notMem hz]; exact ENNReal.zero_ne_top), ← mul_assoc]
        exact mul_le_mul_left (P2 z) _
    _ = c⁻¹ ^ m * ∫⁻ vc : Fin m → Pos d, ∫⁻ z, g z vc * S.indicator 1 z := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hc0))]
        congr 1
        have hsf1 : SigmaFinite (volume : Measure (Phase d)) := by
          rw [Measure.volume_eq_prod]; infer_instance
        have hsf : SFinite (volume : Measure (Fin m → Phase d)) := by
          rw [volume_pi]; infer_instance
        refine lintegral_lintegral_swap ?_
        exact (hgm.mul (hSm.comp measurable_fst)).aemeasurable
    _ ≤ c⁻¹ ^ m * ∫⁻ vc : Fin m → Pos d, (∏ n, f (vc n)) * Bd := by
        gcongr with vc; exact P3 vc
    _ = (c⁻¹ * ∫⁻ v, f v) ^ m * Bd := by
        have hpm : Measurable fun vc : Fin m → Pos d => ∏ n, f (vc n) :=
          Finset.measurable_prod _ fun n _ => hfm.comp (measurable_pi_apply n)
        rw [lintegral_mul_const _ hpm,
          lintegral_pi_prod m (fun _ => f) (fun _ => hfm), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_pow]
        ring

end KineticRiesz.Impl.LaneC.PropGradientAux
