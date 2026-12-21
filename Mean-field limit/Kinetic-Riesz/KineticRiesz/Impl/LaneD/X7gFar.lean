module

public import KineticRiesz.Impl.LaneD.X7gMass
public import KineticRiesz.Impl.LaneD.X7gRel
public import KineticRiesz.Impl.LaneD.X7gCut

/-!
# X7g node GP.4c, sub-step c5: the far part (source l.8826-8844)

`∫_I ∫_group 1_{|Y| ≥ R} |Y|^{-1-s} dF_{inf I} dt ≤ C W^{-2} ∑_k (2^k R)^{-1-s} 2^{k+1}R/W ≤ C W^{-3} R^{-s}` (s > 0).
For one source, time in the ball of radius `r` about the target costs at most `2r/(W-2)` (GP.4b, X7gRel); the
layer-cake formula turns this into `∫_I 1_{|Y|≥R}|Y|^{-1-s} dt ≤ (2/(W-2)) ((s+1)/s) R^{-s}` (the continuous form of the
source's dyadic shell sum). The group mass is `≤ E₀/W²` (c1, X7gMass).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- **Layer cake for the far kernel.** If `μ{|Y| < r} ≤ c r` for all `r > 0`, then
`∫ 1_{|Y| ≥ R} |Y|^{-(s+1)} dμ ≤ c ((s+1)/s) R^{-s}` (`s > 0`). -/
theorem lintegral_far_layer {α : Type*} [MeasurableSpace α] (μ : Measure α) {Yn : α → ℝ}
    (hYm : AEMeasurable Yn μ) {s R c : ℝ} (hs : 0 < s) (hR : 0 < R) (hc : 0 ≤ c)
    (hball : ∀ r : ℝ, 0 < r → μ {a | Yn a < r} ≤ ENNReal.ofReal (c * r)) :
    ∫⁻ a, ENNReal.ofReal (if R ≤ Yn a then Yn a ^ (-(s + 1)) else 0) ∂μ ≤
      ENNReal.ofReal (c * ((s + 1) / s) * R ^ (-s)) := by
  set h : α → ℝ := fun a => if R ≤ Yn a then Yn a ^ (-(s + 1)) else 0 with hh
  have hnn : ∀ a, 0 ≤ h a := fun a => by
    simp only [hh]
    split_ifs with hRa
    · exact Real.rpow_nonneg (by linarith) _
    · exact le_rfl
  have Hm : Measurable (fun y : ℝ => if R ≤ y then y ^ (-(s + 1)) else 0) :=
    Measurable.ite measurableSet_Ici (measurable_id.pow_const _) measurable_const
  have hm : AEMeasurable h μ := Hm.comp_aemeasurable hYm
  change ∫⁻ a, ENNReal.ofReal (h a) ∂μ ≤ _
  rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hnn) hm]
  set M : ℝ := R ^ (-(s + 1)) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hR _
  have hs1 : 0 < s + 1 := by linarith
  set g : ℝ → ℝ≥0∞ := fun l => ENNReal.ofReal (c * l ^ (-(1 / (s + 1)))) with hg
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).const_mul c)
  have hle : ∀ a, h a ≤ M := fun a => by
    simp only [hh]
    split_ifs with hRa
    · exact Real.rpow_le_rpow_of_nonpos hR hRa (by linarith)
    · exact hM0.le
  have bound : ∀ l ∈ Ioi (0 : ℝ), μ {a | l < h a} ≤ (Ioc 0 M).indicator g l := fun l hl => by
    have hl0 : 0 < l := hl
    by_cases hlM : l ≤ M
    · rw [indicator_of_mem (show l ∈ Ioc 0 M from ⟨hl0, hlM⟩)]
      refine (measure_mono fun a ha => ?_).trans (hball _ (Real.rpow_pos_of_pos hl0 _))
      simp only [mem_ofPred_eq, hh] at ha ⊢
      split_ifs at ha with hRa
      · have hY0 : 0 < Yn a := by linarith
        have hpos : 0 < Yn a ^ (-(s + 1)) := Real.rpow_pos_of_pos hY0 _
        have h1 := Real.rpow_lt_rpow_of_neg hl0 ha (show -(1 / (s + 1)) < 0 by
          have : 0 < 1 / (s + 1) := by positivity
          linarith)
        rwa [← Real.rpow_mul hY0.le, show -(s + 1) * -(1 / (s + 1)) = 1 by field_simp,
          Real.rpow_one] at h1
      · exact absurd ha (not_lt.2 hl0.le)
    · have hempty : {a | l < h a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hle a).trans (not_le.1 hlM).le
      rw [hempty, measure_empty]
      exact zero_le
  have hint : IntegrableOn (fun l : ℝ => c * l ^ (-(1 / (s + 1)))) (Ioc 0 M) :=
    ((intervalIntegral.intervalIntegrable_rpow' (show -1 < -(1 / (s + 1)) by
      have : 1 / (s + 1) < 1 := by rw [div_lt_one hs1]; linarith
      linarith)).const_mul c).1
  have hval : ∫ l in Ioc 0 M, c * l ^ (-(1 / (s + 1))) = c * ((s + 1) / s) * R ^ (-s) := by
    rw [← intervalIntegral.integral_of_le hM0.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (show -1 < -(1 / (s + 1)) by
        have : 1 / (s + 1) < 1 := by rw [div_lt_one hs1]; linarith
        linarith))]
    have he : -(1 / (s + 1)) + 1 = s / (s + 1) := by field_simp; ring
    have hMp : M ^ (s / (s + 1)) = R ^ (-s) := by
      rw [hM, ← Real.rpow_mul hR.le]
      congr 1
      field_simp
    rw [he, hMp, Real.zero_rpow (by positivity), sub_zero]
    field_simp
  calc ∫⁻ l in Ioi 0, μ {a | l < h a}
      ≤ ∫⁻ l in Ioi 0, (Ioc 0 M).indicator g l := setLIntegral_mono (hgm.indicator measurableSet_Ioc) bound
    _ ≤ ∫⁻ l, (Ioc 0 M).indicator g l := setLIntegral_le_lintegral _ _
    _ = ∫⁻ l in Ioc 0 M, g l := by rw [lintegral_indicator measurableSet_Ioc]
    _ = ENNReal.ofReal (∫ l in Ioc 0 M, c * l ^ (-(1 / (s + 1)))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
        exact mul_nonneg hc (Real.rpow_nonneg hl.1.le _)
    _ = ENNReal.ofReal (c * ((s + 1) / s) * R ^ (-s)) := by rw [hval]

/-- The far kernel in pointwise form: `1_{|y| ≥ R} |K_s(y)| = ofReal (1_{R ≤ |y|} |y|^{-(s+1)})` for `R > 0`. -/
theorem indicator_far_eq {s R : ℝ} (hR : 0 < R) (y : Pos d) :
    (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ) y =
      ENNReal.ofReal (if R ≤ ‖y‖ then ‖y‖ ^ (-(s + 1)) else 0) := by
  by_cases hy : R ≤ ‖y‖
  · have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hR hy)
    rw [indicator_of_mem (by simpa [mem_ball, dist_zero_right] using hy), ite_eq_left hy,
      ← ofReal_norm, norm_rieszForce_eq hy0]
  · rw [indicator_of_notMem (by simpa [mem_ball, dist_zero_right] using hy), ite_eq_right hy,
      ENNReal.ofReal_zero]

/-- **GP.4c c5, one source (l.8829-8844).** -/
theorem far_time_le {s : ℝ} (hs0 : 0 < s) {f : ℝ → Phase d → ℝ} {b : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {a₁ Δ : ℝ} (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {W : ℝ} (hW : 2 < W) {z z₀ : Phase d} (hzW : W ≤ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Icc a₁ (a₁ + Δ), (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ)
        ((Φ t z).1 - (Φ t z₀).1) ≤
      ENNReal.ofReal (2 / (W - 2) * ((s + 1) / s) * R ^ (-s)) := by
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  have hcont : ∀ w : Phase d, ContinuousOn (fun τ => (Φ τ w).1) (Icc a₁ (a₁ + Δ)) := fun w t ht =>
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d)).comp_hasDerivWithinAt t
      ((hΦ'.2 w t (hI ht)).mono hI)).continuousWithinAt
  have hYm : AEMeasurable (fun t => ‖(Φ t z).1 - (Φ t z₀).1‖) (volume.restrict (Icc a₁ (a₁ + Δ))) :=
    (((hcont z).sub (hcont z₀)).norm).aemeasurable measurableSet_Icc
  simp_rw [indicator_far_eq hR]
  refine lintegral_far_layer _ hYm hs0 hR (div_nonneg zero_le_two (by linarith))
    (fun r hr => ?_)
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine (measure_mono fun t ht => ?_).trans
    ((source_time_in_ball_le hΦ hI hstop hW hzW r).trans_eq ?_)
  · exact ⟨ht.2, ht.1⟩
  · congr 1
    ring

/-- **GP.4c c5 (far part of one dyadic group, l.8826-8844):** `≤ (E₀/W²) · (2/(W-2)) ((s+1)/s) R^{-s}`. -/
theorem far_part_le {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) {a₁ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {W : ℝ} (hW : 2 < W) {z₀ : Phase d} {G : Set (Phase d)} (hG : MeasurableSet G)
    (hGW1 : ∀ z ∈ G, W ≤ ‖(Φ a₁ z).2‖) (hGW2 : ∀ z ∈ G, W ≤ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
        (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ) ((Φ t z).1 - (Φ t z₀).1) ≤
      ENNReal.ofReal (((∫ z, ‖z.2‖ ^ 2 * f₀ z) +
        ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) / W ^ 2) *
      ENNReal.ofReal (2 / (W - 2) * ((s + 1) / s) * R ^ (-s)) := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  have hK : Measurable (rieszForce (d := d) s) := by
    unfold rieszForce
    exact (measurable_norm.pow_const _).inv.smul measurable_id
  set Fk : Pos d → ℝ≥0∞ := (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ) with hFk
  have hFkm : Measurable Fk := hK.enorm.indicator measurableSet_ball.compl
  set gG : Phase d → ℝ≥0∞ := G.indicator (fun z => ENNReal.ofReal (f₀ z)) with hgG
  have hgGm : Measurable gG := (ENNReal.measurable_ofReal.comp hf0c.measurable).indicator hG
  set H : ℝ → Phase d → ℝ≥0∞ := fun t z => gG z * Fk ((Y t z).1 - (Y t z₀).1) with hH
  have hYz₀ : Continuous fun p : ℝ × Phase d => Y p.1 z₀ :=
    hYc.comp (continuous_fst.prodMk continuous_const)
  have hHm : Measurable (Function.uncurry H) :=
    (hgGm.comp measurable_snd).mul (hFkm.comp ((hYc.fst.sub hYz₀.fst).measurable))
  have ha₁ : a₁ ∈ Icc (0 : ℝ) b := hI ⟨le_rfl, by linarith⟩
  set B : ℝ := 2 / (W - 2) * ((s + 1) / s) * R ^ (-s) with hB
  have step1 : ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, gG z * Fk ((Φ t z).1 - (Φ t z₀).1) =
      ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, H t z :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => by
      simp only [hH, hΦY t (hI ht)]
  have step3 : ∀ z, ∫⁻ t in Icc a₁ (a₁ + Δ), H t z ≤ gG z * ENNReal.ofReal B := fun z => by
    have hmt : Measurable fun t => Fk ((Y t z).1 - (Y t z₀).1) :=
      hFkm.comp ((hYc.comp (continuous_id.prodMk continuous_const)).fst.sub
        (hYc.comp (continuous_id.prodMk continuous_const)).fst).measurable
    simp only [hH]
    rw [lintegral_const_mul _ hmt]
    by_cases hz : z ∈ G
    · gcongr
      have hc : ∫⁻ t in Icc a₁ (a₁ + Δ), Fk ((Y t z).1 - (Y t z₀).1) =
          ∫⁻ t in Icc a₁ (a₁ + Δ), Fk ((Φ t z).1 - (Φ t z₀).1) :=
        setLIntegral_congr_fun measurableSet_Icc fun t ht => by
          simp only [hΦY t (hI ht)]
      rw [hc]
      exact far_time_le hs0 hΦ hI hstop hW (hGW2 z hz) hR
    · rw [hgG, indicator_of_notMem hz, zero_mul, zero_mul]
  have hmass : ∫⁻ z, gG z ≤ ENNReal.ofReal (((∫ z, ‖z.2‖ ^ 2 * f₀ z) +
      ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) / W ^ 2) := by
    have hf0i : Integrable f₀ := hf0c.integrable_of_hasCompactSupport hc₀
    rw [hgG, lintegral_indicator hG, ← ofReal_integral_eq_lintegral_ofReal hf0i.integrableOn
      (Filter.Eventually.of_forall hf0)]
    exact ENNReal.ofReal_le_ofReal
      (group_mass_le hs0 hsd hf0 hb hf hΦ hc₀ ha₁ (by linarith) hG hGW1)
  calc ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, gG z * Fk ((Φ t z).1 - (Φ t z₀).1)
      = ∫⁻ z, ∫⁻ t in Icc a₁ (a₁ + Δ), H t z := by
        rw [step1]
        exact lintegral_lintegral_swap hHm.aemeasurable
    _ ≤ ∫⁻ z, gG z * ENNReal.ofReal B := lintegral_mono step3
    _ = (∫⁻ z, gG z) * ENNReal.ofReal B := lintegral_mul_const _ hgGm
    _ ≤ _ := by gcongr

end KineticRiesz.Impl.LaneD.X7g
