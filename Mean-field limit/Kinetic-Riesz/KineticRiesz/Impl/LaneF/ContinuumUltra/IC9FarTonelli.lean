module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9Near
public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9Pair

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Filter KineticRiesz
open KineticRiesz.Impl.LaneI.X7gIC5 KineticRiesz.Impl.LaneK.X7gJoint
open scoped ENNReal NNReal

variable {d : ℕ}

@[expose] def bigGroup {d : ℕ} (s b : ℝ) (f : ℝ → Phase d → ℝ)
    (Φ : ℝ → Phase d → Phase d) (z₀ : Phase d) (t W : ℝ) : Set (Phase d) :=
  {z | W ≤ pairMin s b f Φ z₀ t z ∧ pairMin s b f Φ z₀ t z < 2 * W}

@[expose] def sepNorm {d : ℕ} (Φ : ℝ → Phase d → Phase d) (z₀ : Phase d) (t : ℝ) (z : Phase d) : ℝ :=
  ‖(Φ t z).1 - (Φ t z₀).1‖

@[expose] def farKernel (R v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if R ≤ v then v ^ (-3 : ℝ) else 0)

theorem measurable_farKernel (R : ℝ) : Measurable (farKernel R) :=
  ((measurable_id.pow_const _).ite (measurableSet_le measurable_const measurable_id) measurable_const).ennreal_ofReal

theorem kernel_near_add_far (R v : ℝ) :
    ENNReal.ofReal (v ^ (-3 : ℝ)) =
      ENNReal.ofReal (if v < R then v ^ (-3 : ℝ) else 0) + farKernel R v := by
  unfold farKernel
  by_cases hv : v < R
  · simp only [ite_eq_left hv, ite_eq_right (not_le.mpr hv), ENNReal.ofReal_zero, add_zero]
  · simp only [ite_eq_right hv, ite_eq_left (le_of_not_gt hv), ENNReal.ofReal_zero, zero_add]

/-- After exchanging time and original labels, each member of the high group is charged once
to its original tail mass, using the individual cumulative-acceleration transit estimate. -/
theorem ic9_group_far {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hfm : Measurable f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {W Λ : ℝ} (hW : 0 < W) (hWΛ : W ≤ Λ) (z₀ : Phase d)
    (hΛ : ∀ z, 1 + accel s f Φ b z ≤ Λ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in bigGroup s b f Φ z₀ t W, ENNReal.ofReal (f₀ z) *
        farKernel R (sepNorm Φ z₀ t z) ≤
      ENNReal.ofReal (40 * Λ / W ^ 2 * R ^ (-2 : ℝ)) * labelWeight f₀ (tailSet (accel s f Φ b) W) := by
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  let Y := fun q : ℝ × Phase d => Φ (pr b hb q.1) q.2
  let Y₀ := fun q : ℝ × Phase d => Y (q.1,z₀)
  have hY : Continuous Y := continuous_charFlow_joint hr hb hf hΦ
  have hY₀ : Continuous Y₀ := hY.comp (continuous_fst.prodMk continuous_const)
  let m := fun q : ℝ × Phase d => min (accel s f Φ b q.2) ‖(Y q).2 - (Y₀ q).2‖
  let y := fun q : ℝ × Phase d => ‖(Y q).1 - (Y₀ q).1‖
  have hamm := measurable_accel hs0 hsd hb hf hΦ
  have hm : Measurable m := (hamm.comp measurable_snd).min ((hY.measurable.snd.sub hY₀.measurable.snd).norm)
  have hy : Measurable y := (hY.measurable.fst.sub hY₀.measurable.fst).norm
  let H := {q | W ≤ m q ∧ m q < 2 * W}
  have hH : MeasurableSet H :=
    (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  let g := H.indicator (fun q : ℝ × Phase d => ENNReal.ofReal (f₀ q.2) * farKernel R (y q))
  have hg : Measurable g :=
    ((hfm.ennreal_ofReal.comp measurable_snd).mul ((measurable_farKernel R).comp hy)).indicator hH
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) (z : Phase d) :
      ((t,z) ∈ H ↔ z ∈ bigGroup s b f Φ z₀ t W) ∧ y (t,z) = sepNorm Φ z₀ t z := by
    simp [H, m, y, Y, Y₀, bigGroup, pairMin, sepNorm, pr_eq_self hb ht]
  calc
    _ = ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z, g (t,z) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hHm : MeasurableSet (bigGroup s b f Φ z₀ t W) := by
          convert hH.preimage (measurable_const.prodMk measurable_id : Measurable fun z : Phase d => (t,z)) using 1
          exact Set.ext fun z => (hEq t (Ioo_subset_Icc_self ht) z).1.symm
        rw [← lintegral_indicator hHm]
        refine lintegral_congr fun z => ?_
        have h := hEq t (Ioo_subset_Icc_self ht) z
        dsimp only [g]
        by_cases hz : z ∈ bigGroup s b f Φ z₀ t W
        · rw [indicator_of_mem hz, indicator_of_mem (h.1.2 hz), h.2]
        · rw [indicator_of_notMem hz, indicator_of_notMem (fun hh => hz (h.1.1 hh))]
    _ = ∫⁻ z, ∫⁻ t in Ioo (0 : ℝ) b, g (t,z) := lintegral_lintegral_swap hg.aemeasurable
    _ ≤ _ := by
      have hTail : MeasurableSet (tailSet (accel s f Φ b) W) := measurableSet_le measurable_const hamm
      rw [labelWeight, ← lintegral_const_mul _ hfm.ennreal_ofReal, ← lintegral_indicator hTail]
      refine lintegral_mono fun z => ?_
      let G := {t | (t,z) ∈ H}
      have hG : MeasurableSet G := hH.preimage (measurable_id.prodMk measurable_const)
      have hGvel (t : ℝ) (htG : t ∈ G) (ht : t ∈ Icc (0 : ℝ) b) :
          W ≤ ‖(Φ t z).2 - (Φ t z₀).2‖ :=
        (min_le_right _ _).trans' ((hEq t ht z).1.1 htG).1
      by_cases hz : z ∈ tailSet (accel s f Φ b) W
      · rw [indicator_of_mem hz]
        have h1 : ∫⁻ t in Ioo (0 : ℝ) b, g (t,z) =
            ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (f₀ z) * G.indicator
              (fun t => farKernel R (sepNorm Φ z₀ t z)) t := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          dsimp only [g]
          by_cases htG : t ∈ G
          · rw [indicator_of_mem (show (t,z) ∈ H from htG), indicator_of_mem htG, (hEq t (Ioo_subset_Icc_self ht) z).2]
          · rw [indicator_of_notMem (show (t,z) ∉ H from htG), indicator_of_notMem htG, mul_zero]
        rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [mul_comm (ENNReal.ofReal (f₀ z))]
        refine mul_le_mul_left ?_ _
        rw [lintegral_indicator hG, Measure.restrict_restrict hG]
        have hSub : G ∩ Ioo (0 : ℝ) b ⊆ G ∩ Icc (0 : ℝ) b :=
          fun _ ht => ⟨ht.1,Ioo_subset_Icc_self ht.2⟩
        have hI := lintegral_mono_set (μ := (volume : Measure ℝ))
          (f := fun t => farKernel R (sepNorm Φ z₀ t z)) hSub
        refine hI.trans ?_
        rw [inter_comm G]
        exact physical_pair_screened_far hs0 hsd hb hf hΦ hW hWΛ z z₀ hΛ hG hGvel hR
      · rw [indicator_of_notMem hz]
        have he : ∫⁻ t in Ioo (0 : ℝ) b, g (t,z) = 0 := by
          refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_).trans lintegral_zero
          dsimp only [g]
          rw [indicator_of_notMem (show (t,z) ∉ H from fun htH =>
            hz (((hEq t (Ioo_subset_Icc_self ht) z).1.1 htH).1.trans (min_le_left _ _)))]
        rw [he]

end KineticRiesz.Impl.LaneF.ContinuumUltra
