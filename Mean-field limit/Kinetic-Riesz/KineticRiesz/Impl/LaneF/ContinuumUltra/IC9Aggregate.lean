module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9Group

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric Filter KineticRiesz
open KineticRiesz.Impl.LaneI.X7gIC5
open scoped ENNReal NNReal

variable {d : ℕ}

@[expose] def smallGroup {d : ℕ} (s b : ℝ) (f : ℝ → Phase d → ℝ)
    (Φ : ℝ → Phase d → Phase d) (z₀ : Phase d) (t : ℝ) : Set (Phase d) :=
  {z | pairMin s b f Φ z₀ t z < 1}

@[expose] def IC9UnitKernel (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce 2 y‖ₑ

theorem IC9UnitKernel_finite {d : ℕ} (hd : 4 ≤ d) : IC9UnitKernel d ≠ ⊤ := by
  have h : (4 : ℝ) ≤ d := by exact_mod_cast hd
  exact (KineticRiesz.Impl.LaneD.X7g.lintegral_unitBall_rieszForce_lt_top
    (s := (2 : ℝ)) (by norm_num) (by linarith)).ne

/-- The small group costs a bounded amount, including the contribution outside the unit ball. -/
theorem ic9_small_cost {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) {S : ℝ}
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S)
    {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (ctx : IC8Context s f₀ b f Φ Yi) (z₀ : Phase d) :
    ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in smallGroup s b f Φ z₀ t,
      ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) ≤
      ENNReal.ofReal T * (IC9DensConstant d S * IC9UnitKernel d + 1) := by
  obtain ⟨m,y,hm,hy,he⟩ := pair_representatives hs0 hsd hb hf hΦ z₀
  let C := IC9DensConstant d S * IC9UnitKernel d + 1
  have hper (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) :
      ∫⁻ z in smallGroup s b f Φ z₀ t, ENNReal.ofReal (f₀ z) *
        ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) ≤ C := by
    have ht' := Ioo_subset_Icc_self ht
    have hM : Measurable (pairMin s b f Φ z₀ t) := by
      convert hm.comp (measurable_const.prodMk measurable_id :
          Measurable fun z : Phase d => (t,z)) using 1
      funext z
      exact (he t ht' z).1.symm
    have hY : Measurable (sepNorm Φ z₀ t) := by
      convert hy.comp (measurable_const.prodMk measurable_id :
          Measurable fun z : Phase d => (t,z)) using 1
      funext z
      exact (he t ht' z).2.symm
    have hG : MeasurableSet (smallGroup s b f Φ z₀ t) := measurableSet_lt hM measurable_const
    have hN := ic9_screened_near hs0 hsd hp hS hb hf hΦ ctx ht' z₀
      (W := 1) le_rfl hG (fun z hz => by
        have h : pairMin s b f Φ z₀ t z < 1 := hz
        linarith)
      (R := 1) zero_lt_one
    have hN' : (∫⁻ z in smallGroup s b f Φ z₀ t,
        ENNReal.ofReal (f₀ z) * nearKernel 1 (sepNorm Φ z₀ t z)) ≤
        IC9DensConstant d S * IC9UnitKernel d := by
      simp only [one_pow, Real.one_rpow, ENNReal.ofReal_one, mul_one, one_mul] at hN
      exact hN
    have hFar : ∫⁻ z in smallGroup s b f Φ z₀ t,
        ENNReal.ofReal (f₀ z) * farKernel 1 (sepNorm Φ z₀ t z) ≤ 1 := by
      have hK (z : Phase d) : farKernel 1 (sepNorm Φ z₀ t z) ≤ 1 := by
        unfold farKernel
        by_cases hz : 1 ≤ sepNorm Φ z₀ t z
        · rw [ite_eq_left hz, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hz (by norm_num))
        · simp [hz]
      have hL : (∫⁻ z in smallGroup s b f Φ z₀ t,
          ENNReal.ofReal (f₀ z) * farKernel 1 (sepNorm Φ z₀ t z)) ≤
          ∫⁻ z in smallGroup s b f Φ z₀ t, ENNReal.ofReal (f₀ z) := by
        refine lintegral_mono fun z => ?_
        simpa only [mul_one] using (mul_le_mul_right (hK z) (ENNReal.ofReal (f₀ z)))
      exact hL.trans (labelWeight_le_one hp _)
    simp_rw [kernel_near_add_far 1, mul_add]
    have hmN : Measurable (fun z => ENNReal.ofReal (f₀ z) * nearKernel 1 (sepNorm Φ z₀ t z)) :=
      ctx.data_cont.measurable.ennreal_ofReal.mul ((measurable_nearKernel 1).comp hY)
    change (∫⁻ z in smallGroup s b f Φ z₀ t,
      ENNReal.ofReal (f₀ z) * nearKernel 1 (sepNorm Φ z₀ t z) +
      ENNReal.ofReal (f₀ z) * farKernel 1 (sepNorm Φ z₀ t z)) ≤ C
    rw [lintegral_add_left (μ := volume.restrict (smallGroup s b f Φ z₀ t)) hmN]
    exact add_le_add hN' hFar
  calc
    _ ≤ ∫⁻ _ in Ioo (0 : ℝ) b, C := setLIntegral_mono' measurableSet_Ioo hper
    _ = C * ENNReal.ofReal b := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbT) _

/-- The low group and finitely many high groups dominate the unpartitioned kernel along the
same physical target. This version keeps all sum and integration identities measurable. -/
theorem ic9_dyadic_decomposition {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hfm : Measurable f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Λ : ℝ} (hΛ : ∀ z, 1 + accel s f Φ b z ≤ Λ) (z₀ : Phase d) :
    ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z, ENNReal.ofReal (f₀ z) *
        ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) ≤
      (∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in smallGroup s b f Φ z₀ t,
        ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ))) +
      ∑ k ∈ Finset.range (inversecubeGroupCount Λ),
        ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in bigGroup s b f Φ z₀ t (2 ^ k),
          ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) := by
  obtain ⟨m,y,hm,hy,he⟩ := pair_representatives hs0 hsd hb hf hΦ z₀
  -- The chosen representative has the cap at all times. Use an additional min
  -- outside the observed time interval so the pointwise domination applies globally.
  let m' := fun q => min (m q) Λ
  have hm' : Measurable m' := hm.min measurable_const
  have hreal (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) (z : Phase d) :
      m' (t,z) = pairMin s b f Φ z₀ t z :=
    min_eq_left (show m (t,z) ≤ Λ by
      rw [(he t (Ioo_subset_Icc_self ht) z).1]
      exact (min_le_left _ _).trans (by linarith [hΛ z])) |>.trans
      (he t (Ioo_subset_Icc_self ht) z).1
  let T := timeSlab b
  let F := fun q : ℝ × Phase d => ENNReal.ofReal (f₀ q.2) * ENNReal.ofReal (y q ^ (-3 : ℝ))
  have hF : Measurable F := (hfm.ennreal_ofReal.comp measurable_snd).mul (hy.pow_const _).ennreal_ofReal
  let G₀ := {q | m' q < 1}
  let G := fun k : ℕ => {q | (2 : ℝ) ^ k ≤ m' q ∧ m' q < 2 * (2 : ℝ) ^ k}
  have hG₀ : MeasurableSet G₀ := measurableSet_lt hm' measurable_const
  have hG (k : ℕ) : MeasurableSet (G k) :=
    (measurableSet_le measurable_const hm').inter (measurableSet_lt hm' measurable_const)
  let I := Finset.range (inversecubeGroupCount Λ)
  have hpt (q : ℝ × Phase d) :
      F q ≤ G₀.indicator F q + ∑ k ∈ I, (G k).indicator F q := by
    classical
    by_cases h0 : q ∈ G₀
    · rw [indicator_of_mem h0]
      exact le_self_add
    · have hm1 : 1 ≤ m' q := le_of_not_gt h0
      obtain ⟨k, hk, hkl, hku⟩ := powerTwo_group_range hm1 (min_le_right _ _)
      apply (Finset.single_le_sum (f := fun k => (G k).indicator F q) (fun _ _ => zero_le)
        (Finset.mem_range.2 hk)).trans (le_add_of_nonneg_left zero_le) |>.trans' ?_
      exact le_of_eq (indicator_of_mem (show q ∈ G k from ⟨hkl,hku⟩) _).symm
  have hR₀ : (∫⁻ q, G₀.indicator F q ∂(T.prod volume)) =
      ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in smallGroup s b f Φ z₀ t,
        ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) := by
    rw [lintegral_prod _ ((hF.indicator hG₀).aemeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    have hSmall : MeasurableSet (smallGroup s b f Φ z₀ t) := by
      convert hG₀.preimage (measurable_const.prodMk measurable_id :
          Measurable fun z : Phase d => (t,z)) using 1
      ext z
      simp only [smallGroup,G₀,mem_ofPred_eq,mem_preimage,hreal t ht z]
    rw [← lintegral_indicator hSmall]
    refine lintegral_congr fun z => ?_
    have hZ : (t,z) ∈ G₀ ↔ z ∈ smallGroup s b f Φ z₀ t := by simp [G₀,smallGroup,hreal t ht z]
    by_cases hz : z ∈ smallGroup s b f Φ z₀ t
    · rw [indicator_of_mem hz, indicator_of_mem (hZ.2 hz)]
      dsimp only [F]
      rw [(he t (Ioo_subset_Icc_self ht) z).2]
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hZ.1 h))]
  have hR (k : ℕ) : (∫⁻ q, (G k).indicator F q ∂(T.prod volume)) =
      ∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in bigGroup s b f Φ z₀ t (2 ^ k),
        ENNReal.ofReal (f₀ z) * ENNReal.ofReal (sepNorm Φ z₀ t z ^ (-3 : ℝ)) := by
    rw [lintegral_prod _ ((hF.indicator (hG k)).aemeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    have hBig : MeasurableSet (bigGroup s b f Φ z₀ t (2 ^ k)) := by
      convert (hG k).preimage (measurable_const.prodMk measurable_id :
          Measurable fun z : Phase d => (t,z)) using 1
      ext z
      simp only [bigGroup,G,mem_ofPred_eq,mem_preimage,hreal t ht z]
    rw [← lintegral_indicator hBig]
    refine lintegral_congr fun z => ?_
    have hZ : (t,z) ∈ G k ↔ z ∈ bigGroup s b f Φ z₀ t (2 ^ k) := by simp [G,bigGroup,hreal t ht z]
    by_cases hz : z ∈ bigGroup s b f Φ z₀ t (2 ^ k)
    · rw [indicator_of_mem hz, indicator_of_mem (hZ.2 hz)]
      dsimp only [F]
      rw [(he t (Ioo_subset_Icc_self ht) z).2]
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hZ.1 h))]
  calc
    _ = ∫⁻ q, F q ∂(T.prod volume) := by
        rw [lintegral_prod _ hF.aemeasurable]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
        exact lintegral_congr fun z => by
          dsimp only [F]
          rw [(he t (Ioo_subset_Icc_self ht) z).2]
    _ ≤ ∫⁻ q, G₀.indicator F q + ∑ k ∈ I, (G k).indicator F q ∂(T.prod volume) :=
        lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_left (hF.indicator hG₀), lintegral_finsetSum _ (fun k _ => hF.indicator (hG k)), hR₀]
      simp_rw [hR]
      rfl

end KineticRiesz.Impl.LaneF.ContinuumUltra
