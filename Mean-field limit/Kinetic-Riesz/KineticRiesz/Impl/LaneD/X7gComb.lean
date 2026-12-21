module

public import KineticRiesz.Impl.LaneD.X7gField
public import KineticRiesz.Impl.LaneD.X7gCut
public import KineticRiesz.Impl.LaneD.X7gSym
public import KineticRiesz.Impl.LaneD.X7gPush

/-!
# X7g node GP.3, step (c5): the energy defect rate (source l.8776-8789)

Along a smooth solution on `[0,b]` with flow `Φ = (X, V)` (κ = 1), compactly supported `f₀`, `0 < s`,
`s + 1 < d`: the time integrand of the kinetic energy (`X7gKin`) plus that of the cut-off pair energy
(`X7gPair` with `k_ε = ψ_ε g_s`) is bounded by `C ∫_{|y| ≤ 2ε} |y|^{-1-s}`, uniformly in time. Route: the field in
initial coordinates (`X7gField`), symmetrisation (`X7gSym`), the pointwise kernel error (`X7gCut`) and the
transported-data bound (`X7gPush`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- **GP.3c5 (the energy defect rate).** The time integrands of `X7gKin` and of `X7gPair` (with the cut kernel
`k_ε = ψ_ε g_s`) add up to at most `C ∫_{|y| ≤ 2ε} |y|^{-1-s} dy`, uniformly in `u ∈ [0,b]` (l.8783-8789). -/
theorem deriv_sum_bound {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u ∈ Icc (0 : ℝ) b,
      |(∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (f u) (Φ u z).1) * f₀ z) +
        ∫ q : Phase d × Phase d,
          fderiv ℝ (fun y => LaneE.SingIBP.cutε ε y • rieszPotential s y) ((Φ u q.1).1 - (Φ u q.2).1)
            ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2)| ≤
        C * (∫⁻ y in closedBall (0 : Pos d) (2 * ε), ENNReal.ofReal (‖y‖ ^ (-(s + 1)))).toReal := by
  have hd : 1 ≤ d := LaneE.SingIBP.one_le_d_of hs0.le hsd
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  have hf0i : Integrable f₀ := hf0c.integrable_of_hasCompactSupport hc₀
  obtain ⟨R0, hR0⟩ : ∃ R : ℝ, ∀ p ∈ Icc (0 : ℝ) b ×ˢ tsupport f₀, ‖Y p.1 p.2‖ ≤ R :=
    (isCompact_Icc.prod hc₀).exists_bound_of_continuousOn hYc.continuousOn
  set R : ℝ := max R0 0 with hRdef
  have hR : ∀ u ∈ Icc (0 : ℝ) b, ∀ z ∈ tsupport f₀, ‖Y u z‖ ≤ R := fun u hu z hz =>
    (hR0 (u, z) ⟨hu, hz⟩).trans (le_max_left _ _)
  obtain ⟨Cp, hCp0, hpush⟩ := lintegral_flow_le hs hb hf hΦ hc₀
  obtain ⟨Ck, hCk0, hcut⟩ := cut_kernel_err (d := d) hs0
  have hKm : Measurable (rieszForce (d := d) s) := by
    unfold rieszForce
    exact ((measurable_norm.pow_const _).inv).smul measurable_id
  refine ⟨2 * (∫ z, |f₀ z|) * R * Ck * Cp, by
    have : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun z => abs_nonneg _
    have : 0 ≤ R := le_max_right _ _
    positivity, fun ε hε u hu => ?_⟩
  set k : Pos d → ℝ := fun y => LaneE.SingIBP.cutε ε y • rieszPotential s y with hkdef
  have hk : ContDiff ℝ 1 k :=
    LaneE.SingIBP.contDiff_cut_smul (LaneE.SingIBP.contDiffOn_rieszPotential s) hε
  have hkd : Differentiable ℝ k := hk.differentiable one_ne_zero
  have hkc : Continuous (fderiv ℝ k) := hk.continuous_fderiv one_ne_zero
  have hkeven : ∀ y, k (-y) = k y := fun y => cutKernel_even ε s y
  have hk0 : fderiv ℝ k 0 = 0 := by
    have h : k =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [ball_mem_nhds (0 : Pos d) hε] with z hz
      rw [mem_ball_zero_iff] at hz
      simp [hkdef, LaneE.SingIBP.cutε_eq_zero hε hz.le]
    rw [h.fderiv_eq]; simp
  -- the flow at time `u`
  have hΦu : Φ u = Y u := funext (hΦY u hu)
  have hYu : Continuous (Y u) := hYc.comp (continuous_const.prodMk continuous_id)
  set X : Phase d → Pos d := fun z => (Y u z).1 with hXdef
  set V : Phase d → Pos d := fun z => (Y u z).2 with hVdef
  have hXc : Continuous X := hYu.fst
  have hVc : Continuous V := hYu.snd
  have hXR : ∀ z ∈ tsupport f₀, ‖X z‖ ≤ R := fun z hz => (norm_fst_le _).trans (hR u hu z hz)
  have hVR : ∀ z ∈ tsupport f₀, ‖V z‖ ≤ R := fun z hz => (norm_snd_le _).trans (hR u hu z hz)
  have hpushu : ∀ x : Pos d, ∀ h : Pos d → ℝ≥0∞, Measurable h →
      ∫⁻ z, ENNReal.ofReal |f₀ z| * h (x - X z) ≤ ENNReal.ofReal Cp * ∫⁻ y, h y := fun x h hh => by
    have := hpush u hu x h hh
    simpa only [hΦu] using this
  -- the field along the flow
  have hE : ∀ z, rieszFieldSmooth s (f u) (X z) = ∫ z', f₀ z' • rieszForce s (X z - X z') := fun z => by
    have := field_lagrange hs0 hsd hb hf hΦ hc₀ hu (X z)
    simpa only [hΦu] using this
  -- integrability of the singular inner integrand
  have hI1 : ∀ x : Pos d, Integrable fun z' => f₀ z' • rieszForce s (x - X z') := fun x => by
    refine ⟨hf0c.aestronglyMeasurable.smul
      (hKm.comp (measurable_const.sub hXc.measurable)).aestronglyMeasurable, ?_⟩
    set B : Set (Pos d) := closedBall 0 (‖x‖ + R) with hBdef
    set h : Pos d → ℝ≥0∞ := B.indicator fun y => ‖rieszForce s y‖ₑ with hhdef
    have hh : Measurable h := (hKm.enorm).indicator measurableSet_closedBall
    have hfin : ∫⁻ y, h y < ⊤ := by
      rw [hhdef, lintegral_indicator measurableSet_closedBall]
      exact ((LaneA.locallyIntegrable_rieszForce hd hs0.le hsd).integrableOn_isCompact
        (isCompact_closedBall 0 _)).2
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := Cp)) hfin)
    refine le_trans (lintegral_mono fun z' => ?_) (hpushu x h hh)
    by_cases hz' : f₀ z' = 0
    · simp [hz']
    · have hmem : x - X z' ∈ B := by
        rw [hBdef, mem_closedBall_zero_iff]
        exact (norm_sub_le _ _).trans (by linarith [hXR z' (subset_tsupport _ hz')])
      rw [hhdef, indicator_of_mem hmem, enorm_smul, Real.enorm_eq_ofReal_abs]
  -- pointwise identity for the inner integral
  set ρ : Phase d → Phase d → ℝ := fun z z' =>
    inner ℝ (rieszForce s (X z - X z')) (V z) + fderiv ℝ k (X z - X z') (V z) with hρdef
  have hI2 : ∀ z, Integrable fun z' => fderiv ℝ k (X z - X z') (V z) * f₀ z' := fun z =>
    ((hkc.comp (continuous_const.sub hXc)).clm_apply continuous_const |>.mul hf0c).integrable_of_hasCompactSupport
      hc₀.mul_left
  have hI1' : ∀ z, Integrable fun z' => f₀ z' * inner ℝ (rieszForce s (X z - X z')) (V z) := by
    intro z
    have h1 := Integrable.inner_const (𝕜 := ℝ) (hI1 (X z)) (V z)
    simp only [real_inner_smul_left] at h1
    exact h1
  have hpt : ∀ z, inner ℝ (V z) (rieszFieldSmooth s (f u) (X z)) =
      (∫ z', f₀ z' * ρ z z') - ∫ z', fderiv ℝ k (X z - X z') (V z) * f₀ z' := fun z => by
    rw [hE z, ← integral_inner (hI1 (X z)) (V z)]
    have hsplit : ∀ z', f₀ z' * ρ z z' =
        f₀ z' * inner ℝ (rieszForce s (X z - X z')) (V z) + fderiv ℝ k (X z - X z') (V z) * f₀ z' :=
      fun z' => by simp only [hρdef]; ring
    simp_rw [hsplit]
    rw [integral_add (hI1' z) (hI2 z), add_sub_cancel_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp only [inner_smul_right, real_inner_comm]
  -- the pair term, symmetrised and iterated
  have hzero : ∀ q : Phase d × Phase d, q ∉ tsupport f₀ ×ˢ tsupport f₀ → f₀ q.1 * f₀ q.2 = 0 :=
    fun q hq' => by
      rcases not_and_or.1 hq' with h | h
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  have hPint : Integrable fun q : Phase d × Phase d =>
      fderiv ℝ k (X q.1 - X q.2) (V q.1) * (f₀ q.1 * f₀ q.2) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hkc.comp ((hXc.comp continuous_fst).sub (hXc.comp continuous_snd))).clm_apply
        (hVc.comp continuous_fst)).mul ((hf0c.comp continuous_fst).mul (hf0c.comp continuous_snd))
    · refine HasCompactSupport.intro (hc₀.prod hc₀) fun q hq => ?_
      rw [hzero q hq, mul_zero]
  have hIp : ∫ q : Phase d × Phase d,
      fderiv ℝ k ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2) =
      ∫ z, 2 * (∫ z', fderiv ℝ k (X z - X z') (V z) * f₀ z') * f₀ z := by
    rw [hΦu]
    rw [pair_sym hkeven hkd hPint]
    have hP2 := hPint
    rw [Measure.volume_eq_prod] at hP2 ⊢
    rw [integral_prod _ hP2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [mul_assoc (2 : ℝ), ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp only; ring
  have hint_k : Integrable fun z => 2 * inner ℝ (V z) (rieszFieldSmooth s (f u) (X z)) * f₀ z := by
    have hFc : Continuous (rieszFieldSmooth s (f u)) :=
      (LaneD.FieldPackage.contDiff_rieszFieldSmooth hs
        (fun i : Icc (0 : ℝ) b => LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth)
        (fun k L => by
          obtain ⟨C, hC⟩ := hf'.decay k L
          exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩) ⟨u, hu⟩).continuous
    exact ((continuous_const.mul (hVc.inner (hFc.comp hXc))).mul hf0c).integrable_of_hasCompactSupport
      hc₀.mul_left
  have hint_p : Integrable fun z => 2 * (∫ z', fderiv ℝ k (X z - X z') (V z) * f₀ z') * f₀ z := by
    have h := hPint
    rw [Measure.volume_eq_prod] at h
    refine (h.integral_prod_left.const_mul 2).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [mul_assoc (2 : ℝ), ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp only; ring
  have hsum : (∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (f u) (Φ u z).1) * f₀ z) +
      ∫ q : Phase d × Phase d,
        fderiv ℝ k ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2) =
      ∫ z, 2 * (∫ z', f₀ z' * ρ z z') * f₀ z := by
    rw [hIp, hΦu, ← integral_add hint_k hint_p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [hpt z]; ring
  rw [hsum]
  -- the bound
  set I : ℝ≥0∞ := ∫⁻ y in closedBall (0 : Pos d) (2 * ε), ENNReal.ofReal (‖y‖ ^ (-(s + 1))) with hIdef
  set h2 : Pos d → ℝ≥0∞ := (closedBall (0 : Pos d) (2 * ε)).indicator
    (fun y => ENNReal.ofReal (‖y‖ ^ (-(s + 1)))) with hh2
  have hh2m : Measurable h2 :=
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).indicator measurableSet_closedBall
  have hIfin : I ≠ ⊤ := by
    have hi : IntegrableOn (rieszForce (d := d) s) (closedBall 0 (2 * ε)) :=
      (LaneA.locallyIntegrable_rieszForce hd hs0.le hsd).integrableOn_isCompact (isCompact_closedBall 0 _)
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) hi.2)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (LaneE.SingIBP.ae_ne_zero hd)] with y hy
    rw [← ofReal_norm, norm_rieszForce_eq hy]
  have hh2I : ∫⁻ y, h2 y = I := by rw [hh2, lintegral_indicator measurableSet_closedBall]
  have hρb : ∀ z z', ‖f₀ z' * ρ z z'‖ ≤ Ck * ‖V z‖ * (|f₀ z'| *
      (closedBall (0 : Pos d) (2 * ε)).indicator (fun y => ‖y‖ ^ (-(s + 1))) (X z - X z')) := fun z z' => by
    have hind0 : 0 ≤ (closedBall (0 : Pos d) (2 * ε)).indicator (fun y => ‖y‖ ^ (-(s + 1))) (X z - X z') :=
      indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) _
    by_cases hy : X z - X z' = 0
    · have : ρ z z' = 0 := by
        simp only [hρdef, hy, hk0, zero_apply, add_zero]
        simp [rieszForce]
      rw [this, mul_zero, norm_zero]
      positivity
    · have hc := hcut ε hε (X z - X z') hy (V z)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have : |ρ z z'| ≤ Ck * (closedBall (0 : Pos d) (2 * ε)).indicator (fun y => ‖y‖ ^ (-(s + 1)))
          (X z - X z') * ‖V z‖ := by
        simp only [hρdef]; rw [add_comm]; exact hc
      calc |f₀ z'| * |ρ z z'| ≤ |f₀ z'| * (Ck * (closedBall (0 : Pos d) (2 * ε)).indicator
            (fun y => ‖y‖ ^ (-(s + 1))) (X z - X z') * ‖V z‖) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
  have hinner : ∀ z ∈ tsupport f₀, |∫ z', f₀ z' * ρ z z'| ≤ R * Ck * Cp * I.toReal := fun z hz => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have hle : ∫⁻ z', ENNReal.ofReal ‖f₀ z' * ρ z z'‖ ≤
        ENNReal.ofReal (Ck * ‖V z‖) * (ENNReal.ofReal Cp * I) := by
      calc ∫⁻ z', ENNReal.ofReal ‖f₀ z' * ρ z z'‖
          ≤ ∫⁻ z', ENNReal.ofReal (Ck * ‖V z‖) * (ENNReal.ofReal |f₀ z'| * h2 (X z - X z')) := by
            refine lintegral_mono fun z' => ?_
            refine (ENNReal.ofReal_le_ofReal (hρb z z')).trans ?_
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _), hh2]
            gcongr
            by_cases hm : X z - X z' ∈ closedBall (0 : Pos d) (2 * ε)
            · rw [indicator_of_mem hm, indicator_of_mem hm]
            · rw [indicator_of_notMem hm, indicator_of_notMem hm, ENNReal.ofReal_zero]
        _ = ENNReal.ofReal (Ck * ‖V z‖) * ∫⁻ z', ENNReal.ofReal |f₀ z'| * h2 (X z - X z') :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Ck * ‖V z‖) * (ENNReal.ofReal Cp * I) := by
            gcongr
            rw [← hh2I]
            exact hpushu (X z) h2 hh2m
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin)) hle).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hCp0]
    have hVz := hVR z hz
    have hI0 : 0 ≤ I.toReal := ENNReal.toReal_nonneg
    calc Ck * ‖V z‖ * (Cp * I.toReal) ≤ Ck * R * (Cp * I.toReal) := by gcongr
      _ = R * Ck * Cp * I.toReal := by ring
  have hRHS0 : 0 ≤ R * Ck * Cp * I.toReal := by
    have : 0 ≤ R := le_max_right _ _
    have : 0 ≤ I.toReal := ENNReal.toReal_nonneg
    positivity
  rw [← Real.norm_eq_abs]
  calc ‖∫ z, 2 * (∫ z', f₀ z' * ρ z z') * f₀ z‖
      ≤ ∫ z, 2 * (R * Ck * Cp * I.toReal) * |f₀ z| := by
        refine norm_integral_le_of_norm_le (hf0i.abs.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ tsupport f₀
        · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
          gcongr
          exact hinner z hz
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero, abs_zero, mul_zero]
    _ = 2 * (∫ z, |f₀ z|) * R * Ck * Cp * I.toReal := by
        rw [integral_const_mul]; ring

end KineticRiesz.Impl.LaneD.X7g
