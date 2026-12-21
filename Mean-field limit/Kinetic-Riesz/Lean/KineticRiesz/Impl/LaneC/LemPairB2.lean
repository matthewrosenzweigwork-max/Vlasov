module

public import KineticRiesz.Impl.LaneC.PairFlow
public import KineticRiesz.Impl.LaneC.LemPairAux
public import KineticRiesz.Frozen.LaneC.Sec2.PairA
public import KineticRiesz.Frozen.LaneC.Sec2.PairB

/-!
# lem:pair, eq:B2 / eq:rows: the occupation estimate along one pair path (l.1336-1361, 1392-1405)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

theorem KR_zero {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (R : ℝ) :
    KR K χ R 0 = 0 := by
  unfold KR
  split_ifs
  · rw [smul_zero, hχ.2.2.2.1 0 (by simp), sub_self, zero_smul]
  · rfl

/-- eq:occupation with `p = 2` along one pair path: if `g u ≤ M 1_{|Y(u)| ≤ 2r}` then
`(∫ g)² ≤ 12 r M² ∫ 1_{|Y(u)| ≤ 2r} |W(u)|⁻¹ du` (l.1347-1361, 1395-1398). -/
theorem pair_occupation_sq {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t r : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8) (hr : 0 < r)
    (zz : Phase d × Phase d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) {M : ℝ≥0∞}
    (hgM : ∀ u ∈ Icc u₀ t, g u ≤ M * (closedBall (0 : Pos d) (2 * r)).indicator 1
      ((P zz u).1.1 - (P zz u).2.1)) :
    (∫⁻ u in Icc u₀ t, g u) ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) *
      ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * r)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-1 : ℝ) := by
  set Y : ℝ → Pos d := fun u => (P zz u).1.1 - (P zz u).2.1 with hYdef
  set W : ℝ → Pos d := fun u => (P zz u).1.2 - (P zz u).2.2 with hWdef
  obtain ⟨hY, hW⟩ := pairPath_relative hP zz
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hΛ : 0 ≤ (L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR) := by positivity
  have hG : ∀ y, ‖KR K χ R y‖ ≤ (LR : ℝ) * ‖y‖ := fun y => by
    have := hKR.dist_le_mul y 0
    rwa [KR_zero hχ, dist_zero_right, dist_zero_right] at this
  have hA : ∀ s ∈ Icc u₀ t, ‖vlasovForce K (f s) (P zz s).1.1 - vlasovForce K (f s) (P zz s).2.1 +
      ((N : ℝ) - 1)⁻¹ • (KR K χ R ((P zz s).1.1 - (P zz s).2.1) -
        KR K χ R ((P zz s).2.1 - (P zz s).1.1))‖ ≤
      ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * ‖Y s‖ := fun s hs =>
    rel_accel_le (hF s hs) hG hN _ _
  have hsm8 : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8 := hsmall
  set E : Set ℝ := {s | s ∈ Icc u₀ t ∧ ‖Y s‖ ≤ 2 * r} with hEdef
  have hYc : ContinuousOn Y (Icc u₀ t) := fun s hs => (hY s hs).continuousWithinAt
  have hEc : IsClosed E := by
    have := hYc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_closedBall (x := (0 : Pos d)) (ε := 2 * r))
    convert this using 1
    ext s; simp [hEdef, mem_closedBall, dist_zero_right]
  have hEm : MeasurableSet E := hEc.measurableSet
  set J : ℝ → ℝ≥0∞ := (Icc u₀ t).indicator g with hJdef
  have hJm : Measurable J := hg.indicator measurableSet_Icc
  have hsupp : ∀ u ∉ E, J u = 0 := by
    intro u hu
    by_cases hut : u ∈ Icc u₀ t
    · have hYu : ¬‖Y u‖ ≤ 2 * r := fun h => hu ⟨hut, h⟩
      have h0 : (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞) (Y u) = 0 :=
        indicator_of_notMem (by simpa [mem_closedBall, dist_zero_right] using hYu) _
      have := hgM u hut
      simp only [hJdef, indicator_of_mem hut]
      rw [hYdef] at h0
      simp only at h0
      rw [h0, mul_zero] at this
      exact le_antisymm this bot_le
    · simp [hJdef, indicator_of_notMem hut]
  set c : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (12 * r) * ‖W u‖ₑ ^ (-1 : ℝ) with hcdef
  have hc : ∀ u ∈ E, volume E ≤ c u := by
    intro u hu
    by_cases hW0 : W u = 0
    · have : ‖W u‖ₑ ^ (-1 : ℝ) = ⊤ := by
        rw [hW0, enorm_zero, ENNReal.zero_rpow_of_neg (by norm_num)]
      simp only [hcdef, this]
      rw [ENNReal.mul_top (by simp; linarith)]
      exact le_top
    · have hWp : 0 < ‖W u‖ := norm_pos_iff.2 hW0
      have hocc := (geo_occupation hΛ hY hW hA hsm8 hu.1 hu.2 hWp).2
      refine hocc.trans (le_of_eq ?_)
      simp only [hcdef]
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_pos hWp, ← ENNReal.ofReal_mul (by linarith),
        Real.rpow_neg_one, div_eq_mul_inv]
  have key := occupation_weighted hEm hJm hsupp (p := 2) (by norm_num) hc
  have hJint : ∫⁻ u, J u = ∫⁻ u in Icc u₀ t, g u := lintegral_indicator measurableSet_Icc _
  rw [hJint] at key
  refine key.trans ?_
  have hpt : ∀ u ∈ E, c u ^ ((2 : ℝ) - 1) * J u ^ (2 : ℝ) ≤
      M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ‖W u‖ₑ ^ (-1 : ℝ) := by
    intro u hu
    have hJu : J u ≤ M := by
      have := hgM u hu.1
      simp only [hJdef, indicator_of_mem hu.1]
      refine this.trans ?_
      calc M * (closedBall (0 : Pos d) (2 * r)).indicator 1 ((P zz u).1.1 - (P zz u).2.1)
          ≤ M * 1 := by
            gcongr
            exact indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_of_eq rfl)
        _ = M := mul_one M
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
    calc c u * J u ^ (2 : ℝ) ≤ c u * M ^ (2 : ℝ) := by gcongr
      _ = _ := by simp only [hcdef]; ring
  calc ∫⁻ u in E, c u ^ ((2 : ℝ) - 1) * J u ^ (2 : ℝ)
      ≤ ∫⁻ u in E, M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ‖W u‖ₑ ^ (-1 : ℝ) :=
        setLIntegral_mono' hEm hpt
    _ = M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) * ∫⁻ u in E, ‖W u‖ₑ ^ (-1 : ℝ) := by
        have hWc : ContinuousOn W (Icc u₀ t) := fun s hs => (hW s hs).continuousWithinAt
        have hWm : AEMeasurable (fun u => ‖W u‖ₑ ^ (-1 : ℝ)) (volume.restrict E) :=
          ((hWc.mono (fun s hs => hs.1)).aemeasurable hEm).enorm.pow_const _
        rw [lintegral_const_mul'' _ hWm]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        rw [← lintegral_indicator hEm, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ E
        · rw [indicator_of_mem hu, indicator_of_mem hu.1, indicator_of_mem (by
            simpa [mem_closedBall, dist_zero_right] using hu.2), Pi.one_apply, one_mul]
        · rw [indicator_of_notMem hu]; exact bot_le

/-- eq:occupation (`p = 2`) for the step function `M 1_{|Y(u)| ≤ 2r}` on `[u₀,t]`. -/
theorem pair_lintegral_sq {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t r : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8) (hr : 0 < r)
    (zz : Phase d × Phase d) (M : ℝ≥0∞) :
    (∫⁻ u in Icc u₀ t, M * (closedBall (0 : Pos d) (2 * r)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1)) ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ENNReal.ofReal (12 * r) *
      ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * r)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-1 : ℝ) := by
  obtain ⟨hY, -⟩ := pairPath_relative hP zz
  have hYc : ContinuousOn (fun u => (P zz u).1.1 - (P zz u).2.1) (Icc u₀ t) :=
    fun s hs => (hY s hs).continuousWithinAt
  set E : Set ℝ := {s | s ∈ Icc u₀ t ∧ ‖(P zz s).1.1 - (P zz s).2.1‖ ≤ 2 * r} with hEdef
  have hEc : IsClosed E := by
    have := hYc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_closedBall (x := (0 : Pos d)) (ε := 2 * r))
    convert this using 1
    ext s; simp [hEdef, mem_closedBall, dist_zero_right]
  have hind : ∀ u ∈ Icc u₀ t, E.indicator (fun _ => M) u =
      M * (closedBall (0 : Pos d) (2 * r)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) := by
    intro u hu
    by_cases h : ‖(P zz u).1.1 - (P zz u).2.1‖ ≤ 2 * r
    · rw [indicator_of_mem (show u ∈ E from ⟨hu, h⟩), indicator_of_mem
        (by simpa [mem_closedBall, dist_zero_right] using h), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (fun hE => h hE.2), indicator_of_notMem
        (by simpa [mem_closedBall, dist_zero_right] using h), mul_zero]
  have heq : ∫⁻ u in Icc u₀ t, M * (closedBall (0 : Pos d) (2 * r)).indicator 1
      ((P zz u).1.1 - (P zz u).2.1) = ∫⁻ u in Icc u₀ t, E.indicator (fun _ => M) u :=
    setLIntegral_congr_fun measurableSet_Icc (fun u hu => (hind u hu).symm)
  rw [heq]
  exact pair_occupation_sq hχ hP hF hKR hN hsmall hr zz
    (measurable_const.indicator hEc.measurableSet) (fun u hu => le_of_eq (hind u hu))

/-- `|B_t| ≤ ∫ |G_u|` and `h|A_t| ≤ ∫ |G_u|` on a window `t - u₀ ≤ h` (eq:BA). -/
theorem pairB_pairA_enorm_le {K : Pos d → Pos d} {χ : Pos d → ℝ} (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (r b lam h u₀ t : ℝ) (cutoff : Bool)
    (P : Phase d × Phase d → ℝ → Phase d × Phase d) (zz : Phase d × Phase d)
    (hh : 0 < h) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h) :
    ‖pairB K χ ψ f a r b lam h u₀ t cutoff P zz‖ₑ ≤
        ∫⁻ u in Icc u₀ t, ‖pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2‖ₑ ∧
      ENNReal.ofReal h * ‖pairA K χ ψ f a r b lam h u₀ t cutoff P zz‖ₑ ≤
        ∫⁻ u in Icc u₀ t, ‖pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2‖ₑ := by
  set G : ℝ → ℝ := fun u => pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2
  have hIoc : ∫⁻ u in Ioc u₀ t, ‖G u‖ₑ ≤ ∫⁻ u in Icc u₀ t, ‖G u‖ₑ :=
    lintegral_mono_set Ioc_subset_Icc_self
  constructor
  · unfold pairB
    rw [intervalIntegral.integral_of_le hut]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ hIoc)
    refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
    rw [enorm_mul]
    have hw : ‖1 - (t - u) / h‖ₑ ≤ 1 := by
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_one, Real.norm_eq_abs, abs_le]
      have h1 : 0 ≤ (t - u) / h := div_nonneg (by linarith [hu.2]) hh.le
      have h2 : (t - u) / h ≤ 1 := (div_le_one hh).2 (by linarith [hu.1])
      constructor <;> linarith
    calc ‖1 - (t - u) / h‖ₑ * ‖G u‖ₑ ≤ 1 * ‖G u‖ₑ := by gcongr
      _ = ‖G u‖ₑ := one_mul _
  · unfold pairA
    rw [enorm_mul, ← mul_assoc, intervalIntegral.integral_of_le hut]
    have hc : ENNReal.ofReal h * ‖h⁻¹‖ₑ = 1 := by
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hh.le, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hh), mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one]
    rw [hc, one_mul]
    exact (enorm_integral_le_lintegral_enorm _).trans hIoc

/-- The pair path is Lipschitz in its endpoint (Gronwall on the pair field). -/
theorem pairPath_lip {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hF : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hP : IsPairPath K χ f N R u₀ t P)
    {u : ℝ} (hu : u ∈ Icc u₀ t) :
    LipschitzWith ⟨Real.exp (max 1 ((L : ℝ) + 2 * LR) * (t - u₀)), (Real.exp_pos _).le⟩
      (fun zz => P zz u) := by
  refine LipschitzWith.of_dist_le_mul fun zz zz' => ?_
  have key := dist_le_backward_ODE (v := pairField K χ f N R) (K := max 1 (L + 2 * LR))
    (εf := 0) (εg := 0) (δ := dist zz zz')
    (fun u hu => pairField_lip (hF u hu) hKR hN) (isPairPath_hasDeriv_pairField hP zz)
    (fun _ _ => by rw [dist_self]) (isPairPath_hasDeriv_pairField hP zz')
    (fun _ _ => by rw [dist_self]) (by rw [(hP zz).1, (hP zz').1]) u hu
  rw [add_zero, gronwallBound_ε0] at key
  refine key.trans ?_
  show _ ≤ Real.exp (max 1 ((L : ℝ) + 2 * LR) * (t - u₀)) * dist zz zz'
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) dist_nonneg
  have hc : ((max 1 (L + 2 * LR) : ℝ≥0) : ℝ) = max 1 ((L : ℝ) + 2 * LR) := by
    rw [NNReal.coe_max]; push_cast; rfl
  rw [hc]
  exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) (by positivity)

theorem pairPath_continuousOn {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hF : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hP : IsPairPath K χ f N R u₀ t P) :
    ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t) :=
  continuousOn_prod_of_continuousOn_lipschitzOnWith _ _
    (fun zz _ => fun u hu => ((hP zz).2 u hu).continuousWithinAt)
    (fun u hu => (pairPath_lip hF hKR hN hP hu).lipschitzOnWith)

/-- Tonelli in `(u, z)` for one free endpoint `z ↦ e z` (l.1399-1403). -/
theorem tonelli_endpoint {P : Phase d × Phase d → ℝ → Phase d × Phase d} {u₀ t : ℝ}
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t))
    {e : Phase d → Phase d × Phase d} (he : Continuous e) {wt : Phase d → ℝ}
    (hwt : Measurable wt) {r b' : ℝ} {Bnd : ℝ≥0∞}
    (hB : ∀ u ∈ Icc u₀ t, ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
        ((P (e z) u).1.1 - (P (e z) u).2.1) * ‖(P (e z) u).1.2 - (P (e z) u).2.2‖ₑ ^ (-b') *
        ENNReal.ofReal (wt z) ≤ Bnd) :
    ∫⁻ z, (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * r)).indicator 1
        ((P (e z) u).1.1 - (P (e z) u).2.1) * ‖(P (e z) u).1.2 - (P (e z) u).2.2‖ₑ ^ (-b')) *
        ENNReal.ofReal (wt z) ≤ ENNReal.ofReal (t - u₀) * Bnd := by
  set g : ℝ → Phase d → ℝ≥0∞ := fun u z => (closedBall (0 : Pos d) (2 * r)).indicator 1
    ((P (e z) u).1.1 - (P (e z) u).2.1) * ‖(P (e z) u).1.2 - (P (e z) u).2.2‖ₑ ^ (-b') *
    ENNReal.ofReal (wt z) with hg
  have hμ : (volume.restrict (Icc u₀ t)).prod (volume : Measure (Phase d)) =
      ((volume : Measure ℝ).prod (volume : Measure (Phase d))).restrict (Icc u₀ t ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hQc : ContinuousOn (fun q : ℝ × Phase d => P (e q.2) q.1) (Icc u₀ t ×ˢ univ) :=
    hPc.comp ((he.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun q hq => ⟨mem_univ _, hq.1⟩)
  have hQ : AEMeasurable (fun q : ℝ × Phase d => P (e q.2) q.1)
      ((volume.restrict (Icc u₀ t)).prod (volume : Measure (Phase d))) := by
    rw [hμ]; exact hQc.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hX : Measurable fun p : Phase d × Phase d => p.1.1 - p.2.1 := by fun_prop
  have hV : Measurable fun p : Phase d × Phase d => p.1.2 - p.2.2 := by fun_prop
  have hmeas : AEMeasurable (Function.uncurry g)
      ((volume.restrict (Icc u₀ t)).prod (volume : Measure (Phase d))) :=
    (((measurable_one.indicator measurableSet_closedBall).comp_aemeasurable
      (hX.comp_aemeasurable hQ)).mul
      ((hV.comp_aemeasurable hQ).enorm.pow_const _)).mul
      (hwt.comp measurable_snd).ennreal_ofReal.aemeasurable
  calc ∫⁻ z, (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * r)).indicator 1
          ((P (e z) u).1.1 - (P (e z) u).2.1) * ‖(P (e z) u).1.2 - (P (e z) u).2.2‖ₑ ^ (-b')) *
          ENNReal.ofReal (wt z)
      = ∫⁻ z, ∫⁻ u in Icc u₀ t, g u z := by
        refine lintegral_congr fun z => ?_
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ u in Icc u₀ t, ∫⁻ z, g u z := (lintegral_lintegral_swap hmeas).symm
    _ ≤ ∫⁻ u in Icc u₀ t, Bnd := setLIntegral_mono' measurableSet_Icc hB
    _ = ENNReal.ofReal (t - u₀) * Bnd := by
        rw [setLIntegral_const, Real.volume_Icc, mul_comm]

end KineticRiesz.Impl.LaneC.LemPairAux
