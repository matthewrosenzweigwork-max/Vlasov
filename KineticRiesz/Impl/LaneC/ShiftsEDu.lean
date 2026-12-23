module

public import KineticRiesz.Impl.LaneC.ShiftsEDDer
public import KineticRiesz.Impl.LaneC.LemFieldderVelJacU

/-!
# S4 (eq:ED, l.2009-2012), E3: the `u`-derivative of `E_i^{ij}(u)`

`E(u) = -∫_u^t P_{u,w}(z_i(w)) B(w) dw` with `P_{u,w} = ∂_vX_{u,w}`. "In differentiating eq:pos in `u`
the boundary term vanishes because `P_{u,u} = 0`" (l.2009): here this is the bound
`|P_{u',w}| ≤ C_q |u' - w|`, which makes `∫_{u'}^u P_{u',w} B(w) dw = O(|u'-u|²)`. The interior term
is differentiated with `∂_u P_{u,w} = ∂_vV_{u,w}` (lane C's `flowAt_velJac_hasDerivWithinAt`), uniformly in
`w` by uniform continuity on `[0,T]²` and the mean value inequality. So
`E'(u) = -∫_u^t ∂_vV_{u,w}(z_i(w)) B(w) dw` within `[0,T]`, and the same formula gives the
`derivWithin` on `[t₀, t]` (also when `t₀ = t`, where both sides vanish).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal Interval

section Lower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Leibniz rule with a moving lower limit**, for `u ↦ -∫_u^t P(u,w) b(w) dw` with
`|P(u,w)| ≤ C_q |u - w|` (no boundary term) and `∂_u P = Q` jointly continuous. -/
theorem hasDerivWithinAt_integral_lower {T : ℝ} (hT : 0 ≤ T) {P Q : ℝ → ℝ → (V →L[ℝ] V)}
    {b : ℝ → V} {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hP : ∀ w' ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun u => P u w') (Q u w') (Icc 0 T) u)
    (hQc : ContinuousOn (fun q : ℝ × ℝ => Q q.1 q.2) (Icc 0 T ×ˢ Icc 0 T))
    (hPc : ∀ u ∈ Icc 0 T, ContinuousOn (fun w' => P u w') (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T))
    (hPb : ∀ u ∈ Icc 0 T, ∀ w' ∈ Icc 0 T, ‖P u w'‖ ≤ Cq * |u - w'|)
    {t u : ℝ} (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    HasDerivWithinAt (fun u' => -∫ w' in u'..t, P u' w' (b w'))
      (-∫ w' in u..t, Q u w' (b w')) (Icc 0 T) u := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hqc : ContinuousOn (fun q : ℝ × ℝ => Q q.1 q.2 (b q.2)) (Icc 0 T ×ˢ Icc 0 T) :=
    hQc.clm_apply (hb.comp continuousOn_snd fun q hq => hq.2)
  have hcpt : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hT1 : 0 < T + 1 := by linarith
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1
    (hcpt.uniformContinuousOn_of_continuous hqc) (c / (2 * (T + 1))) (by positivity)
  obtain ⟨Mb0, hMb0⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  have hMb : ∀ w' ∈ Icc 0 T, ‖b w'‖ ≤ max Mb0 0 := fun w' hw' =>
    (hMb0 w' hw').trans (le_max_left _ _)
  have hMb0' : 0 ≤ max Mb0 0 := le_max_right _ _
  set Mb := max Mb0 0 with hMbd
  have hρ : 0 < min η (c / (2 * (Cq * Mb + 1))) := lt_min hη (by positivity)
  have hcont : ∀ a ∈ Icc 0 T, ContinuousOn (fun w' => P a w' (b w')) (Icc 0 T) := fun a ha =>
    (hPc a ha).clm_apply hb
  have hQu : ContinuousOn (fun w' => Q u w' (b w')) (Icc 0 T) :=
    hqc.comp (continuousOn_const.prodMk continuousOn_id) fun w' hw' => ⟨hu, hw'⟩
  have hci : ∀ {g : ℝ → V}, ContinuousOn g (Icc 0 T) → ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      IntervalIntegrable g volume x y := fun hg x hx y hy =>
    (hg.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds u hρ)]
    with u' hu' hball
  rw [Metric.mem_ball, Real.dist_eq] at hball
  have hρη : |u' - u| < η := hball.trans_le (min_le_left _ _)
  have hρc : |u' - u| ≤ c / (2 * (Cq * Mb + 1)) := hball.le.trans (min_le_right _ _)
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hci (hcont u' hu') u' hu' u hu)
    (hci (hcont u' hu') u hu t ht)
  have e2 : ∫ w' in u..t, (P u' w' (b w') - P u w' (b w') - (u' - u) • Q u w' (b w')) =
      (∫ w' in u..t, P u' w' (b w')) - (∫ w' in u..t, P u w' (b w')) -
        (u' - u) • ∫ w' in u..t, Q u w' (b w') := by
    rw [intervalIntegral.integral_sub (f := fun w' => P u' w' (b w') - P u w' (b w'))
      (g := fun w' => (u' - u) • Q u w' (b w'))
      (hci ((hcont u' hu').sub (hcont u hu)) u hu t ht)
      (hci (continuousOn_const.smul hQu) u hu t ht),
      intervalIntegral.integral_sub (f := fun w' => P u' w' (b w')) (g := fun w' => P u w' (b w'))
        (hci (hcont u' hu') u hu t ht) (hci (hcont u hu) u hu t ht),
      intervalIntegral.integral_smul]
  have key : (-∫ w' in u'..t, P u' w' (b w')) - (-∫ w' in u..t, P u w' (b w')) -
      (u' - u) • (-∫ w' in u..t, Q u w' (b w')) =
      -(∫ w' in u'..u, P u' w' (b w')) -
        ∫ w' in u..t, (P u' w' (b w') - P u w' (b w') - (u' - u) • Q u w' (b w')) := by
    rw [e2, ← e1, smul_neg]; abel
  rw [key, Real.norm_eq_abs (u' - u)]
  -- the boundary piece
  have b1 : ‖∫ w' in u'..u, P u' w' (b w')‖ ≤ (Cq * |u' - u| * Mb) * |u - u'| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun w' hw' => ?_
    have hw'' := uIoc_subset_uIcc hw'
    have hwT : w' ∈ Icc 0 T := uIcc_subset_Icc hu' hu hw''
    have hd : |u' - w'| ≤ |u' - u| := by
      rw [abs_sub_comm u' w', abs_sub_comm u' u]; exact abs_sub_left_of_mem_uIcc hw''
    refine ((P u' w').le_opNorm _).trans ?_
    exact mul_le_mul ((hPb u' hu' w' hwT).trans (mul_le_mul_of_nonneg_left hd hCq)) (hMb w' hwT)
      (norm_nonneg _) (by positivity)
  -- the interior piece (mean value inequality in `u`, uniformly in `w`)
  have b2 : ‖∫ w' in u..t, (P u' w' (b w') - P u w' (b w') - (u' - u) • Q u w' (b w'))‖ ≤
      (c / (2 * (T + 1)) * |u' - u|) * |t - u| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun w' hw' => ?_
    have hwT : w' ∈ Icc 0 T := uIcc_subset_Icc hu ht (uIoc_subset_uIcc hw')
    have hφ : ∀ r ∈ uIcc u u', HasDerivWithinAt (fun r => P r w' (b w') - r • Q u w' (b w'))
        (Q r w' (b w') - Q u w' (b w')) (uIcc u u') r := by
      intro r hr
      have hrT : r ∈ Icc 0 T := uIcc_subset_Icc hu hu' hr
      have h1 := ((hP w' hwT r hrT).mono (uIcc_subset_Icc hu hu')).clm_apply
        (hasDerivWithinAt_const r (uIcc u u') (b w'))
      have h2 := (hasDerivWithinAt_id r (uIcc u u')).smul_const (Q u w' (b w'))
      have h3 := h1.sub h2
      simp only [map_zero, add_zero, one_smul] at h3
      exact h3
    have hbd : ∀ r ∈ uIcc u u', ‖Q r w' (b w') - Q u w' (b w')‖ ≤ c / (2 * (T + 1)) := by
      intro r hr
      have hrT : r ∈ Icc 0 T := uIcc_subset_Icc hu hu' hr
      have hd : dist ((r, w') : ℝ × ℝ) (u, w') < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hr).trans_lt hρη
      have := hηu (r, w') ⟨hrT, hwT⟩ (u, w') ⟨hu, hwT⟩ hd
      rw [dist_eq_norm] at this
      exact this.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbd (convex_uIcc u u')
      left_mem_uIcc right_mem_uIcc
    have e3 : (P u' w' (b w') - u' • Q u w' (b w')) - (P u w' (b w') - u • Q u w' (b w')) =
        P u' w' (b w') - P u w' (b w') - (u' - u) • Q u w' (b w') := by
      rw [sub_smul]; abel
    rw [← e3, ← Real.norm_eq_abs]
    exact hmv
  have hA : (Cq * Mb + 1) * |u' - u| ≤ c / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Cq * Mb + 1))).1 hρc
    linarith
  have htu : |t - u| ≤ T + 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  have hB : c / (2 * (T + 1)) * |t - u| ≤ c / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hn := abs_nonneg (u' - u)
  have k1 : Cq * |u' - u| * Mb * |u - u'| ≤ c / 2 * |u' - u| := by
    rw [abs_sub_comm u u']
    have : Cq * Mb * |u' - u| ≤ c / 2 := by nlinarith [mul_nonneg hCq hMb0']
    nlinarith
  have k2 : c / (2 * (T + 1)) * |u' - u| * |t - u| ≤ c / 2 * |u' - u| := by
    nlinarith
  calc ‖-(∫ w' in u'..u, P u' w' (b w')) -
        ∫ w' in u..t, (P u' w' (b w') - P u w' (b w') - (u' - u) • Q u w' (b w'))‖
      ≤ ‖∫ w' in u'..u, P u' w' (b w')‖ +
        ‖∫ w' in u..t, (P u' w' (b w') - P u w' (b w') - (u' - u) • Q u w' (b w'))‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ c * |u' - u| := by linarith

end Lower

variable {d : ℕ}

section EDu

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- `∂_vV_{u,w}(z)`, the `u`-derivative of `∂_vX_{u,w}(z)`. -/
@[expose] def velJacV (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (u w' : ℝ)
    (z : Phase d) : Pos d →L[ℝ] Pos d :=
  LemFieldderAux.blkL (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z)

/-- **E3.** `u ↦ E_i^{ij}(u)` has derivative `-∫_u^t ∂_vV_{u,w}(z_i(w)) B(w) dw` within `[0,T]`. -/
theorem Eshift_hasDerivWithinAt (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (Z : Config d N) (i j : Fin N) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun u' => Eshift K χ r₀ M δ H α f Zf src Z i j t u')
      (-∫ w' in u..t, velJacV Zf u w' (flowAt Zf w' t (Z i))
        (Bfield K χ r₀ M δ H α f Zf src Z i j t w')) (Icc 0 (T : ℝ)) u := by
  obtain ⟨hDf, hfc, hJ, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cq, hCq, hq⟩ := LemFieldderAux.flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  have e : (fun u' => Eshift K χ r₀ M δ H α f Zf src Z i j t u') = fun u' =>
      -∫ w' in u'..t, LemFieldderAux.velJacAt Zf u' w' (flowAt Zf w' t (Z i))
        (Bfield K χ r₀ M δ H α f Zf src Z i j t w') :=
    funext fun u' => LemFieldderAux.Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ H α src
      Z i j t u'
  rw [e]
  have hzc : Continuous fun w' : ℝ => flowAt Zf w' t (Z i) :=
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  refine hasDerivWithinAt_integral_lower T.2
    (P := fun a w' => LemFieldderAux.velJacAt Zf a w' (flowAt Zf w' t (Z i)))
    (Q := fun a w' => velJacV Zf a w' (flowAt Zf w' t (Z i)))
    (b := fun w' => Bfield K χ r₀ M δ H α f Zf src Z i j t w') hCq ?_ ?_ ?_ ?_ ?_ ht hu
  · intro w' hw' a ha
    set z := flowAt Zf w' t (Z i)
    have h := (LemFieldderAux.flowAt_velJac_hasDerivWithinAt hd hK2 hs hKb hr hw hsol hZ
      z.1 z.2).1 w' hw' a ha
    have e1 : (fun a => fderiv ℝ (fun v' : Pos d => (flowAt Zf a w' (z.1, v')).1) z.2) =
        fun a => LemFieldderAux.velJacAt Zf a w' z := funext fun a =>
      LemFieldderAux.fderiv_comp_inr_eq (p := ContinuousLinearMap.fst ℝ (Pos d) (Pos d))
        (hDf a w' (z.1, z.2)).differentiableAt
    have e2 : fderiv ℝ (fun v' : Pos d => (flowAt Zf a w' (z.1, v')).2) z.2 = velJacV Zf a w' z :=
      LemFieldderAux.fderiv_comp_inr_eq (p := ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
        (hDf a w' (z.1, z.2)).differentiableAt
    rw [e1, e2] at h
    exact h
  · have h : Continuous fun q : ℝ × ℝ => velJacV Zf q.1 q.2 (flowAt Zf q.2 t (Z i)) :=
      (LemFieldderAux.blkL (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))).continuous.comp
        (hJ.comp (continuous_fst.prodMk (continuous_snd.prodMk (hzc.comp continuous_snd))))
    exact h.continuousOn
  · intro a _
    exact ((LemFieldderAux.velJacAt_props hd hK2 hs hKb hr hw hsol hZ a).1.comp
      (continuous_id.prodMk hzc)).continuousOn
  · have hB := LemFieldderAux.Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
      (fun _ (p : Phase d) => Function.update Z i p) (fun m => upd_param _ Z i m) i j t
    have h1 := (hB.cont_slice (uIcc_of_le T.2).subset (Z i)).1
    rw [uIcc_of_le T.2] at h1
    simpa only [Function.update_eq_self] using h1
  · intro a ha w' hw'
    exact velJacAt_norm_le _ (hq a ha w' hw' (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z i))).1

/-- The `derivWithin` on `[t₀, t]` (`t₀ = (t-h) ∨ 0`) is `-∫_u^t ∂_vV_{u,w}(y_i(w)) B_Y(w) dw`, for
every configuration `Y` (when `t₀ = t` both sides are `0`). -/
theorem derivWithin_Eshift (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (i j : Fin N) {h t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (max (t - h) 0) t)
    (Y : Config d N) :
    derivWithin (fun u' => Eshift K χ r₀ M δ H α f Zf src Y i j t u') (Icc (max (t - h) 0) t) u =
      -∫ w' in u..t, velJacV Zf u w' (flowAt Zf w' t (Y i))
        (Bfield K χ r₀ M δ H α f Zf src Y i j t w') := by
  have hsubI : Icc (max (t - h) 0) t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc (le_max_right _ _) ht.2
  by_cases hlt : max (t - h) 0 < t
  · exact ((Eshift_hasDerivWithinAt hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src Y i j ht
      (hsubI hu)).mono hsubI).derivWithin (uniqueDiffOn_Icc hlt u hu)
  · have hteq : max (t - h) 0 = t := le_antisymm (hu.1.trans hu.2) (not_lt.1 hlt)
    have hut : u = t := le_antisymm hu.2 (hteq ▸ hu.1)
    rw [hut, hteq, Icc_self, intervalIntegral.integral_same, neg_zero]
    unfold derivWithin
    rw [fderivWithin_zero_of_not_accPt]
    · rfl
    · rw [accPt_principal_iff_nhdsWithin]
      simp

end EDu

end KineticRiesz.Impl.LaneC.ShiftsAux
