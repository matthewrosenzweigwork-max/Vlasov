module

public import KineticRiesz.LaneE.TwoTimeFlow
public import KineticRiesz.Impl.LaneC.LemPairTime
public import KineticRiesz.Frozen.LaneC.Sec2.IsScoreCutoff

/-!
# lem:pair, row 8: joint continuity of the regularised score in `(u, z)`

Consumer: the second-range a.e. differentiability conjunct of `Row8Window` (measurability of the
differentiability set in `(u, x, v)`), hence `lem_pair`.

The flow construction below reproduces the existence half of `KineticRiesz.LaneE.twoTimeFlow_existsUnique`
(staged, LaneE.TwoTimeFlow) to expose the Holtsmark flow `Y`; the uniqueness half identifies `Z` with it.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- `(u, z) ↦ D Z_{0,u}(z)` is jointly continuous (`u` clamped to `[0,T]`), and `Z_{0,u}` is
differentiable. -/
theorem flowZero_fderiv_continuous (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    (∀ u z, HasFDerivAt (Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 u))
      (fderiv ℝ (Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 u)) z) z) ∧
    Continuous fun q : ℝ × Phase d =>
      fderiv ℝ (Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 q.1)) q.2 := by
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith
  have hFc := KineticRiesz.LaneA.weightedCharSol_force_continuousOn hd hK2 hKb hsd hw hsol
  set c : ℝ → ℝ := fun r => max 0 (min (T : ℝ) r) with hc
  have hcm : ∀ r, c r ∈ Icc (0 : ℝ) T := fun r =>
    ⟨le_max_left _ _, max_le T.2 (min_le_left _ _)⟩
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcid : ∀ r ∈ Icc (0 : ℝ) T, c r = r := fun r hr => by
    simp only [hc, min_eq_right hr.2, max_eq_right hr.1]
  set F : ℝ → Pos d → Pos d := fun r x => vlasovForce K (f (c r)) x with hF
  have hF1 : ∀ r, ContDiff ℝ 1 (F r) := fun r => (hC _ (hcm r)).1
  have hFD : ∀ r x, ‖fderiv ℝ (F r) x‖ ≤ C := fun r x => ((hC _ (hcm r)).2.1 x).2
  have hFL : ∀ r, LipschitzWith C (F r) := fun r =>
    lipschitzWith_of_nnnorm_fderiv_le ((hF1 r).differentiable one_ne_zero) fun x => by
      have := hFD r x; exact_mod_cast this
  have hFj : Continuous fun p : ℝ × Pos d => F p.1 p.2 :=
    continuous_prod_of_continuous_lipschitzWith' _ C (fun r => hFL r)
      (fun x => (hFc x).comp_continuous hcc hcm)
  set H : ℝ → Phase d → Phase d := fun r p => (p.2, F r p.1) with hH
  set D : ℝ → Phase d → Phase d →L[ℝ] Phase d := fun r p =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
      ((fderiv ℝ (F r) p.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) with hD
  have hIs : KineticRiesz.Impl.Holtsmark.IsC1FieldM H D (1 + C) := by
    refine ⟨?_, fun r p => ?_, ?_, fun r => ?_, fun r p => ?_⟩
    · exact (continuous_snd.comp continuous_snd).prodMk
        (hFj.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    · exact hasFDerivAt_snd.prodMk
        ((((hF1 r).differentiable one_ne_zero) p.1).hasFDerivAt.comp p hasFDerivAt_fst)
    · have hm : Measurable fun p : ℝ × Pos d => fderiv ℝ (F p.1) p.2 :=
        measurable_fderiv_with_param ℝ hFj
      have hm2 : Measurable fun p : ℝ × Phase d => fderiv ℝ (F p.1) p.2.1 :=
        hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hcl : Continuous fun A : Pos d →L[ℝ] Pos d =>
          (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
            (A.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) :=
        (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
          (continuous_const.prodMk (continuous_id.clm_comp continuous_const))
      exact hcl.measurable.comp hm2
    · have hcf : Continuous (fderiv ℝ (F r)) := (hF1 r).continuous_fderiv one_ne_zero
      have hcl : Continuous fun A : Pos d →L[ℝ] Pos d =>
          (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
            (A.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) :=
        (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
          (continuous_const.prodMk (continuous_id.clm_comp continuous_const))
      exact hcl.comp (hcf.comp continuous_fst)
    · rw [ContinuousLinearMap.opNorm_prod]
      refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
      · exact (ContinuousLinearMap.norm_snd_le _ _ _).trans (by linarith [C.2])
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖fderiv ℝ (F r) p.1‖ * ‖ContinuousLinearMap.fst ℝ (Pos d) (Pos d)‖
            ≤ C * 1 := mul_le_mul (hFD r p.1) (ContinuousLinearMap.norm_fst_le _ _ _)
              (norm_nonneg _) C.2
          _ ≤ 1 + C := by linarith
  obtain ⟨Y, hY⟩ := hIs.exists_flow T.2
  set Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d := fun u t z => Y t u z with hZfdef
  have hZf : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf := by
    intro t z
    refine ⟨hY.self_eq t.2 z, fun u => ?_⟩
    set g : ℝ → Phase d := fun ρ => H ρ (Y t (c ρ) z) with hg
    have hgc : Continuous g := by
      have h1 : Continuous fun ρ => Y t (c ρ) z :=
        ((hY t t.2 z).1).comp_continuous hcc hcm
      exact hIs.cont.comp (continuous_id.prodMk h1)
    have hint : EqOn (fun r : ℝ => Zf (projIcc 0 (T : ℝ) T.2 r) t z)
        (fun r => z + ∫ ρ in (t : ℝ)..r, g ρ) (Icc 0 (T : ℝ)) := by
      intro r hr
      have hp : projIcc 0 (T : ℝ) T.2 r = ⟨r, hr⟩ := projIcc_of_mem T.2 hr
      simp only [hZfdef]
      rw [hp, (hY t t.2 z).2 r hr]
      congr 1
      refine intervalIntegral.integral_congr fun ρ hρ => ?_
      have hρ' : ρ ∈ Icc (0 : ℝ) T := uIcc_subset_Icc t.2 hr hρ
      simp only [hg, hcid ρ hρ']
    have hd : HasDerivAt (fun r => z + ∫ ρ in (t : ℝ)..r, g ρ) (g u) u :=
      (hgc.integral_hasStrictDerivAt (t : ℝ) u).hasDerivAt.const_add z
    have hval : g u = ((Zf u t z).2, vlasovForce K ((fun t => f t) u) (Zf u t z).1) := by
      simp only [hg, hH, hF, hcid u u.2, hZfdef]
    rw [← hval]
    exact hd.hasDerivWithinAt.congr hint (hint u.2)
  obtain ⟨Zu, -, huniq⟩ := KineticRiesz.LaneE.twoTimeFlow_existsUnique hd hK2 hs hKb hr hw hsol
  have hZeq : Z = Zf := (huniq Z hZ).trans (huniq Zf hZf).symm
  have hZY : ∀ u, Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 u) =
      Y (projIcc 0 (T : ℝ) T.2 u : ℝ) 0 := fun u => by rw [hZeq]
  refine ⟨fun u z => ?_, ?_⟩
  · rw [hZY u]
    exact (hIs.base_theory hY (projIcc 0 (T : ℝ) T.2 u).2).1 0 (left_mem_Icc.2 T.2) z
  · have hJ := hIs.jac_continuousOn hY
    have hm : Continuous fun q : ℝ × Phase d =>
        (((projIcc 0 (T : ℝ) T.2 q.1 : Icc (0 : ℝ) T) : ℝ), (0 : ℝ), q.2) :=
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        (continuous_const.prodMk continuous_snd))
    have h2 := hJ.comp_continuous hm fun q =>
      ⟨(projIcc 0 (T : ℝ) T.2 q.1).2, left_mem_Icc.2 T.2, mem_univ _⟩
    refine h2.congr fun q => ?_
    simp only [Function.comp, hZY]

/-- The regularised score `ψ(a_u/b) ℓ_u` is jointly continuous in `(u, z)` (`u` clamped to
`[0,T]`): on `{f_u > 0}` by the chain rule `∇ f_u = ∇ f₀(Z_{0,u}) D Z_{0,u}`, and near
`{f_u = 0} = {a_u = 0}` it vanishes since `ψ = 0` on `[0,1]`. -/
theorem regScore_joint_continuous (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {b : ℝ} (hb : 0 < b) :
    Continuous fun q : ℝ × Phase d =>
      ψ (aAt a₀ Z q.1 q.2 / b) • velScore (f (projIcc 0 (T : ℝ) T.2 q.1)) q.2 := by
  obtain ⟨CF, hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hKreg hs0 hK hrange hw hf
  have hFL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hCF u hu).1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hCF u hu).2.1 x).2
  have hFB : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f u) x‖ ≤ CF := fun u hu x =>
    ((hCF u hu).2.1 x).1
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn
  obtain ⟨Cg, La', hG⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
  set pr : ℝ → Icc (0 : ℝ) T := fun u => projIcc 0 (T : ℝ) T.2 u with hpr
  set Z0 : ℝ → Phase d → Phase d := fun u => Z ⟨0, left_mem_Icc.2 T.2⟩ (pr u) with hZ0
  have hfc : Continuous fun q : ℝ × Phase d => f (pr q.1) q.2 :=
    f_proj_continuous hf₀ hf hZ hFL hFB hKm
  have hZc : Continuous fun q : ℝ × Phase d => Z0 q.1 q.2 := flowZero_continuous hZ hFL hFB
  obtain ⟨hZd, hDZc⟩ := flowZero_fderiv_continuous hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨La₀, hLa₀⟩ := ha₀.1
  have hac : Continuous fun q : ℝ × Phase d => aAt a₀ Z q.1 q.2 := hLa₀.continuous.comp hZc
  have ha0 : ∀ q : ℝ × Phase d, 0 ≤ aAt a₀ Z q.1 q.2 := fun q => (ha₀.2.1 _).1
  have hf1 : ContDiff ℝ 1 f₀ := hf₀.2.1
  have htr : ∀ u z, f (pr u) z = f₀ (Z0 u z) := fun u z =>
    f_eq_transport hf₀ hf hZ hFL hFB hKm (pr u) z
  -- the gradient in `v` through the chain rule
  set Gr : ℝ × Phase d → Pos d := fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm
    (((fderiv ℝ f₀ (Z0 q.1 q.2)).comp (fderiv ℝ (Z0 q.1) q.2)).comp
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) with hGr
  have hGrc : Continuous Gr := by
    have h1 : Continuous fun q : ℝ × Phase d => fderiv ℝ f₀ (Z0 q.1 q.2) :=
      (hf1.continuous_fderiv one_ne_zero).comp hZc
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.comp
      ((h1.clm_comp hDZc).clm_comp continuous_const)
  have hgrad : ∀ q : ℝ × Phase d,
      gradient (fun v : Pos d => f (pr q.1) (q.2.1, v)) q.2.2 = Gr q := by
    rintro ⟨u, x, v⟩
    have e : (fun v' : Pos d => f (pr u) (x, v')) = fun v' => f₀ (Z0 u (x, v')) :=
      funext fun v' => htr u (x, v')
    have hd1 : HasFDerivAt (fun v' : Pos d => Z0 u (x, v'))
        ((fderiv ℝ (Z0 u) (x, v)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) v :=
      (hZd u (x, v)).comp v (hasFDerivAt_prodMk_right x v)
    have hd2 := ((hf1.differentiable one_ne_zero) (Z0 u (x, v))).hasFDerivAt.comp v hd1
    rw [gradient, e, show (fun v' : Pos d => f₀ (Z0 u (x, v'))) =
      f₀ ∘ (fun v' => Z0 u (x, v')) from rfl, hd2.fderiv]
    rfl
  -- continuity of the regularised score
  have hψc : Continuous fun q : ℝ × Phase d => ψ (aAt a₀ Z q.1 q.2 / b) :=
    hψ.1.continuousOn.comp_continuous (hac.div_const b) fun q =>
      (div_nonneg (ha0 q) hb.le : (0 : ℝ) ≤ _)
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  by_cases hq : 0 < f (pr q₀.1) q₀.2
  · have hev : ∀ᶠ q in 𝓝 q₀, 0 < f (pr q.1) q.2 :=
      hfc.continuousAt.eventually (lt_mem_nhds hq)
    have hR : ContinuousAt (fun q : ℝ × Phase d =>
        ψ (aAt a₀ Z q.1 q.2 / b) • ((f (pr q.1) q.2)⁻¹ • Gr q)) q₀ :=
      hψc.continuousAt.smul ((hfc.continuousAt.inv₀ hq.ne').smul hGrc.continuousAt)
    refine hR.congr (hev.mono fun q hq' => ?_)
    change _ = ψ (aAt a₀ Z q.1 q.2 / b) • velScore (f (pr q.1)) q.2
    rw [velScore, if_pos hq', hgrad q]
  · have hfa : aAt a₀ Z q₀.1 q₀.2 ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      have hw' := ((hG (pr q₀.1) (pr q₀.1).2).2.1).2.2.1 q₀.2
      have hpq : aAt a₀ Z (pr q₀.1 : ℝ) q₀.2 = aAt a₀ Z q₀.1 q₀.2 := by
        exact congrArg (fun c => a₀ (Z ⟨0, left_mem_Icc.2 T.2⟩ c q₀.2))
          (projIcc_val T.2 (projIcc 0 (T : ℝ) T.2 q₀.1))
      rw [hpq] at hw'
      exact hq (hw'.1 hpos)
    have hev : ∀ᶠ q in 𝓝 q₀, aAt a₀ Z q.1 q.2 < b :=
      hac.continuousAt.eventually (gt_mem_nhds (hfa.trans_lt hb))
    have hzero : ∀ q : ℝ × Phase d, aAt a₀ Z q.1 q.2 < b →
        ψ (aAt a₀ Z q.1 q.2 / b) • velScore (f (pr q.1)) q.2 = 0 := by
      intro q hqb
      rw [hψ.2.2.1 _ ⟨div_nonneg (ha0 q) hb.le, (div_le_one hb).2 hqb.le⟩, zero_smul]
    refine (continuousAt_const (y := (0 : Pos d))).congr ?_
    filter_upwards [hev] with q hq'
    exact (hzero q hq').symm

end KineticRiesz.Impl.LaneC.LemPairAux
