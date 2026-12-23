module

public import KineticRiesz.LaneE.TwoTimeFlow
public import KineticRiesz.Frozen.LaneC.Sec2.FlowAt

/-!
# lem:fieldder, conjunct 1: the two-time flow `Z_{u,t}` is the Holtsmark flow

Consumer: lem:fieldder conjunct 1 (differentiability of `B_i^{ij}(w)` in the endpoint velocities,
measurability in `w`) and the first/second variation bounds of the majorant step.

The construction reproduces the existence half of `KineticRiesz.LaneE.twoTimeFlow_existsUnique`
(staged) and identifies the given flow with it by the uniqueness half (as in
`LemPairAux.flowZero_fderiv_continuous`). The force has a `C`-Lipschitz derivative
(`LaneA.ForceC1.forceC1`), which is recorded for the second variation.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.Holtsmark

variable {d : ℕ}

/-- The given two-time flow is a Holtsmark flow `Y` (`Z_{u,t} = Y t u`) of a `C¹` kinetic field
`H r p = (p.2, F_r(p.1))` whose derivative `D` is `C`-Lipschitz in the state. -/
theorem zf_holtsmark (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ (C : ℝ≥0) (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d)
      (Y : ℝ → ℝ → Phase d → Phase d),
      IsC1FieldM H D (1 + C) ∧ IsFlowOf H T Y ∧ (∀ a b z, Z a b z = Y b a z) ∧
      (∀ r ∈ Icc (0 : ℝ) T, ∀ p, H r p = (p.2, vlasovForce K (f r) p.1)) ∧
      (∀ r p, ‖(H r p).2‖ ≤ C) ∧
      (∀ r p p', ‖D r p - D r p'‖ ≤ C * ‖p - p'‖) := by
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
  refine ⟨C, H, D, Y, hIs, hY, fun a b z => by rw [hZeq], fun r hr p => ?_, fun r p => ?_,
    fun r p p' => ?_⟩
  · simp only [hH, hF, hcid r hr]
  · simp only [hH, hF]
    exact ((hC _ (hcm r)).2.1 p.1).1
  · have hL : LipschitzWith C (fderiv ℝ (F r)) := (hC _ (hcm r)).2.2
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e : (D r p - D r p') v = (0, (fderiv ℝ (F r) p.1 - fderiv ℝ (F r) p'.1) v.1) := by
      simp [hD]
    rw [e, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    calc ‖(fderiv ℝ (F r) p.1 - fderiv ℝ (F r) p'.1) v.1‖
        ≤ ‖fderiv ℝ (F r) p.1 - fderiv ℝ (F r) p'.1‖ * ‖v.1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖p.1 - p'.1‖) * ‖v.1‖ :=
          mul_le_mul_of_nonneg_right (hL.norm_sub_le _ _) (norm_nonneg _)
      _ ≤ C * ‖p - p'‖ * ‖v‖ := by
          gcongr
          · exact norm_fst_le (p - p')
          · exact norm_fst_le v

/-- `flowAt Z a b` is `C¹` with jointly continuous Jacobian in `(a, b, z)`, the flow is jointly
continuous, and the Jacobian is bounded. -/
theorem flowAt_regular (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    (∀ a b z, HasFDerivAt (flowAt Z a b) (fderiv ℝ (flowAt Z a b) z) z) ∧
    Continuous (fun q : ℝ × ℝ × Phase d => flowAt Z q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × ℝ × Phase d => fderiv ℝ (flowAt Z q.1 q.2.1) q.2.2) ∧
    ∃ L : ℝ, ∀ a b z, ‖fderiv ℝ (flowAt Z a b) z‖ ≤ L := by
  obtain ⟨C, H, D, Y, hIs, hY, hZY, -, -, -⟩ := zf_holtsmark hd hK2 hs hKb hr hw hsol hZ
  set π : ℝ → ℝ := fun a => ((projIcc 0 (T : ℝ) T.2 a : Icc (0 : ℝ) T) : ℝ) with hπ
  have hπc : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπm : ∀ a, π a ∈ Icc (0 : ℝ) T := fun a => (projIcc 0 (T : ℝ) T.2 a).2
  have hfa : ∀ a b, flowAt Z a b = Y (π b) (π a) := fun a b => funext fun z => by
    simp only [flowAt, hZY, hπ]
  have hm : Continuous fun q : ℝ × ℝ × Phase d => (π q.2.1, π q.1, q.2.2) :=
    (hπc.comp (continuous_fst.comp continuous_snd)).prodMk
      ((hπc.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hmaps : ∀ q : ℝ × ℝ × Phase d, (π q.2.1, π q.1, q.2.2) ∈
      Icc (0 : ℝ) T ×ˢ (Icc (0 : ℝ) T ×ˢ (univ : Set (Phase d))) := fun q =>
    ⟨hπm _, hπm _, mem_univ _⟩
  refine ⟨fun a b z => ?_, ?_, ?_, ⟨Real.exp ((1 + C) * T), fun a b z => ?_⟩⟩
  · rw [hfa]
    exact (hIs.base_theory hY (hπm b)).1 _ (hπm a) z
  · refine ((hIs.flow_continuousOn hY).comp_continuous hm hmaps).congr fun q => ?_
    simp only [Function.comp, hfa]
  · refine ((hIs.jac_continuousOn hY).comp_continuous hm hmaps).congr fun q => ?_
    simp only [Function.comp, hfa]
  · rw [hfa]
    refine ((hIs.base_theory hY (hπm b)).2.1 _ (hπm a) z).trans (Real.exp_le_exp.2 ?_)
    have hL : 0 ≤ (1 + (C : ℝ)) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hL
    rw [abs_le]; constructor <;> linarith [(hπm a).1, (hπm a).2, (hπm b).1, (hπm b).2]

end KineticRiesz.Impl.LaneC.LemFieldderAux
