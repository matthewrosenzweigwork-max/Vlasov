module

public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2
public import KineticRiesz.Impl.LaneA.ForceCont
public import KineticRiesz.Impl.LaneB.Glaeser

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace KineticRiesz.LaneE

/-- F1 (NEW node twoTimeFlow∃!): for a weighted characteristic solution on `[0,T]` the two-time
characteristic flow `Z_{u,t}` exists and is unique. Existence is the two-sided flow of the
globally Lipschitz `C¹` field `(x,v) ↦ (v, F_{u}(x))` (Holtsmark port `IsC1FieldM.exists_flow`);
uniqueness is Picard–Lindelöf on `[0,T]` (`Glaeser.ode_eqOn`). -/
theorem twoTimeFlow_existsUnique {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d,
      IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf ∧
      ∀ Z', IsVlasovTwoTimeFlowOn K T (fun t => f t) Z' → Z' = Zf := by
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
  refine ⟨Zf, hZf, fun Z' hZ' => ?_⟩
  funext u t z
  set V : ℝ → Phase d → Phase d := fun r p => (p.2, vlasovForce K (f r) p.1) with hV
  have hVL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith (max 1 C) (V r) := fun r hr =>
    KineticRiesz.LaneA.phaseField_lipschitz (F := fun r => vlasovForce K (f r))
      (lipschitzWith_of_nnnorm_fderiv_le ((hC r hr).1.differentiable one_ne_zero) fun x => by
        have := ((hC r hr).2.1 x).2; exact_mod_cast this)
  have hpath : ∀ Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d,
      IsVlasovTwoTimeFlowOn K T (fun t => f t) Z → ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t z)
        (V r ((fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t z) r)) (Icc 0 T) r := by
    intro Z hZ r hr
    have := (hZ t z).2 ⟨r, hr⟩
    have hp : projIcc 0 (T : ℝ) T.2 r = ⟨r, hr⟩ := projIcc_of_mem T.2 hr
    simp only [hV, hp]
    exact this
  have heq := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.ode_eqOn hVL (hpath Z' hZ') (hpath Zf hZf)
    t.2 (by
      have ht : projIcc 0 (T : ℝ) T.2 (t : ℝ) = t := projIcc_val T.2 t
      simp only [ht]; rw [(hZ' t z).1, (hZf t z).1])
  have := heq u.2
  have hu : projIcc 0 (T : ℝ) T.2 (u : ℝ) = u := projIcc_val T.2 u
  simpa only [hu] using this

end KineticRiesz.LaneE
