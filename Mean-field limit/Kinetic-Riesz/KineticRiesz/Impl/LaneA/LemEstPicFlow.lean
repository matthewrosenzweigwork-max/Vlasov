module

public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2

/-!
# lem:est LE-8c (author A): two-sided flows of a given field family, in the shape of `IsCompFlow`

Generic layer of the LE-8 existence route (Workers/A/LEM_EST_REMAINING.txt, section A). Given a
species-indexed position field `G i u x`, continuous in `u ∈ [0,T]`, `C¹` in `x` with a global derivative
bound `C`, the phase field `(z.2, G i u z.1)` has a two-sided flow `Y i t u` on `[0,T]` with exactly the first
four clauses of the frozen `IsCompFlow`: `flow_id`, `flow_comp`, `flow_continuous`, and `flow_ode` (as
`HasDerivWithinAt` on `Icc 0 T`). The Holtsmark data (`IsC1FieldM`, `IsFlowOf`) are exported with it, for the
later regularity and comparison nodes.

Construction: clamp time by `c r = max 0 (min T r)` and apply `IsC1FieldM.exists_flow`. The group law
comes from `IsC1FieldM.group_law`, continuity from `base_theory`, and the ODE from the integral equation (FTC).
Provenance: the `IsC1FieldM` instance and the FTC step follow `LaneC.LemFieldderAux.zf_holtsmark` (C, staged).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicFlow

open KineticRiesz KineticRiesz.Impl.Holtsmark

variable {d : ℕ}

/-- **LE-8c.** Two-sided flows of a field family with the `IsCompFlow` flow clauses. -/
theorem picFlow_exists {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (G : Fin n → ℝ → Pos d → Pos d) (C : ℝ≥0)
    (hG1 : ∀ i r, ContDiff ℝ 1 (G i r)) (hGD : ∀ i r x, ‖fderiv ℝ (G i r) x‖ ≤ C)
    (hGc : ∀ i x, ContinuousOn (fun r => G i r x) (Icc 0 T)) :
    ∃ Y : Fin n → ℝ → ℝ → Phase d → Phase d,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) T, Y i t t = id) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T,
        Y i u w ∘ Y i t u = Y i t w) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Continuous (Y i t u)) ∧
      (∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (fun u' => Y i t u' z) ((Y i t u z).2, G i u (Y i t u z).1) (Icc 0 T) u) ∧
      ∀ i, ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d),
        IsC1FieldM H D (1 + C) ∧ IsFlowOf H T (Y i) ∧
        ∀ r ∈ Icc (0 : ℝ) T, ∀ p, H r p = (p.2, G i r p.1) := by
  set c : ℝ → ℝ := fun r => max 0 (min T r) with hc
  have hcm : ∀ r, c r ∈ Icc (0 : ℝ) T := fun r =>
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcid : ∀ r ∈ Icc (0 : ℝ) T, c r = r := fun r hr => by
    simp only [hc, min_eq_right hr.2, max_eq_right hr.1]
  -- the clamped fields and their Holtsmark data
  have hdata : ∀ i, ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d),
      IsC1FieldM H D (1 + C) ∧ ∀ r p, H r p = (p.2, G i (c r) p.1) := by
    intro i
    set F : ℝ → Pos d → Pos d := fun r x => G i (c r) x with hF
    have hF1 : ∀ r, ContDiff ℝ 1 (F r) := fun r => hG1 i (c r)
    have hFD : ∀ r x, ‖fderiv ℝ (F r) x‖ ≤ C := fun r x => hGD i (c r) x
    have hFL : ∀ r, LipschitzWith C (F r) := fun r =>
      lipschitzWith_of_nnnorm_fderiv_le ((hF1 r).differentiable one_ne_zero) fun x => by
        have := hFD r x; exact_mod_cast this
    have hFj : Continuous fun p : ℝ × Pos d => F p.1 p.2 :=
      continuous_prod_of_continuous_lipschitzWith' _ C (fun r => hFL r)
        (fun x => (hGc i x).comp_continuous hcc hcm)
    set H : ℝ → Phase d → Phase d := fun r p => (p.2, F r p.1) with hH
    set D : ℝ → Phase d → Phase d →L[ℝ] Phase d := fun r p =>
      (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        ((fderiv ℝ (F r) p.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) with hD
    have hcl : Continuous fun A : Pos d →L[ℝ] Pos d =>
        (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
          (A.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        (continuous_const.prodMk (continuous_id.clm_comp continuous_const))
    have hIs : IsC1FieldM H D (1 + C) := by
      refine ⟨?_, fun r p => ?_, ?_, fun r => ?_, fun r p => ?_⟩
      · exact (continuous_snd.comp continuous_snd).prodMk
          (hFj.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      · exact hasFDerivAt_snd.prodMk
          ((((hF1 r).differentiable one_ne_zero) p.1).hasFDerivAt.comp p hasFDerivAt_fst)
      · have hm : Measurable fun p : ℝ × Pos d => fderiv ℝ (F p.1) p.2 :=
          measurable_fderiv_with_param ℝ hFj
        have hm2 : Measurable fun p : ℝ × Phase d => fderiv ℝ (F p.1) p.2.1 :=
          hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        exact hcl.measurable.comp hm2
      · have hcf : Continuous (fderiv ℝ (F r)) := (hF1 r).continuous_fderiv one_ne_zero
        exact hcl.comp (hcf.comp continuous_fst)
      · rw [ContinuousLinearMap.opNorm_prod]
        refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
        · exact (ContinuousLinearMap.norm_snd_le _ _ _).trans (by linarith [C.2])
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          calc ‖fderiv ℝ (F r) p.1‖ * ‖ContinuousLinearMap.fst ℝ (Pos d) (Pos d)‖
              ≤ C * 1 := mul_le_mul (hFD r p.1) (ContinuousLinearMap.norm_fst_le _ _ _)
                (norm_nonneg _) C.2
            _ ≤ 1 + C := by linarith
    exact ⟨H, D, hIs, fun r p => rfl⟩
  choose H D hIs hHeq using hdata
  have hflow : ∀ i, ∃ Yi : ℝ → ℝ → Phase d → Phase d, IsFlowOf (H i) T Yi := fun i =>
    (hIs i).exists_flow hT
  choose Y hY using hflow
  refine ⟨Y, fun i t ht => funext fun z => (hY i).self_eq ht z, ?_, ?_, ?_, fun i =>
    ⟨H i, D i, hIs i, hY i, fun r hr p => by rw [hHeq i r p, hcid r hr]⟩⟩
  · intro i t ht u hu w hw
    funext z
    exact ((hIs i).group_law (hY i) ht hu hw z).symm
  · intro i t ht u hu
    have hb := ((hIs i).base_theory (hY i) ht).1 u hu
    exact continuous_iff_continuousAt.2 fun z => (hb z).continuousAt
  · intro i z t ht u hu
    set g : ℝ → Phase d := fun ρ => H i ρ (Y i t (c ρ) z) with hg
    have hgc : Continuous g := by
      have h1 : Continuous fun ρ => Y i t (c ρ) z :=
        ((hY i t ht z).1).comp_continuous hcc hcm
      exact (hIs i).cont.comp (continuous_id.prodMk h1)
    have hint : EqOn (fun r : ℝ => Y i t r z) (fun r => z + ∫ ρ in t..r, g ρ) (Icc 0 T) := by
      intro r hr
      simp only
      rw [(hY i t ht z).2 r hr]
      congr 1
      refine intervalIntegral.integral_congr fun ρ hρ => ?_
      have hρ' : ρ ∈ Icc (0 : ℝ) T := uIcc_subset_Icc ht hr hρ
      simp only [hg, hcid ρ hρ']
    have hd : HasDerivAt (fun r => z + ∫ ρ in t..r, g ρ) (g u) u :=
      (hgc.integral_hasStrictDerivAt t u).hasDerivAt.const_add z
    have hval : g u = ((Y i t u z).2, G i u (Y i t u z).1) := by
      simp only [hg, hHeq, hcid u hu]
    rw [← hval]
    exact hd.hasDerivWithinAt.congr hint (hint hu)

end KineticRiesz.Impl.LaneA.LemEstPicFlow
