module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowJointC2.lean, source sha256 743e9d0693c45833da09e2a936730e93940c0e86f8a596ba1d7ac5065efbcb9a.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: joint continuity of `D Y_{s,t}(z)` and `D² Y_{s,t}(z)` in `(s, z)` (deterministic,
two-sided flow)

For `IsC1FieldM H D L`, `IsC2DerivM D D2 L2` and a two-sided flow `IsFlowOf H T Y`, for every
fixed `t ∈ [0,T]` the maps `(s, z) ↦ D Y_{s,t}(z)` and `(s, z) ↦ D² Y_{s,t}(z)` are continuous on
`[0,T] × B`.  No joint continuity of `D2` in `(t, y)` is used: the proof writes
`Y_{s,t} = Y_{s₀,t} ∘ Y_{s,s₀}` and uses the small-time bound `‖D² Y_{s,s₀}‖ ≤ L2 |s₀ - s| e^{..}`
for both orders of `s, s₀`.  All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric ContinuousLinearMap
open scoped Interval

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B] [CompleteSpace B] {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}
  {D2 : ℝ → B → B →L[ℝ] (B →L[ℝ] B)} {L2 : ℝ}

lemma norm_compL_comp_le (C : B →L[ℝ] B) (R : B →L[ℝ] (B →L[ℝ] B)) :
    ‖(compL ℝ B B B C).comp R‖ ≤ ‖C‖ * ‖R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  have h1 : ‖(compL ℝ B B B C) (R a)‖ ≤ ‖C‖ * ‖R a‖ := by
    simpa using ContinuousLinearMap.opNorm_comp_le C (R a)
  calc ‖((compL ℝ B B B C).comp R) a‖ = ‖(compL ℝ B B B C) (R a)‖ := rfl
    _ ≤ ‖C‖ * ‖R a‖ := h1
    _ ≤ ‖C‖ * (‖R‖ * ‖a‖) := mul_le_mul_of_nonneg_left (R.le_opNorm a) (norm_nonneg _)
    _ = ‖C‖ * ‖R‖ * ‖a‖ := by ring

/-- **Joint continuity of the Jacobian in `(s, z)`** at fixed `t` (first order). -/
theorem IsC1FieldM.jointC1_continuousOn (hF : IsC1FieldM H D L) {T : ℝ}
    {Y : ℝ → ℝ → B → B} (hY : IsFlowOf H T Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (fun p : ℝ × B => fderiv ℝ (Y p.1 t) p.2) (Icc 0 T ×ˢ univ) :=
  (hF.jac_continuousOn hY).comp (by fun_prop : Continuous fun p : ℝ × B => (p.1, t, p.2)).continuousOn
    (fun p hp => ⟨hp.1, ht, mem_univ _⟩)

/-- **Joint continuity of the second derivative in `(s, z)`** at fixed `t`. -/
theorem IsC1FieldM.jointC2_continuousOn (hF : IsC1FieldM H D L) (h2 : IsC2DerivM D D2 L2)
    {T : ℝ} (hT : 0 ≤ T) {Y : ℝ → ℝ → B → B} (hY : IsFlowOf H T Y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (fun p : ℝ × B => fderiv ℝ (fderiv ℝ (Y p.1 t)) p.2) (Icc 0 T ×ˢ univ) := by
  intro p0 hp0
  obtain ⟨s0, z0⟩ := p0
  have hs0 : s0 ∈ Icc (0 : ℝ) T := hp0.1
  set S : Set (ℝ × B) := Icc 0 T ×ˢ univ with hS
  obtain ⟨hf2, -⟩ := hF.flow_c2_two_sided h2 hT hY hs0 ht
  set f : B → B := Y s0 t with hf
  have hf1 : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf2.fderiv_right (m := 1) (by norm_num)
  have hDfc : Continuous (fderiv ℝ f) := hDf.continuous
  have hD2fc : Continuous (fderiv ℝ (fderiv ℝ f)) := hDf.continuous_fderiv one_ne_zero
  have hDfd : Differentiable ℝ (fderiv ℝ f) := hDf.differentiable one_ne_zero
  set g : ℝ → B → B := fun s' => Y s' s0 with hg
  have hgc : ContinuousOn (fun p : ℝ × B => g p.1 p.2) S :=
    (hF.flow_continuousOn hY).comp
      (by fun_prop : Continuous fun p : ℝ × B => (p.1, s0, p.2)).continuousOn
      (fun p hp => ⟨hp.1, hs0, mem_univ _⟩)
  have hJc : ContinuousOn (fun p : ℝ × B => fderiv ℝ (g p.1) p.2) S :=
    (hF.jac_continuousOn hY).comp
      (by fun_prop : Continuous fun p : ℝ × B => (p.1, s0, p.2)).continuousOn
      (fun p hp => ⟨hp.1, hs0, mem_univ _⟩)
  set Aa : ℝ × B → (B →L[ℝ] (B →L[ℝ] B)) := fun p =>
    ((compL ℝ B B B).flip (fderiv ℝ (g p.1) p.2)).comp
      ((fderiv ℝ (fderiv ℝ f) (g p.1 p.2)).comp (fderiv ℝ (g p.1) p.2)) with hAa
  set Rr : ℝ × B → (B →L[ℝ] (B →L[ℝ] B)) := fun p =>
    (compL ℝ B B B (fderiv ℝ f (g p.1 p.2))).comp (fderiv ℝ (fderiv ℝ (g p.1)) p.2) with hRr
  have hAc : ContinuousOn Aa S := by
    refine ContinuousOn.clm_comp
      ((compL ℝ B B B).flip.continuous.comp_continuousOn hJc) ?_
    exact ContinuousOn.clm_comp (hD2fc.comp_continuousOn hgc) hJc
  have key : ∀ p ∈ S, fderiv ℝ (fderiv ℝ (Y p.1 t)) p.2 = Rr p + Aa p := by
    intro p hp
    obtain ⟨s', z'⟩ := p
    have hs' : s' ∈ Icc (0 : ℝ) T := hp.1
    obtain ⟨hg2, -⟩ := hF.flow_c2_two_sided h2 hT hY hs' hs0
    have hg1 : Differentiable ℝ (g s') := hg2.differentiable (by norm_num)
    have hgD : ContDiff ℝ 1 (fderiv ℝ (g s')) := hg2.fderiv_right (m := 1) (by norm_num)
    have hgDd : Differentiable ℝ (fderiv ℝ (g s')) := hgD.differentiable one_ne_zero
    have hEq : Y s' t = f ∘ g s' := funext fun z => hF.group_law hY hs' hs0 ht z
    have hfd : fderiv ℝ (Y s' t) =
        fun z => (fderiv ℝ f (g s' z)).comp (fderiv ℝ (g s') z) := by
      funext z
      rw [hEq]
      exact fderiv_comp z (hf1 (g s' z)) (hg1 z)
    have hc : HasFDerivAt (fun z => fderiv ℝ f (g s' z))
        ((fderiv ℝ (fderiv ℝ f) (g s' z')).comp (fderiv ℝ (g s') z')) z' :=
      (hDfd (g s' z')).hasFDerivAt.comp z' (hg1 z').hasFDerivAt
    have hd := (hgDd z').hasFDerivAt
    have := (hc.clm_comp hd).fderiv
    show fderiv ℝ (fderiv ℝ (Y s' t)) z' = _
    rw [hfd, this]
  have hbR : ∀ p ∈ S, ‖Rr p‖ ≤ Real.exp (L * |t - s0|) *
      (L2 * |s0 - p.1| * Real.exp (3 * L * |s0 - p.1|)) := by
    intro p hp
    obtain ⟨s', z'⟩ := p
    have hs' : s' ∈ Icc (0 : ℝ) T := hp.1
    obtain ⟨-, hb2⟩ := hF.flow_c2_two_sided h2 hT hY hs' hs0
    have h1 := (hF.base_theory hY hs0).2.1 t ht (g s' z')
    refine (norm_compL_comp_le _ _).trans ?_
    exact mul_le_mul h1 (hb2 z') (ContinuousLinearMap.opNorm_nonneg _) (Real.exp_pos _).le
  set bb : ℝ × B → ℝ := fun p => Real.exp (L * |t - s0|) *
      (L2 * |s0 - p.1| * Real.exp (3 * L * |s0 - p.1|)) with hbb
  have hbbc : Continuous bb := by fun_prop
  have hbb0 : bb (s0, z0) = 0 := by simp [hbb]
  have hR0 : Rr (s0, z0) = 0 := by
    have h := hbR (s0, z0) hp0
    change ‖Rr (s0, z0)‖ ≤ bb (s0, z0) at h
    rw [hbb0] at h
    exact (norm_le_zero_iff (a := Rr (s0, z0))).1 h
  have hRt : Tendsto Rr (𝓝[S] (s0, z0)) (𝓝 0) := by
    refine squeeze_zero_norm' (f := Rr) (a := bb) (eventually_nhdsWithin_of_forall fun p hp => hbR p hp) ?_
    have := (hbbc.continuousAt (x := (s0, z0))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := S))
    rwa [hbb0] at this
  have hRcont : ContinuousWithinAt Rr S (s0, z0) := by
    rw [ContinuousWithinAt, hR0]; exact hRt
  have hsum := hRcont.add (hAc (s0, z0) hp0)
  exact hsum.congr (fun p hp => key p hp) (key (s0, z0) hp0)

end KineticRiesz.Impl.Holtsmark
