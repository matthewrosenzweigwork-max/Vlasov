module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric
public import KineticRiesz.Impl.Holtsmark.VolterraCar
public import KineticRiesz.Impl.Holtsmark.FlowDiffM
public import KineticRiesz.Impl.Holtsmark.FlowField
public import KineticRiesz.Impl.Holtsmark.FlowFieldM
public import KineticRiesz.Impl.Holtsmark.FlowKinetic

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowKineticM.lean, source sha256 1aee6087a8bf5668c2f2a5fee4f4a0c6bd06ac0cda0b5bcdd0c6312202aa948e.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: EXT-FlowDifferentiability with exactly the graph node's hypotheses

`IsKineticFieldM` has the hypotheses of the node / TeX 1456: `E` continuous (jointly on
`[0,T] × V`), `C¹` in space (`DE r` is the derivative and is continuous), `‖DE r x‖ ≤ L`, fixed
continuous noise path.  There is no joint continuity of `D_x E`.  All declarations are
unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval NNReal

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]

/-- Hypotheses of EXT-FlowDifferentiability (TeX 1456). -/
structure IsKineticFieldM (E : ℝ → V → V) (DE : ℝ → V → V →L[ℝ] V) (w : ℝ → V) (T L : ℝ) :
    Prop where
  T_nonneg : 0 ≤ T
  cont : ContinuousOn (fun p : ℝ × V => E p.1 p.2) (Icc 0 T ×ˢ univ)
  hasDeriv : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E r) (DE r x) x
  dcont_x : ∀ r ∈ Icc (0 : ℝ) T, Continuous (DE r)
  bound : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖DE r x‖ ≤ L
  noise_cont : ContinuousOn w (Icc 0 T)

variable [CompleteSpace V] {E : ℝ → V → V} {DE : ℝ → V → V →L[ℝ] V} {w : ℝ → V} {T L : ℝ}

lemma IsKineticFieldM.isC1FieldM (hK : IsKineticFieldM E DE w T L) (s₀ : ℝ) :
    IsC1FieldM (kinH E w T s₀) (kinD DE w T s₀) (max 1 L) :=
  isC1FieldM_kin hK.T_nonneg hK.cont hK.hasDeriv hK.dcont_x hK.bound hK.noise_cont

/-- Existence of the prescribed kinetic flow. -/
theorem exists_kineticFlowM (hK : IsKineticFieldM E DE w T L) :
    ∃ Y : ℝ → ℝ → V × V → V × V, IsKineticFlow E w T Y := by
  have hT := hK.T_nonneg
  have hex : ∀ (s : ℝ) (z : V × V), ∃ y : ℝ → V × V,
      s ∈ Icc (0 : ℝ) T → IsKineticPath E w T s z y := by
    intro s z
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · have hF := hK.isC1FieldM s
      have hTs : 0 ≤ T - s := sub_nonneg.2 hs.2
      obtain ⟨u, -, huc, hue⟩ := exists_volterra_solution (G := kinH E w T s) (a := fun _ => z)
        (L := max 1 L) (T := T - s) hF.L_nonneg hTs continuous_const hF.cont hF.lipschitz
      have hn := continuous_noiseInc hT hK.noise_cont s
      refine ⟨fun t => u (t - s) + noiseInc w T s (t - s), fun _ => ?_⟩
      have hyu : ∀ τ ∈ Icc (0 : ℝ) (T - s),
          (fun t => u (t - s) + noiseInc w T s (t - s)) (s + τ) = u τ + noiseInc w T s τ := by
        intro τ _; simp
      have hcy : ContinuousOn (fun t => u (t - s) + noiseInc w T s (t - s)) (Icc s T) := by
        refine ContinuousOn.add (huc.comp (by fun_prop : Continuous fun t : ℝ => t - s).continuousOn
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
          (hn.comp (by fun_prop : Continuous fun t : ℝ => t - s)).continuousOn
      refine ⟨hcy, fun t ht => ?_⟩
      have hτ : t - s ∈ Icc (0 : ℝ) (T - s) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have := (kin_equiv hs hK.cont hyu hcy hτ (z := z)).1 (hue (t - s) hτ)
      simpa using this
    · exact ⟨fun _ => 0, fun h => absurd h hs⟩
  choose Y' hY' using hex
  exact ⟨fun s t z => Y' s z t, fun s hs z => hY' s z hs⟩

/-- Reduction of a kinetic flow to the abstract Volterra form. -/
lemma IsKineticFlow.volterraM (hK : IsKineticFieldM E DE w T L) {Y : ℝ → ℝ → V × V → V × V}
    (hY : IsKineticFlow E w T Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ∀ z : V × V, ContinuousOn (fun τ => Y s (s + τ) z - noiseInc w T s τ) (Icc 0 (T - s)) ∧
      ∀ τ ∈ Icc (0 : ℝ) (T - s), Y s (s + τ) z - noiseInc w T s τ =
        z + ∫ ρ in (0 : ℝ)..τ, kinH E w T s ρ (Y s (s + ρ) z - noiseInc w T s ρ) := by
  intro z
  obtain ⟨hcy, hye⟩ := hY s hs z
  have hn := continuous_noiseInc hK.T_nonneg hK.noise_cont s
  refine ⟨?_, fun τ hτ => ?_⟩
  · refine ContinuousOn.sub (hcy.comp (by fun_prop : Continuous fun τ : ℝ => s + τ).continuousOn
      (fun τ hτ => ⟨by linarith [hτ.1, hs.1], by linarith [hτ.2]⟩)) hn.continuousOn
  · exact (kin_equiv hs hK.cont (y := fun t => Y s t z)
      (u := fun τ => Y s (s + τ) z - noiseInc w T s τ)
      (fun τ _ => by simp) hcy hτ (z := z)).2 (hye (s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)

/-- **EXT-FlowDifferentiability** with exactly the hypotheses of the node (TeX 1456; consumers
1503-1504, 1525-1526, 1567-1568, 1766-1771, 1829, 2872-2873).  For the prescribed kinetic flow `Y`
of a field `E` that is continuous in time, `C¹` in space with `‖D_x E‖ ≤ L`, a fixed continuous
noise path, and `0 ≤ s ≤ t ≤ T`, `τ = t - s`:
* `Y s t` is `C¹` in the initial phase;
* `‖D Y s t z‖ ≤ exp (max 1 L * τ)`;
* `‖(D Y s t z (0, ξ)).1‖ ≤ τ exp (max 1 L * τ) ‖ξ‖` (`|D_v X^t| ≤ C_T τ`);
* Lipschitz dependence on the initial phase. -/
theorem kineticFlow_c1M (hK : IsKineticFieldM E DE w T L)
    {Y : ℝ → ℝ → V × V → V × V} (hY : IsKineticFlow E w T Y) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) :
    ContDiff ℝ 1 (Y s t) ∧
    (∀ z, ‖fderiv ℝ (Y s t) z‖ ≤ Real.exp (max 1 L * (t - s))) ∧
    (∀ z (ξ : V), ‖(fderiv ℝ (Y s t) z (0, ξ)).1‖ ≤
        (t - s) * Real.exp (max 1 L * (t - s)) * ‖ξ‖) ∧
    (∀ z z', ‖Y s t z - Y s t z'‖ ≤ Real.exp (max 1 L * (t - s)) * ‖z - z'‖) := by
  have hT := hK.T_nonneg
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have hF := hK.isC1FieldM s
  have hTs : 0 ≤ T - s := sub_nonneg.2 hsT.2
  set u : V × V → ℝ → V × V := fun z τ => Y s (s + τ) z - noiseInc w T s τ with hu_def
  have hu : ∀ z, ContinuousOn (u z) (Icc 0 (T - s)) ∧ ∀ τ ∈ Icc (0 : ℝ) (T - s),
      u z τ = z + ∫ ρ in (0 : ℝ)..τ, kinH E w T s ρ (u z ρ) :=
    fun z => IsKineticFlow.volterraM hK hY hsT z
  obtain ⟨Φ, hΦ, hΦt⟩ := hF.flow_c1 hTs hu
  set τ : ℝ := t - s with hτdef
  have hτ : τ ∈ Icc (0 : ℝ) (T - s) := ⟨by linarith, by linarith⟩
  obtain ⟨hd, hcont, hcd, hbd⟩ := hΦt τ hτ
  have hYu : ∀ z, Y s t z = u z τ + noiseInc w T s τ := fun z => by
    simp only [hu_def, hτdef, sub_add_cancel, add_sub_cancel]
  have hYfun : Y s t = fun z => u z τ + noiseInc w T s τ := funext hYu
  have hder : ∀ z, HasFDerivAt (Y s t) (Φ z τ) z := fun z => by
    rw [hYfun]; exact (hd z).add_const _
  have hfd : ∀ z, fderiv ℝ (Y s t) z = Φ z τ := fun z => (hder z).fderiv
  refine ⟨?_, fun z => ?_, fun z ξ => ?_, fun z z' => ?_⟩
  · rw [hYfun]; exact hcd.add contDiff_const
  · rw [hfd]; exact hbd z
  · rw [hfd]
    set h : V × V := (0, ξ) with hh
    have hhn : ‖h‖ = ‖ξ‖ := by simp [hh, Prod.norm_def]
    have hΦc := (hΦ z).1
    have hΦe := (hΦ z).2 τ hτ
    have hΦh : Continuous (fun ρ => Φ z ρ h) := hΦc.clm_apply continuous_const
    have hi4 := hF.intvl_comp_on hTs (hu z).1 hΦc hτ
    have hi3 := hF.intvl_apply_on hTs (hu z).1 hΦh hτ
    have hcomm : (∫ ρ in (0 : ℝ)..τ, (kinD DE w T s ρ (u z ρ)).comp (Φ z ρ)) h =
        ∫ ρ in (0 : ℝ)..τ, kinD DE w T s ρ (u z ρ) (Φ z ρ h) := by
      have := (ContinuousLinearMap.apply ℝ (V × V) h).intervalIntegral_comp_comm hi4
      simpa using this.symm
    have hfst : (∫ ρ in (0 : ℝ)..τ, kinD DE w T s ρ (u z ρ) (Φ z ρ h)).1 =
        ∫ ρ in (0 : ℝ)..τ, (Φ z ρ h).2 := by
      have := (ContinuousLinearMap.fst ℝ V V).intervalIntegral_comp_comm hi3
      simp only [ContinuousLinearMap.coe_fst'] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun ρ _ => ?_
      simp [kinD, liftedDeriv_apply]
    have hform : (Φ z τ h).1 = ∫ ρ in (0 : ℝ)..τ, (Φ z ρ h).2 := by
      rw [hΦe, add_apply, hcomm, Prod.fst_add, hfst]
      simp [hh]
    rw [hform]
    have hφ : Continuous (fun ρ => (Φ z ρ h).2) := continuous_snd.comp hΦh
    have hbound : ∀ ρ ∈ Icc (0 : ℝ) τ, ‖(Φ z ρ h).2‖ ≤ Real.exp (max 1 L * τ) * ‖ξ‖ := by
      intro ρ hρ
      have hρ' : ρ ∈ Icc (0 : ℝ) (T - s) := ⟨hρ.1, hρ.2.trans hτ.2⟩
      have h1 : ‖(Φ z ρ h).2‖ ≤ ‖Φ z ρ h‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      calc ‖(Φ z ρ h).2‖ ≤ ‖Φ z ρ h‖ := h1
        _ ≤ ‖Φ z ρ‖ * ‖h‖ := (Φ z ρ).le_opNorm _
        _ ≤ Real.exp (max 1 L * ρ) * ‖ξ‖ := by
            rw [hhn]; exact mul_le_mul_of_nonneg_right ((hΦt ρ hρ').2.2.2 z) (norm_nonneg _)
        _ ≤ Real.exp (max 1 L * τ) * ‖ξ‖ := by
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hρ.2 (le_trans zero_le_one (le_max_left _ _))
    have := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := τ)
      (μ := volume) (f := fun ρ => (Φ z ρ h).2) (g := fun _ => Real.exp (max 1 L * τ) * ‖ξ‖) hτ.1
      (Eventually.of_forall fun ρ hρ => hbound ρ ⟨hρ.1.le, hρ.2⟩) intervalIntegrable_const
    refine this.trans (le_of_eq ?_)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  · have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := Y s t)
      (f' := fun z => Φ z τ) (s := univ) (C := Real.exp (max 1 L * τ))
      (fun x _ => (hder x).hasFDerivWithinAt) (fun x _ => hbd x) convex_univ
      (mem_univ z') (mem_univ z)
    exact this

end KineticRiesz.Impl.Holtsmark
