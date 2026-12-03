import Mathlib
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Frozen.IsCharacteristicFlow
import TerminalFieldCoulomb.Glassey.Classical.SolutionRegularity

/-!
# The characteristic flow of a classical VP solution (graph nodes `vp_regularity`, `char_picard`)

Manuscript the corresponding source passage/the corresponding source passage: the deterministic characteristic `Φ⁰(z) ∈ C([0,T]; ℝ⁶)` of the classical
solution, i.e. the solution of `Ẋ = V`, `V̇ = (K * ρ_t)(X)` from `z`. The source presupposes its
existence and uniqueness (SOURCE_GAP of `char_picard`); we prove both.

* Field regularity (`vp_regularity`, the part used here): for a `C¹` solution with locally
  bounded support, the field `coulombField f t` is Lipschitz in `x` uniformly for `t ∈ [0, T]`
  and continuous in `t` (reviewed `IsC1Bounded.exists_field_lipschitz`,
  `IsC1Bounded.continuousOn_field`), so the time-clamped field `clampField 1 f T` is jointly
  continuous and globally Lipschitz in `x` (`IsC1Bounded.isLipSpaceField_clampField`), hence the
  phase-space characteristic field is an `IsLipField` (`IsLipSpaceField.isLipField`).
* Existence (`char_picard`): the reviewed global flow `IsLipField.flow` (Picard–Lindelöf with a
  Lipschitz radial cut-off and Grönwall), from time `0`, satisfies the integral equations on
  `[0, T]` by the fundamental theorem of calculus (on `[0, T]` the clamped field is the field).
* Uniqueness (`char_picard`): a continuous solution of the integral equations on `[0, T]`
  coincides on `[0, T]` with an everywhere-differentiable curve whose derivative is the
  characteristic field there, so it agrees with the flow by Grönwall uniqueness on a closed
  interval (`IsLipField.eq_flow_of_Icc`).

The normalization is the manuscript's (`c = 1`, `E = K * ρ`), as in the frozen
`IsCharacteristicFlow`. Neither `0 < T` (only `0 ≤ T`) nor the datum hypothesis is needed.
-/

namespace TerminalFieldCoulomb.Wellposed

open Set MeasureTheory TerminalFieldCoulomb.Glassey
open scoped TerminalFieldCoulomb.Glassey

theorem phase_ext {a b : Phase} (h1 : a.pos = b.pos) (h2 : a.vel = b.vel) : a = b :=
  calc a = phase a.pos a.vel := rfl
    _ = phase b.pos b.vel := by rw [h1, h2]
    _ = b := rfl

theorem add_pos' (a b : Phase) : (a + b).pos = a.pos + b.pos := rfl

theorem add_vel' (a b : Phase) : (a + b).vel = a.vel + b.vel := rfl

section Flow

variable {T R : ℝ} {f : ℝ → Phase → ℝ}

/-- The characteristic field of the (time-clamped) VP field is a global Lipschitz field. -/
theorem isLipField_charField_clampField (hB : IsC1Bounded f T R) (hT : 0 ≤ T) :
    IsLipField (charField (clampField 1 f T)) :=
  (hB.isLipSpaceField_clampField hT 1).isLipField

/-- **Existence.** The flow from time `0` of the clamped characteristic field is a characteristic
flow on `[0, T]` in the integral form of the frozen `IsCharacteristicFlow`. -/
theorem isCharacteristicFlow_flow (hB : IsC1Bounded f T R) (hT : 0 ≤ T) :
    IsCharacteristicFlow T f (fun z => (isLipField_charField_clampField hB hT).flow 0 z) := by
  set hb := isLipField_charField_clampField hB hT
  have hE := hB.isLipSpaceField_clampField hT 1
  intro z
  set γ := hb.flow 0 z with hγdef
  have hγc : Continuous γ := hb.continuous_flow 0 z
  have hγ : ∀ t, HasDerivAt γ (charField (clampField 1 f T) t (γ t)) t := hb.hasDerivAt_flow 0 z
  have hX : ∀ t, HasDerivAt (fun r => (γ r).pos) (γ t).vel t := fun t =>
    posL.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hV : ∀ t, HasDerivAt (fun r => (γ r).vel) (clampField 1 f T t (γ t).pos) t := fun t =>
    velL.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hVc : Continuous fun r => (γ r).vel := continuous_vel.comp hγc
  have hFc : Continuous fun r => clampField 1 f T r (γ r).pos :=
    hE.continuous.comp (continuous_id.prodMk (continuous_pos.comp hγc))
  have hγ0 : γ 0 = z := hb.flow_self 0 z
  refine ⟨hγc.continuousOn, fun s hs => ⟨?_, ?_⟩⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hX t)
      (hVc.intervalIntegrable 0 s), hγ0]
    abel
  · have hcongr : ∫ r in (0 : ℝ)..s, coulombField f r (γ r).pos =
        ∫ r in (0 : ℝ)..s, clampField 1 f T r (γ r).pos := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      simp only [clampField_of_mem (⟨hr.1, hr.2.trans hs.2⟩ : r ∈ Icc 0 T), one_smul]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hV t)
      (hFc.intervalIntegrable 0 s), hγ0]
    abel

/-- **Uniqueness.** A continuous solution on `[0, T]` of the integral equations agrees there with
the flow from time `0`. -/
theorem eq_flow_of_isCharacteristicFlow (hB : IsC1Bounded f T R) (hT : 0 ≤ T)
    {Ψ : Phase → ℝ → Phase} (hΨ : IsCharacteristicFlow T f Ψ) (z : Phase) :
    ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = (isLipField_charField_clampField hB hT).flow 0 z s := by
  set hb := isLipField_charField_clampField hB hT
  obtain ⟨hc, hint⟩ := hΨ z
  set ψ := Ψ z
  set cl : ℝ → ℝ := fun s => max 0 (min T s)
  have hcl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  -- the clamped curve, continuous on all of `ℝ`
  have hψc : Continuous (ψ ∘ cl) := hc.comp_continuous hcl (clamp_mem hT)
  set h : ℝ → Phase := fun r => charField (clampField 1 f T) r (ψ (cl r)) with hhdef
  have hhc : Continuous h := hb.continuous.comp (continuous_id.prodMk hψc)
  set Γ : ℝ → Phase := fun s => z + ∫ r in (0 : ℝ)..s, h r
  have hΓ : ∀ s, HasDerivAt Γ (h s) s := fun s =>
    ((hhc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add z
  have hcls : ∀ r ∈ Icc (0 : ℝ) T, ψ (cl r) = ψ r := fun r hr => by
    simp only [cl, clamp_of_mem hr]
  -- `ψ = Γ` on `[0, T]`
  have hψΓ : EqOn ψ Γ (Icc 0 T) := by
    intro s hs
    have hsub : ∀ r ∈ uIcc (0 : ℝ) s, r ∈ Icc (0 : ℝ) T := fun r hr => by
      rw [uIcc_of_le hs.1] at hr; exact ⟨hr.1, hr.2.trans hs.2⟩
    refine phase_ext ?_ ?_
    · rw [(hint s hs).1]
      show _ = (z + ∫ r in (0 : ℝ)..s, h r).pos
      rw [add_pos']
      congr 1
      show _ = posL (∫ r in (0 : ℝ)..s, h r)
      rw [← posL.intervalIntegral_comp_comm (hhc.intervalIntegrable 0 s)]
      refine intervalIntegral.integral_congr fun r hr => ?_
      show (ψ r).vel = (ψ (cl r)).vel
      rw [hcls r (hsub r hr)]
    · rw [(hint s hs).2]
      show _ = (z + ∫ r in (0 : ℝ)..s, h r).vel
      rw [add_vel']
      congr 1
      show _ = velL (∫ r in (0 : ℝ)..s, h r)
      rw [← velL.intervalIntegral_comp_comm (hhc.intervalIntegrable 0 s)]
      refine intervalIntegral.integral_congr fun r hr => ?_
      show coulombField f r (ψ r).pos = clampField 1 f T r (ψ (cl r)).pos
      rw [hcls r (hsub r hr), clampField_of_mem (hsub r hr), one_smul]
  have hderiv : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt ψ (charField (clampField 1 f T) s (ψ s)) (Icc 0 T) s := by
    intro s hs
    have := ((hΓ s).hasDerivWithinAt (s := Icc 0 T)).congr_of_mem hψΓ hs
    simpa only [hhdef, hcls s hs] using this
  have h0 : ψ 0 = z := by
    have hs0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    refine phase_ext ?_ ?_
    · rw [(hint 0 hs0).1, intervalIntegral.integral_same, add_zero]
    · rw [(hint 0 hs0).2, intervalIntegral.integral_same, add_zero]
  exact hb.eq_flow_of_Icc ⟨le_rfl, hT⟩ hderiv h0

end Flow

/-- **Existence and uniqueness of the characteristic flow** (frozen
`exists_unique_characteristicFlow`). -/
theorem exists_unique_characteristicFlow_main (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ)
    (_hf₀ : IsAdmissibleDatum f₀) (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) :
    ∃ Φ : Phase → ℝ → Phase, IsCharacteristicFlow T f Φ ∧
      ∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ →
        ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s := by
  obtain ⟨R, hR⟩ := hfs T
  have hB : IsC1Bounded f T R := ⟨hf.1, hR⟩
  exact ⟨_, isCharacteristicFlow_flow hB hT.le,
    fun Ψ hΨ z => eq_flow_of_isCharacteristicFlow hB hT.le hΨ z⟩

end TerminalFieldCoulomb.Wellposed
