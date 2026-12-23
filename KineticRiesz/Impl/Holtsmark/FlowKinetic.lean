module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric
public import KineticRiesz.Impl.Holtsmark.FlowDiff
public import KineticRiesz.Impl.Holtsmark.FlowField

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowKinetic.lean, source sha256 84565c4e8681d22b038bb90c990f4ee69f086d595de83f2b1ca19eb3cc58b378.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: the prescribed kinetic flow, its characterisation and C¹ dependence on the initial phase

`IsKineticFlow E w T Y` says that `Y s t z` is the pathwise (additive-noise) kinetic flow of the
field `E` from phase `z` at time `s` to time `t`, for the fixed continuous noise path `w`
(the noise increment is `w t - w s`; a constant like `√(2ν)` is absorbed into `w`):
`x(t) = z.1 + ∫_s^t v`, `v(t) = z.2 + ∫_s^t E r (x r) dr + (w t - w s)`.

* `exists_kineticFlow`: existence of such a `Y`.
* `kineticFlow_c1` (EXT-FlowDifferentiability): `Y s t` is `C¹`, the Jacobian is bounded by
  `exp(max 1 L · τ)`, `|D_v X^t| ≤ τ exp(max 1 L · τ)`, and the dependence is Lipschitz.
All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval NNReal

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pathwise kinetic flow from `(s, z)`, given as a path `y`. -/
@[expose] def IsKineticPath (E : ℝ → V → V) (w : ℝ → V) (T s : ℝ) (z : V × V) (y : ℝ → V × V) : Prop :=
  ContinuousOn y (Icc s T) ∧ ∀ t ∈ Icc s T,
    y t = (z.1 + ∫ r in s..t, (y r).2, z.2 + (∫ r in s..t, E r (y r).1) + (w t - w s))

/-- The prescribed kinetic flow `Y s t z` of the field `E` with fixed noise path `w` on `[0,T]`. -/
@[expose] def IsKineticFlow (E : ℝ → V → V) (w : ℝ → V) (T : ℝ) (Y : ℝ → ℝ → V × V → V × V) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) T, ∀ z : V × V, IsKineticPath E w T s z (fun t => Y s t z)

section Bridge

variable [CompleteSpace V] {E : ℝ → V → V} {w : ℝ → V} {T s₀ : ℝ}

lemma noiseInc_of_mem {τ : ℝ} (hτ : s₀ + τ ∈ Icc (0 : ℝ) T) :
    noiseInc w T s₀ τ = (0, w (s₀ + τ) - w s₀) := by
  simp [noiseInc, clamp_eq hτ]

/-- Equivalence between the kinetic path equation and the Volterra equation for `u = y - n`. -/
lemma kin_equiv (hs : s₀ ∈ Icc (0 : ℝ) T)
    (hEc : ContinuousOn (fun p : ℝ × V => E p.1 p.2) (Icc 0 T ×ˢ univ))
    {z : V × V} {y u : ℝ → V × V}
    (hyu : ∀ τ ∈ Icc (0 : ℝ) (T - s₀), y (s₀ + τ) = u τ + noiseInc w T s₀ τ)
    (hcy : ContinuousOn y (Icc s₀ T)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (T - s₀)) :
    (u τ = z + ∫ ρ in (0 : ℝ)..τ, kinH E w T s₀ ρ (u ρ)) ↔
      y (s₀ + τ) = (z.1 + ∫ r in s₀..(s₀ + τ), (y r).2,
        z.2 + (∫ r in s₀..(s₀ + τ), E r (y r).1) + (w (s₀ + τ) - w s₀)) := by
  have hmemT : ∀ ρ ∈ Icc (0 : ℝ) τ, s₀ + ρ ∈ Icc (0 : ℝ) T := fun ρ hρ =>
    ⟨add_nonneg hs.1 hρ.1, by linarith [hρ.2, hτ.2]⟩
  have hshift : ContinuousOn (fun ρ => y (s₀ + ρ)) (Icc 0 τ) :=
    hcy.comp (by fun_prop : Continuous fun ρ : ℝ => s₀ + ρ).continuousOn
      (fun ρ hρ => ⟨by linarith [hρ.1, hs.1], by linarith [hρ.2, hτ.2]⟩)
  have hint2 : ContinuousOn (fun ρ => (y (s₀ + ρ)).2) (Icc 0 τ) :=
    continuous_snd.comp_continuousOn hshift
  have hint1 : ContinuousOn (fun ρ => E (s₀ + ρ) (y (s₀ + ρ)).1) (Icc 0 τ) := by
    refine hEc.comp ((continuousOn_const.add continuousOn_id).prodMk
      (continuous_fst.comp_continuousOn hshift)) (fun ρ hρ => ⟨hmemT ρ hρ, mem_univ _⟩)
  have hker : ∀ ρ ∈ Icc (0 : ℝ) τ, kinH E w T s₀ ρ (u ρ) =
      ((y (s₀ + ρ)).2, E (s₀ + ρ) (y (s₀ + ρ)).1) := by
    intro ρ hρ
    have hρ' : ρ ∈ Icc (0 : ℝ) (T - s₀) := ⟨hρ.1, hρ.2.trans hτ.2⟩
    simp only [kinH, liftedField]
    rw [← hyu ρ hρ', clamp_eq (hmemT ρ hρ)]
  have hI : ∫ ρ in (0 : ℝ)..τ, kinH E w T s₀ ρ (u ρ) =
      (∫ r in s₀..(s₀ + τ), (y r).2, ∫ r in s₀..(s₀ + τ), E r (y r).1) := by
    have hτ0 : 0 ≤ τ := hτ.1
    have e : ∫ ρ in (0 : ℝ)..τ, kinH E w T s₀ ρ (u ρ) =
        ∫ ρ in (0 : ℝ)..τ, ((y (s₀ + ρ)).2, E (s₀ + ρ) (y (s₀ + ρ)).1) :=
      intervalIntegral.integral_congr fun ρ hρ => by
        rw [uIcc_of_le hτ0] at hρ; exact hker ρ hρ
    rw [e, intervalIntegral_prodMk
      (hint2.intervalIntegrable_of_Icc hτ0) (hint1.intervalIntegrable_of_Icc hτ0)]
    have c1 := intervalIntegral.integral_comp_add_left (fun r => (y r).2) (a := 0) (b := τ) s₀
    have c2 := intervalIntegral.integral_comp_add_left (fun r => E r (y r).1) (a := 0) (b := τ) s₀
    simp only [add_zero] at c1 c2
    rw [c1, c2]
  rw [hI]
  have hmem : s₀ + τ ∈ Icc (0 : ℝ) T := hmemT τ ⟨hτ.1, le_rfl⟩
  have hy := hyu τ hτ
  rw [noiseInc_of_mem hmem] at hy
  constructor
  · intro h
    rw [hy, h]
    ext <;> simp
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [hy] at h1 h2
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext
    · simpa using h1
    · simpa using add_right_cancel h2

end Bridge

/-- The paper's hypotheses on a prescribed field (TeX 1456): `E` continuous (jointly) on
`[0,T] × V`, `C¹` in the space variable with derivative `DE` jointly continuous on `[0,T] × V`
and `sup_r ‖D_x E(r)‖_∞ ≤ L`, and a fixed continuous noise path `w` on `[0,T]`. -/
structure IsKineticField (E : ℝ → V → V) (DE : ℝ → V → V →L[ℝ] V) (w : ℝ → V) (T L : ℝ) :
    Prop where
  T_nonneg : 0 ≤ T
  cont : ContinuousOn (fun p : ℝ × V => E p.1 p.2) (Icc 0 T ×ˢ univ)
  hasDeriv : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E r) (DE r x) x
  dcont : ContinuousOn (fun p : ℝ × V => DE p.1 p.2) (Icc 0 T ×ˢ univ)
  bound : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖DE r x‖ ≤ L
  noise_cont : ContinuousOn w (Icc 0 T)

variable [CompleteSpace V] {E : ℝ → V → V} {DE : ℝ → V → V →L[ℝ] V} {w : ℝ → V} {T L : ℝ}

lemma IsKineticField.isC1Field (hK : IsKineticField E DE w T L) (s₀ : ℝ) :
    IsC1Field (kinH E w T s₀) (kinD DE w T s₀) (max 1 L) :=
  isC1Field_kin hK.T_nonneg hK.cont hK.hasDeriv hK.dcont hK.bound hK.noise_cont

/-- **Existence** of the prescribed kinetic flow (Picard iteration; the field is globally
Lipschitz in the phase with constant `max 1 L`). -/
theorem exists_kineticFlow (hK : IsKineticField E DE w T L) :
    ∃ Y : ℝ → ℝ → V × V → V × V, IsKineticFlow E w T Y := by
  have hT := hK.T_nonneg
  have hex : ∀ (s : ℝ) (z : V × V), ∃ y : ℝ → V × V,
      s ∈ Icc (0 : ℝ) T → IsKineticPath E w T s z y := by
    intro s z
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · have hF := hK.isC1Field s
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

/-- Reduction of a kinetic flow to the abstract Volterra form (for the shifted time `τ = t - s`). -/
lemma IsKineticFlow.volterra (hK : IsKineticField E DE w T L) {Y : ℝ → ℝ → V × V → V × V}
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

/-- **EXT-FlowDifferentiability** (TeX 1456, 1503-1504; consumers 1567-1568, 1766-1771, 1829,
2872-2873).  For the prescribed kinetic flow `Y` of a field `E` that is continuous in time, `C¹` in
space with `‖D_x E‖ ≤ L`, and a fixed continuous noise path, on a finite-dimensional space:
for `0 ≤ s ≤ t ≤ T`, with `τ = t - s` and `C_T = exp (max 1 L * T)`,
* `Y s t` is `C¹` in the initial phase;
* the Jacobian is bounded: `‖D Y s t z‖ ≤ exp (max 1 L * τ) ≤ C_T`;
* `‖D_v X^t ξ‖ ≤ τ exp (max 1 L * τ) ‖ξ‖ ≤ C_T τ ‖ξ‖` (`X^t` the position component);
* Lipschitz dependence on the starting phase. -/
theorem kineticFlow_c1 [ProperSpace V] (hK : IsKineticField E DE w T L)
    {Y : ℝ → ℝ → V × V → V × V} (hY : IsKineticFlow E w T Y) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) :
    ContDiff ℝ 1 (Y s t) ∧
    (∀ z, ‖fderiv ℝ (Y s t) z‖ ≤ Real.exp (max 1 L * (t - s))) ∧
    (∀ z (ξ : V), ‖(fderiv ℝ (Y s t) z (0, ξ)).1‖ ≤
        (t - s) * Real.exp (max 1 L * (t - s)) * ‖ξ‖) ∧
    (∀ z z', ‖Y s t z - Y s t z'‖ ≤ Real.exp (max 1 L * (t - s)) * ‖z - z'‖) := by
  have hT := hK.T_nonneg
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have hF := hK.isC1Field s
  have hTs : 0 ≤ T - s := sub_nonneg.2 hsT.2
  set u : V × V → ℝ → V × V := fun z τ => Y s (s + τ) z - noiseInc w T s τ with hu_def
  have hu : ∀ z, ContinuousOn (u z) (Icc 0 (T - s)) ∧ ∀ τ ∈ Icc (0 : ℝ) (T - s),
      u z τ = z + ∫ ρ in (0 : ℝ)..τ, kinH E w T s ρ (u z ρ) := fun z => IsKineticFlow.volterra hK hY hsT z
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
    -- first component of the first variation applied to `(0, ξ)`
    set h : V × V := (0, ξ) with hh
    have hhn : ‖h‖ = ‖ξ‖ := by simp [hh, Prod.norm_def]
    have hAc : ∀ z, ContinuousOn (fun ρ => kinD DE w T s ρ (u z ρ)) (Icc 0 (T - s)) := fun z =>
      hF.continuousOn_comp_D (hu z).1
    have hΦc := (hΦ z).1
    have hΦe := (hΦ z).2 τ hτ
    have hΦh : ContinuousOn (fun ρ => Φ z ρ h) (Icc 0 (T - s)) := hΦc.clm_apply continuousOn_const
    have hi4 := intervalIntegrable_of_continuousOn_Icc ((hAc z).clm_comp hΦc) hτ
    have hi3 := intervalIntegrable_of_continuousOn_Icc ((hAc z).clm_apply hΦh) hτ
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
    have hφ : ContinuousOn (fun ρ => (Φ z ρ h).2) (Icc 0 (T - s)) :=
      continuous_snd.comp_continuousOn hΦh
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
    have hint : IntervalIntegrable (fun ρ => (Φ z ρ h).2) volume 0 τ :=
      intervalIntegrable_of_continuousOn_Icc hφ hτ
    have := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := τ)
      (μ := volume) (f := fun ρ => (Φ z ρ h).2) (g := fun _ => Real.exp (max 1 L * τ) * ‖ξ‖) hτ.1
      (Eventually.of_forall fun ρ hρ => hbound ρ ⟨hρ.1.le, hρ.2⟩) intervalIntegrable_const
    refine this.trans (le_of_eq ?_)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  · have h1 := flow_lip_z hF hu z z' τ hτ
    have e : Y s t z - Y s t z' = u z τ - u z' τ := by
      rw [hYu z, hYu z']; abel
    rw [e, mul_comm]; exact h1

end KineticRiesz.Impl.Holtsmark
