module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2
public import KineticRiesz.Impl.LaneAH.LemEstHierBounds

/-!
# lem:est LE-8d, part 2 (lane AH, helper for lane A): the flow hierarchy `le8d_hier`

Proves `LE8d_hier` (statement byte-copied from Workers/A/shared/LE8d_hier.lean.txt, sha256 790b6d95; the only
addition is the `@[expose]` attribute line above the `def`, so that importers can unfold it).
Route: the backward map `Y t 0` is the time-`t` map of the reversed field `r ↦ -H (t - r)` run on `[0,t]`
(`reversed_solution`); `hier_core` applies the part-1 bounds to it; the constant `3 * exp (5 * L * T)` is
monotone in the horizon.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace KineticRiesz.Impl.LaneAH.LemEstHier

open KineticRiesz.Impl.Holtsmark

section Core

theorem hier_core {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
    [BorelSpace B] [FiniteDimensional ℝ B] [CompleteSpace B] {Hh : ℝ → B → B}
    {Dh : ℝ → B → B →L[ℝ] B} {Dh2 : ℝ → B → B →L[ℝ] (B →L[ℝ] B)} {L L2 t b a₂ a₃ : ℝ}
    {u : B → ℝ → B} (hF : IsC1FieldM Hh Dh L) (h2 : IsC2DerivM Dh Dh2 L2) (ht : 0 ≤ t)
    (hb : 1 ≤ b) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hd2 : ∀ r ∈ Icc (0 : ℝ) t, ∀ y, ‖Dh2 r y‖ ≤ a₂ * Real.exp (b * (t - r)))
    (hd3 : ∀ r ∈ Icc (0 : ℝ) t, ∀ y y', ‖Dh2 r y - Dh2 r y'‖ ≤
      a₃ * Real.exp (2 * b * (t - r)) * ‖y - y'‖)
    (hu : ∀ z, Continuous (u z) ∧
      ∀ τ ∈ Icc (0 : ℝ) t, u z τ = z + ∫ s in (0 : ℝ)..τ, Hh s (u z s)) :
    ContDiff ℝ 2 (fun z => u z t) ∧
    (∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => u z t)) z‖ ≤
      3 * Real.exp (5 * L * t) * a₂ * Real.exp (b * t) / b) ∧
    ∀ z z', ‖fderiv ℝ (fderiv ℝ (fun z => u z t)) z - fderiv ℝ (fderiv ℝ (fun z => u z t)) z'‖ ≤
      3 * Real.exp (5 * L * t) * (a₃ + a₂ ^ 2) * Real.exp (2 * b * t) / b * ‖z - z'‖ := by
  have hL := hF.L_nonneg
  have hb0 : 0 < b := by linarith
  obtain ⟨Φ, Ψ, hΦ, hΨ, hmain⟩ := hF.flow_c2 h2 ht (u := u)
    (fun z => ⟨(hu z).1.continuousOn, (hu z).2⟩)
  have S : Setup Hh Dh Dh2 L t b a₂ a₃ u Φ Ψ :=
    ⟨hF, ht, hb, ha₂, ha₃, h2.hasDeriv, hd2, hd3, fun z => (hu z).1,
      fun z z' ρ hρ => flow_lip_zM hF hu z z' ρ hρ, fun z => (hΦ z).1, fun z => (hΦ z).2,
      fun z ρ hρ => (hmain ρ hρ).2.2.2.2.2.1 z, fun z => (hΨ z).1,
      fun z ρ hρ k h => (hΨ z).2.2.1 ρ hρ k h, fun z ρ hρ k h => (hΨ z).2.2.2 ρ hρ k h⟩
  have htt : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  obtain ⟨hd, hdΦ, -, -, hc2, -, -⟩ := hmain t htt
  have hfd : fderiv ℝ (fun z => u z t) = fun z => Φ z t := funext fun z => (hd z).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z => u z t)) = fun z => Ψ z t := by
    rw [hfd]; funext z; exact (hdΦ z).fderiv
  have hE1 : 1 ≤ Real.exp (L * t) := Real.one_le_exp (mul_nonneg hL ht)
  have hE5 : Real.exp (5 * L * t) = Real.exp (L * t) ^ 5 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE3 : Real.exp (L * t) ^ 3 ≤ 3 * Real.exp (5 * L * t) := by
    have h35 : Real.exp (L * t) ^ 3 ≤ Real.exp (L * t) ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
    have h50 : 0 ≤ Real.exp (L * t) ^ 5 := by positivity
    rw [hE5]; linarith
  refine ⟨hc2, fun z => ?_, fun z z' => ?_⟩
  · rw [hfd2]
    show ‖Ψ z t‖ ≤ _
    have hC : 0 ≤ 3 * Real.exp (5 * L * t) * a₂ * Real.exp (b * t) / b := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun k => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    calc ‖Ψ z t k h‖ ≤ Real.exp (L * t) ^ 3 * a₂ * Real.exp (b * t) / b * (‖k‖ * ‖h‖) :=
          S.psi_bound z k h t htt
      _ ≤ 3 * Real.exp (5 * L * t) * a₂ * Real.exp (b * t) / b * (‖k‖ * ‖h‖) := by gcongr
      _ = _ := by ring
  · rw [hfd2]
    show ‖Ψ z t - Ψ z' t‖ ≤ _
    have hC : 0 ≤ 3 * Real.exp (5 * L * t) * (a₃ + a₂ ^ 2) * Real.exp (2 * b * t) / b *
        ‖z - z'‖ := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun k => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have e : ((Ψ z t - Ψ z' t) k) h = Ψ z t k h - Ψ z' t k h := rfl
    rw [e]
    calc ‖Ψ z t k h - Ψ z' t k h‖ ≤ 3 * Real.exp (L * t) ^ 5 * (a₃ + a₂ ^ 2) *
          Real.exp (2 * b * t) / b * ‖z - z'‖ * (‖k‖ * ‖h‖) := S.dpsi_bound z z' k h t htt
      _ = _ := by rw [hE5]; ring

end Core

section Final

/-- The reversed flow of `H` from base time `t`, as a continuous family on `[0,t]` (time clamped). -/
theorem reversed_solution {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {H : ℝ → B → B}
    {T : ℝ} {Y : ℝ → ℝ → B → B} (hY : IsFlowOf H T Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : B) :
    Continuous (fun ρ : ℝ => Y t (t - max 0 (min ρ t)) z) ∧
      ∀ τ ∈ Icc (0 : ℝ) t, Y t (t - max 0 (min τ t)) z =
        z + ∫ s in (0 : ℝ)..τ, (fun r y => -H (t - r) y) s (Y t (t - max 0 (min s t)) z) := by
  have hcl : ∀ ρ : ℝ, max 0 (min ρ t) ∈ Icc (0 : ℝ) t := clamp_mem ht.1
  refine ⟨?_, fun τ hτ => ?_⟩
  · refine (hY t ht z).1.comp_continuous (by fun_prop) (fun ρ => ?_)
    exact ⟨by linarith [(hcl ρ).2], by linarith [(hcl ρ).1, ht.2]⟩
  · have hτT : t - τ ∈ Icc (0 : ℝ) T := ⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩
    rw [clamp_eq hτ, (hY t ht z).2 (t - τ) hτT]
    congr 1
    have e1 : ∫ s in (0 : ℝ)..τ, (fun r y => -H (t - r) y) s (Y t (t - max 0 (min s t)) z) =
        ∫ s in (0 : ℝ)..τ, -H (t - s) (Y t (t - s) z) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hτ.1] at hs
      simp only [clamp_eq (⟨hs.1, hs.2.trans hτ.2⟩ : s ∈ Icc (0 : ℝ) t)]
    rw [e1, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun r => H r (Y t r z)) t, intervalIntegral.integral_symm]
    simp

end Final

end KineticRiesz.Impl.LaneAH.LemEstHier

open Set
open KineticRiesz.Impl.Holtsmark

@[expose]
def LE8d_hier : Prop :=
  ∀ (L T : ℝ), 0 ≤ L → 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
      [FiniteDimensional ℝ B] [CompleteSpace B]
      (H : ℝ → B → B) (D : ℝ → B → B →L[ℝ] B) (D2 : ℝ → B → B →L[ℝ] (B →L[ℝ] B)) (L2 : ℝ)
      (Y : ℝ → ℝ → B → B) (b a₂ a₃ : ℝ), 1 ≤ b → 0 ≤ a₂ → 0 ≤ a₃ →
      IsC1FieldM H D L → IsC2DerivM D D2 L2 → IsFlowOf H T Y →
      (∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖D2 u y‖ ≤ a₂ * Real.exp (b * u)) →
      (∀ u ∈ Icc (0 : ℝ) T, ∀ y y', ‖D2 u y - D2 u y'‖ ≤ a₃ * Real.exp (2 * b * u) * ‖y - y'‖) →
      ∀ t ∈ Icc (0 : ℝ) T,
        ContDiff ℝ 2 (Y t 0) ∧
        (∀ z, ‖fderiv ℝ (fderiv ℝ (Y t 0)) z‖ ≤ C * a₂ * Real.exp (b * t) / b) ∧
        ∀ z z', ‖fderiv ℝ (fderiv ℝ (Y t 0)) z - fderiv ℝ (fderiv ℝ (Y t 0)) z'‖ ≤
          C * (a₃ + a₂ ^ 2) * Real.exp (2 * b * t) / b * ‖z - z'‖

/-- **LE-8d.** The flow hierarchy for the backward maps, with exponential envelopes in time. -/
theorem le8d_hier : LE8d_hier := by
  intro L T hL hT
  refine ⟨3 * Real.exp (5 * L * T), by positivity, ?_⟩
  intro B _ _ _ _ _ _ H D D2 L2 Y b a₂ a₃ hb ha₂ ha₃ hF h2 hY hd2 hd3 t ht
  have hb0 : 0 < b := by linarith
  have hrs := fun z => KineticRiesz.Impl.LaneAH.LemEstHier.reversed_solution hY ht z
  have hd2' : ∀ r ∈ Icc (0 : ℝ) t, ∀ y, ‖-D2 (t - r) y‖ ≤ a₂ * Real.exp (b * (t - r)) := by
    intro r hr y
    exact (norm_neg (D2 (t - r) y)).le.trans
      (hd2 (t - r) ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩ y)
  have hd3' : ∀ r ∈ Icc (0 : ℝ) t, ∀ y y', ‖-D2 (t - r) y - -D2 (t - r) y'‖ ≤
      a₃ * Real.exp (2 * b * (t - r)) * ‖y - y'‖ := by
    intro r hr y y'
    have := hd3 (t - r) ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩ y y'
    rw [neg_sub_neg, norm_sub_rev (D2 (t - r) y') (D2 (t - r) y)]
    exact this
  obtain ⟨hc2, hb1, hb2⟩ := KineticRiesz.Impl.LaneAH.LemEstHier.hier_core
    (Hh := fun r y => -H (t - r) y) (Dh := fun r y => -D (t - r) y)
    (Dh2 := fun r y => -D2 (t - r) y) (u := fun z ρ => Y t (t - max 0 (min ρ t)) z)
    (hF.reverse t) (h2.reverse t) ht.1 hb ha₂ ha₃ hd2' hd3' hrs
  have hY0 : Y t 0 = fun z => Y t (t - max 0 (min t t)) z := by
    funext z; simp [min_self, max_eq_right ht.1]
  have hexp : Real.exp (5 * L * t) ≤ Real.exp (5 * L * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  rw [hY0]
  refine ⟨hc2, fun z => (hb1 z).trans ?_, fun z z' => (hb2 z z').trans ?_⟩
  · gcongr
  · gcongr
