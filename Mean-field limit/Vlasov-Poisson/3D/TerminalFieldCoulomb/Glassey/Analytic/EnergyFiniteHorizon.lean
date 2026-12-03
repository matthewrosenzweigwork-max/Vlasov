import Mathlib
import TerminalFieldCoulomb.Glassey.Analytic.EnergyBounds

/-!
# Finite-horizon form of the energy bound (conditional helper)

Companion to `EnergyBounds.lean` (kept separate: that file is under review).  The unproved
energy conservation `hcons` is an explicit hypothesis here.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

open TerminalFieldCoulomb

/-- Finite-horizon core: the `5/3`-norm bound from a kinetic-energy bound, for `IsC1Bounded F T R`,
`0 ≤ F ≤ A` on `[0,T]`, at a fixed time `t ∈ [0,T]`. -/
theorem lp53_le_of_kin {F : ℝ → Phase → ℝ} {T R A : ℝ} (hb : IsC1Bounded F T R) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hpos : ∀ z, 0 ≤ F t z) (hsup : ∀ z, F t z ≤ A) :
    ∫ y : Space, |spatialDensity F t y| ^ (5 / 3 : ℝ) ≤
      (4 * Real.pi / 3 + 1) ^ (5 / 3 : ℝ) * A ^ (2 / 3 : ℝ) * kinEnergy F t := by
  have hHc : Continuous (fun z : Phase => ‖Phase.vel z‖ ^ 2 * F t z) := by
    have hv : Continuous (fun z : Phase => Phase.vel z) :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).continuous
    exact (hv.norm.pow 2).mul (continuous_slice hb ht)
  have hHs : HasCompactSupport (fun z : Phase => ‖Phase.vel z‖ ^ 2 * F t z) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Phase) (2 * R)) (fun z hz => ?_)
    have : F t z = 0 := eq_zero_of_norm_gt hb ht (by simpa using hz)
    simp [this]
  obtain ⟨-, hEint, hfub⟩ := integral_phase_eq hHc hHs
  have hg : ∀ x, Integrable (fun v => F t (phase x v)) := integrable_slice hb ht
  have hg2 : ∀ x, Integrable (fun v => ‖v‖ ^ 2 * F t (phase x v)) := by
    intro x
    refine (((continuous_norm (E := Space)).pow 2).mul ((continuous_slice hb ht).comp
      (continuous_phase_snd x))).integrable_of_hasCompactSupport (μ := (volume : Measure Space))
      (HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) (fun v hv => ?_))
    have : F t (phase x v) = 0 := by
      by_contra hne; exact hv (by simpa using (hb.support t ht x v hne).2)
    simp [this]
  have hE' : Integrable (fun x : Space => ∫ v : Space, ‖v‖ ^ 2 * F t (phase x v)) :=
    hEint.congr (Filter.Eventually.of_forall (fun x => rfl))
  have key := integral_density_pow_le (fun x v => F t (phase x v)) (A := A)
    (fun x v => hpos _) (fun x v => hsup _) hg hg2 hE'
  have hk : kinEnergy F t = ∫ x : Space, ∫ v : Space, ‖v‖ ^ 2 * F t (phase x v) := by
    unfold kinEnergy; rw [hfub]; rfl
  rw [hk]
  exact key

/-- **Finite-horizon conditional helper for `g_energy`** (shape of the classical lane's UPDATE 4).
`Ekin` depends only on `F₀`.  Unproved inputs, explicit hypotheses:
`hpos`, `hsup` (`0 ≤ F ≤ sup F₀` on `[0,T]`: transport along characteristics, classical lane) and
`hcons` (conservation of `∬|v|²F + ∫|E|²` on `[0,T]`, (4.10)–(4.15), NOT proved here).
The PDE hypothesis `_hpde` is carried for shape fidelity; it is only needed for `hcons`. -/
theorem energy_bounds_finite_horizon_of_conservation :
    ∃ Ekin : (Phase → ℝ) → ℝ, ∀ (F₀ : Phase → ℝ) (F : ℝ → Phase → ℝ) (T : ℝ),
      (∀ z, 0 ≤ F₀ z) → ContDiff ℝ 1 F₀ → HasCompactSupport F₀ → 0 ≤ T →
      ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) → F 0 = F₀ →
      (∃ R, ∀ t ∈ Icc 0 T, ∀ x v, F t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) →
      (∀ t ∈ Icc 0 T, ∀ x v,
        fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
          (1, phase v ((1 / (4 * Real.pi)) • coulombField F t x)) = 0) →
      (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ F t z) →
      (∀ t ∈ Icc 0 T, ∀ z, F t z ≤ sSup (Set.range F₀)) →
      (∀ t ∈ Icc 0 T, kinEnergy F t + fieldEnergy F t = kinEnergy F 0 + fieldEnergy F 0) →
      ∀ t ∈ Icc 0 T, kinEnergy F t ≤ Ekin F₀ ∧
        ∫ y : Space, |spatialDensity F t y| ^ (5 / 3 : ℝ) ≤ Ekin F₀ := by
  refine ⟨fun F₀ =>
    max (kinEnergy (fun _ => F₀) 0 + fieldEnergy (fun _ => F₀) 0)
      ((4 * Real.pi / 3 + 1) ^ (5 / 3 : ℝ) * (sSup (Set.range F₀)) ^ (2 / 3 : ℝ) *
        (kinEnergy (fun _ => F₀) 0 + fieldEnergy (fun _ => F₀) 0)), ?_⟩
  intro F₀ F T _hF0 _hC1 _hcs hT hF hF0eq hsupp _hpde hpos hsup hcons t ht
  obtain ⟨R, hR⟩ := hsupp
  have hb : IsC1Bounded F T R := ⟨hF, hR⟩
  set A : ℝ := sSup (Set.range F₀) with hA
  set E0 : ℝ := kinEnergy (fun _ => F₀) 0 + fieldEnergy (fun _ => F₀) 0 with hE0
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hE0F : kinEnergy F 0 + fieldEnergy F 0 = E0 := by
    simp only [hE0, kinEnergy, fieldEnergy, hF0eq, coulombField, spatialDensity]
  have hkin : kinEnergy F t ≤ E0 := by
    have := hcons t ht; have := fieldEnergy_nonneg F t; linarith
  have hA0 : 0 ≤ A := (hpos 0 h0T 0).trans (hsup 0 h0T 0)
  have hC0 : 0 ≤ (4 * Real.pi / 3 + 1) ^ (5 / 3 : ℝ) * A ^ (2 / 3 : ℝ) := by positivity
  refine ⟨hkin.trans (le_max_left _ _), ?_⟩
  have h := lp53_le_of_kin hb ht (hpos t ht) (hsup t ht)
  refine h.trans ?_
  calc _ ≤ (4 * Real.pi / 3 + 1) ^ (5 / 3 : ℝ) * A ^ (2 / 3 : ℝ) * E0 :=
        mul_le_mul_of_nonneg_left hkin hC0
    _ ≤ _ := le_max_right _ _

end TerminalFieldCoulomb.Glassey.Analytic
