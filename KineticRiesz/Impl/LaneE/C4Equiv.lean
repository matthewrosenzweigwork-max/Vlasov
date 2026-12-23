module

public import KineticRiesz.Impl.LaneE.C4Traj
public import KineticRiesz.Impl.LaneA.LemEstRot
public import KineticRiesz.Impl.LaneH.RemStab.PhaseField
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.phaseRotation

/-!
# th:main approximation chain, C4.2 node H2.eq: flow equivariance (source l.5364-5366, 5381-5382)

"Invariance makes the subspace `x^(k) = v^(k) = 0` invariant under the flow in both time directions." Ruling (A's review
479ba0ce): the flow equivariance `Φ_t(O_α z) = O_α Φ_t(z)` is E's, inside H2. Here: uniform Lipschitz phase field of a smooth
solution (`phaseField_lip_of_smooth`, also discharging `hV` of C4Unif/C4Exit/C4Facts), field equivariance for invariant
densities (`field_rot_eq`, from A's staged LemEst.rieszFieldSmooth_rot) and `flow_rot_equivariant` (invariance of `f_t` from
A's staged LemEst.smoothSol_rot_invariant at the consumer).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped NNReal

variable {d : ℕ}

/-- The phase field `(v, E_t(x))` of a smooth solution is Lipschitz uniformly on `[0,b]` (discharges `hV` of
unif_le / exit_excl / cut_facts). Route: LaneH.RemStab.perturbed_phaseField with no external field. -/
theorem phaseField_lip_of_smooth {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) b,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f t) z.1)) := by
  obtain ⟨K, hK, -⟩ := LaneH.RemStab.perturbed_phaseField (κ := 1) (H := fun _ _ => (0 : Pos d))
    (KH := 0) hs (LaneH.RemStab.perturbed_of_smooth hf) (fun _ _ => LipschitzWith.const 0)
    (fun _ => continuousOn_const)
  refine ⟨K, fun t ht => ?_⟩
  have := hK t ht
  simpa only [one_smul, add_zero] using this

/-- Equivariance of the field of a rotation-invariant density: `E(O_α x) = O_α E(x)` (from A's
LemEst.rieszFieldSmooth_rot). -/
theorem field_rot_eq {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {g : Phase d → ℝ}
    (hinv : ∀ α z, g (phaseRotation q hq α z) = g z) (α : Fin q → ℝ) (x : Pos d) :
    rieszFieldSmooth s g (planeRotation q hq α x) =
      planeRotation q hq α (rieszFieldSmooth s g x) := by
  have h := LaneA.LemEst.rieszFieldSmooth_rot s q hq α g x
  simp only [hinv] at h
  have key : ∀ y, planeRotation q hq α (planeRotation q hq (-α) y) = y := fun y => by
    rw [← LaneA.LemEst.rotLIE_symm_apply, ← LaneA.LemEst.rotLIE_apply]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  rw [h, key]

/-- H2 input (A's ruling: E owns it): flow equivariance `Φ_t(O_α z) = O_α Φ_t(z)` for a rotation-invariant smooth
solution. Both sides solve the characteristic ODE of the same Lipschitz phase field from `O_α z` (field equivariance), so
they coincide by C4Traj.traj_dist_int with `δ = 0`. -/
theorem flow_rot_equivariant {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {q : ℕ}
    {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    (hinv : ∀ t ∈ Icc (0 : ℝ) b, ∀ α z, f t (phaseRotation q hq α z) = f t z)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ α z, Φ t (phaseRotation q hq α z) = phaseRotation q hq α (Φ t z) := by
  obtain ⟨K, hK⟩ := phaseField_lip_of_smooth hs hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  intro t ht α z
  have hder : ∀ y, ∀ u ∈ Icc (0 : ℝ) b, HasDerivWithinAt (fun r => Φ r y)
      ((fun u (w : Phase d) => (w.2, rieszFieldSmooth s (f u) w.1)) u (Φ u y)) (Icc 0 b) u :=
    fun y u hu => by simpa only [one_smul, add_zero] using hΦ'.2 y u hu
  set O : Phase d →L[ℝ] Phase d :=
    (LaneA.LemEst.phRot q hq α).toLinearIsometry.toContinuousLinearMap with hO
  have hOapp : ∀ y, O y = phaseRotation q hq α y := fun y => rfl
  have hφ : ∀ u ∈ Icc (0 : ℝ) b, HasDerivWithinAt (fun r => phaseRotation q hq α (Φ r z))
      ((fun u (w : Phase d) => (w.2, rieszFieldSmooth s (f u) w.1)) u
        (phaseRotation q hq α (Φ u z))) (Icc 0 b) u := fun u hu => by
    have h1 := O.hasFDerivAt.comp_hasDerivWithinAt u (hder z u hu)
    have e : ((fun u (w : Phase d) => (w.2, rieszFieldSmooth s (f u) w.1)) u
        (phaseRotation q hq α (Φ u z))) =
        O ((fun u (w : Phase d) => (w.2, rieszFieldSmooth s (f u) w.1)) u (Φ u z)) := by
      rw [hOapp]
      simp only [phaseRotation]
      rw [field_rot_eq (hinv u hu) α]
    rw [e]
    exact h1
  have key := traj_dist_int (V := fun u (w : Phase d) => (w.2, rieszFieldSmooth s (f u) w.1))
    (W := fun u (w : Phase d) => (w.2, rieszFieldSmooth s (f u) w.1)) (K := K) (T := b)
    (φ := fun r => phaseRotation q hq α (Φ r z)) (ψ := fun r => Φ r (phaseRotation q hq α z))
    (δ := fun _ => 0) continuous_const hK hφ (hder _) (fun u _ => by simp)
    (by simp only [hΦ'.1]) t ht
  simp only [intervalIntegral.integral_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at key
  exact key

end KineticRiesz.Impl.LaneE.C4
