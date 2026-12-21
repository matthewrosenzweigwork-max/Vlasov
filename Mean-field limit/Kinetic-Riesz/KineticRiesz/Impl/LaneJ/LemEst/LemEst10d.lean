module

public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Impl.LaneH.FieldOffSupport
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Compactness.Compact

/-!
# LE-10d (lane J, helper H1 for lem:est, author lane A): torus integrability of the rotated Riesz force

Statement: Workers/J/notes/LE10d_STATEMENT.lean.txt (sha256 c503274e...), the second D-E1 clause of the frozen
`lem_est`: for `0 < gridDist x x'`, the map `α ↦ rieszForce s (x - planeRotation α x')` is integrable on the
box `[0, 2π]^q`.

Proof: a zero of the integrand would force `x = planeRotation α x'`, and rotation preserves the planar radii
and the coordinates beyond `2q`, so `gridDist x x' = 0`. The integrand is then continuous on the compact box.
Only staged results are used.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneJ.LemEst.Tor10d

theorem lemEst_10d {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (hg : 0 < gridDist q hq x x') :
    IntegrableOn (fun α : Fin q → ℝ => rieszForce s (x - planeRotation q hq α x'))
      (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))) := by
  have hne : ∀ α : Fin q → ℝ, x - planeRotation q hq α x' ≠ 0 := by
    intro α h0
    have heq : x = planeRotation q hq α x' := sub_eq_zero.mp h0
    have h1 : ∀ j : Fin q, planeRadius q hq j (planeRotation q hq α x') = planeRadius q hq j x' := by
      intro j
      rw [KineticRiesz.Impl.LaneF.planeRadius_eq_sqrt, KineticRiesz.Impl.LaneF.planeRadius_eq_sqrt,
        KineticRiesz.Impl.LaneF.planeRadiusSq_rot]
    have hs1 : ∑ j : Fin q, (planeRadius q hq j (planeRotation q hq α x') - planeRadius q hq j x') ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h1 j, sub_self]; ring
    have hs2 : ∑ c ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val),
        ((planeRotation q hq α x').ofLp c - x'.ofLp c) ^ 2 = 0 :=
      Finset.sum_eq_zero fun c hc => by
        rw [KineticRiesz.Impl.LaneF.planeRotation_rest q hq α x' c (Finset.mem_filter.mp hc).2, sub_self]
        ring
    have hz : gridDist q hq x x' = 0 := by
      unfold gridDist
      rw [heq, hs1, hs2]
      simp
    linarith
  have hc : Continuous (fun α : Fin q → ℝ => x - planeRotation q hq α x') :=
    continuous_const.sub (KineticRiesz.Impl.LaneF.continuous_planeRotation q hq x')
  have hcont : ContinuousOn (fun α : Fin q → ℝ => rieszForce s (x - planeRotation q hq α x'))
      (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))) := fun α _ => by
    have hA : ContinuousAt (fun β : Fin q → ℝ => x - planeRotation q hq β x') α := hc.continuousAt
    have hB : ContinuousAt (rieszForce s) ((fun β : Fin q → ℝ => x - planeRotation q hq β x') α) :=
      KineticRiesz.Impl.LaneH.continuousAt_rieszForce s (hne α)
    exact (ContinuousAt.comp (f := fun β : Fin q → ℝ => x - planeRotation q hq β x')
      (g := rieszForce s) (x := α) hB hA).continuousWithinAt
  exact hcont.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

end KineticRiesz.Impl.LaneJ.LemEst.Tor10d
