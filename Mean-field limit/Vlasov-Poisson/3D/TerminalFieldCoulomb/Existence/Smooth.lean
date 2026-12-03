import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Existence.Basic

/-!
# Smoothness of the Coulomb drift off the diagonals

`coulombForce` is smooth away from `0`; hence the phase-space drift is `C^∞` on the open
collision-free set and locally Lipschitz there (`HRS.IsLocLipschitzDrift`).
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

theorem contDiffAt_coulombForce {n : WithTop ℕ∞} {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ n coulombForce x := by
  unfold coulombForce
  have h1 : ContDiffAt ℝ n (fun z : Space => ‖z‖) x := contDiffAt_norm ℝ hx
  have h2 : ‖x‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 hx)
  exact ((h1.pow 3).inv h2).smul contDiffAt_id

theorem contDiffAt_pairForce {n : WithTop ℕ∞} {N : ℕ} {x : Cfg N}
    (hx : ∀ i j, i ≠ j → x i ≠ x j) : ContDiffAt ℝ n (fun z : Cfg N => pairForce N z) x := by
  refine contDiffAt_pi' fun i => ?_
  unfold pairForce
  refine ContDiffAt.const_smul _ (ContDiffAt.sum fun j hj => ?_)
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hne : x i - x j ≠ 0 := sub_ne_zero.2 (hx i j (Ne.symm hji))
  have hl : ContDiffAt ℝ n (fun z : Cfg N => z i - z j) x :=
    (contDiffAt_apply ℝ Space i x).sub (contDiffAt_apply ℝ Space j x)
  exact ContDiffAt.comp (g := coulombForce) (f := fun z : Cfg N => z i - z j) x
    (contDiffAt_coulombForce hne) hl

theorem contDiffAt_drift {n : WithTop ℕ∞} {N : ℕ} {y : PS N} (hy : y ∈ noColl N) (t : ℝ) :
    ContDiffAt ℝ n (drift N t) y := by
  unfold drift
  exact contDiffAt_snd.prodMk ((contDiffAt_pairForce hy).comp y contDiffAt_fst)

theorem continuousOn_drift (N : ℕ) (t : ℝ) : ContinuousOn (drift N t) (noColl N) :=
  fun _ hy => (contDiffAt_drift (n := 0) hy t).continuousAt.continuousWithinAt

theorem continuousOn_pairForce (N : ℕ) :
    ContinuousOn (fun x : Cfg N => pairForce N x) {x | ∀ i j, i ≠ j → x i ≠ x j} :=
  fun _ hx => (contDiffAt_pairForce (n := 0) hx).continuousAt.continuousWithinAt

/-- The drift is locally Lipschitz on the collision-free set. -/
theorem isLocLipschitzDrift_drift (N : ℕ) : HRS.IsLocLipschitzDrift (noColl N) (drift N) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have h : ContinuousAt (fun q : ℝ × PS N => drift N 0 q.2) p :=
      ((contDiffAt_drift (n := 0) hp.2 0).continuousAt).comp continuousAt_snd
    exact h.continuousWithinAt
  · intro K hK hKU T
    have hloc : LocallyLipschitzOn K (drift N 0) := by
      intro y hy
      obtain ⟨L, t, ht, hL⟩ := (contDiffAt_drift (n := 1) (hKU hy) 0).exists_lipschitzOnWith
      exact ⟨L, t, nhdsWithin_le_nhds ht, hL⟩
    obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
    exact ⟨L, fun t _ => hL⟩

end TerminalFieldCoulomb.Existence
