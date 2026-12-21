module
public import KineticRiesz.Pro.CovGrid
public import KineticRiesz.Pro.CovIID
public import KineticRiesz.Pro.CovQReselect

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.Cov
open MeasureTheory Filter Topology Set KineticRiesz.LaneF KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.X5a KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal BoundedContinuousFunction

theorem strict_orbit_to_F (d q : ℕ) (s : ℝ) (hq : q ≤ d)
    (h : orbitExp d s q < 1/4) (hextra : 4 ≤ d-q → Extra d s q) :
    orbitExcess d q s < 1/4 ∧ (0 < q → 4 ≤ d-q → ExtraCond (d-q) (orbitExcess d q s)) := by
  refine ⟨h,fun _ hk => ?_⟩
  simpa only [Extra, ExtraCond, Nat.cast_sub hq, orbitExp, orbitExcess] using hextra hk

theorem rot_last_fixed {d q : ℕ} (hd : 2 ≤ d) (hq : 2*q ≤ d) (hperp : 2*q < d) (α : Fin q → ℝ) :
    rotLIE q hq α (EuclideanSpace.single (⟨d-1, by omega⟩ : Fin d) 1) =
      EuclideanSpace.single (⟨d-1, by omega⟩ : Fin d) 1 := by
  let j : Fin d := ⟨d-1,by omega⟩
  change rotLIE q hq α (EuclideanSpace.single j 1) = EuclideanSpace.single j 1
  rw [rotLIE_apply]
  ext i
  unfold planeRotation
  simp only [WithLp.ofLp_toLp]
  split_ifs with h hi
  · have h0 : i ≠ j := fun h' => by
      have := congrArg Fin.val h'
      simp only [j] at this
      omega
    have h1 : (⟨i.val+1,by omega⟩ : Fin d) ≠ j := fun h' => by
      have := congrArg Fin.val h'
      simp only [j] at this
      omega
    simp [EuclideanSpace.single, PiLp.single_apply, h0,h1,eq_comm]
  · have h0 : i ≠ j := fun h' => by
      have := congrArg Fin.val h'
      simp only [j] at this
      omega
    have h1 : (⟨i.val-1,by omega⟩ : Fin d) ≠ j := fun h' => by
      have := congrArg Fin.val h'
      simp only [j] at this
      omega
    simp [EuclideanSpace.single, PiLp.single_apply, h0,h1,eq_comm]
  · rfl

theorem axis_choice (d : ℕ) (s : ℝ) (hr : EqRange d s)
    (hq : ∃ q : ℕ, 1 ≤ q ∧ q ≤ d/2 ∧ 2 ≤ d-q ∧ orbitExp d s q < 1/4 ∧
      (4 ≤ d-q → Extra d s q)) :
    ∃ q : ℕ, 1 ≤ q ∧ 2*q < d ∧ 2 ≤ d-q ∧ orbitExp d s q < 1/4 ∧ (4 ≤ d-q → Extra d s q) := by
  obtain ⟨q,hq1,hq2,hp,he,hextra⟩ := hq
  by_cases hq' : 2*q < d
  · exact ⟨q,hq1,hq',hp,he,hextra⟩
  · have hdd : d = q+q := by omega
    have hd4 : 4 ≤ d := by omega
    obtain ⟨h1, h2, h3, -, h4, h5⟩ := q_reselect d s hr ⟨q,hdd⟩ hd4
    exact ⟨d/2-1,h1,by omega,h3,h4,h5⟩

end KineticRiesz.Pro.Cov
