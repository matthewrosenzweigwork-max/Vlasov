module

public import KineticRiesz.Impl.LaneE.N6Log
public import KineticRiesz.Impl.LaneE.X5dSuperDerK
public import KineticRiesz.Impl.LaneE.C4Boot1
public import KineticRiesz.Impl.LaneF.GridJ

/-! Above-Coulomb field derivative estimates for C4.3.
The majorant can be integrated against a time-dependent envelope of the omitted density.
This adapts Lane E's N6Log split to a variable envelope and the integrable power tail. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

def angNear (s ε : ℝ) (y : Pos d) : ℝ :=
  if ‖y‖ ≤ 2 * ε then ‖y‖ ^ (-(s+1)) else 0

def angFar (s ε : ℝ) (y : Pos d) : ℝ :=
  if ε < ‖y‖ then ‖y‖ ^ (-(s+2)) else 0

def angK (s M ε : ℝ) (y : Pos d) : ℝ :=
  (1 + M) * ε⁻¹ * angNear s ε y + (s + 3) * angFar s ε y

def angCoeff (d : ℕ) (s M : ℝ) : ℝ :=
  (1 + M) * (d * volume.real (ball (0 : Pos d) 1) * (2 ^ ((d : ℝ)-(s+1)) / ((d : ℝ)-(s+1)))) +
    (s + 3) * (d * volume.real (ball (0 : Pos d) 1) / (s + 2 - (d : ℝ)))

theorem angCoeff_nonneg (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2) (hM : 0 ≤ M) :
    0 ≤ angCoeff d s M := by
  have h1 := sub_pos.mpr hs
  have h2 := sub_pos.mpr hs'
  unfold angCoeff
  positivity

theorem angNear_nonneg (s ε : ℝ) (y : Pos d) : 0 ≤ angNear s ε y := by
  unfold angNear
  split_ifs <;> positivity

theorem angFar_nonneg (s ε : ℝ) (y : Pos d) : 0 ≤ angFar s ε y := by
  unfold angFar
  split_ifs <;> positivity

theorem angK_nonneg (hs0 : 0 ≤ s) (hM : 0 ≤ M) (hε : 0 < ε) (y : Pos d) :
    0 ≤ angK s M ε y := by
  have := angNear_nonneg s ε y
  have := angFar_nonneg s ε y
  unfold angK
  positivity

theorem measurable_angK (s M ε : ℝ) : Measurable (angK (d := d) s M ε) := by
  unfold angK angNear angFar
  exact (measurable_const.mul (Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_norm.pow_const _) measurable_const)).add (measurable_const.mul
      (Measurable.ite (measurableSet_lt measurable_const measurable_norm)
        (measurable_norm.pow_const _) measurable_const))

theorem angK_integral (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hε : 0 < ε) (M : ℝ) :
    Integrable (angK (d := d) s M ε) ∧
    ∫ y : Pos d, angK s M ε y = angCoeff d s M * ε ^ ((d : ℝ) - (s + 2)) := by
  have hd := one_le_d_of hs0 hs
  obtain ⟨hNi,hNv⟩ := near_integral hd (b := 2 * ε) (by positivity) hs
  obtain ⟨hI,hv⟩ := X5d.radial_tail hd hε hs'
  obtain ⟨hFi,hFv⟩ := radial_integral hd (fun r => if ε < r then r ^ (-(s+2)) else 0)
    (fun r hr => by split_ifs <;> positivity)
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.pow_const _) measurable_const) hI
  rw [hv] at hFv
  unfold angK angNear angFar
  exact ⟨(hNi.const_mul _).add (hFi.const_mul _), by
    rw [integral_add (hNi.const_mul _) (hFi.const_mul _), integral_const_mul, integral_const_mul,
      hNv,hFv, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hε.le,
      show (d : ℝ) - (s + 2) = ((d : ℝ) - (s + 1)) - 1 by ring, Real.rpow_sub_one hε.ne']
    unfold angCoeff
    ring⟩

theorem angK_far {r : ℝ} (hr : 0 < r) (hε : 2 * ε ≤ r) (s M : ℝ) (y : Pos d)
    (hy : r < ‖y‖) : angK s M ε y ≤ angK s M (r / 2) y := by
  unfold angK angNear angFar
  rw [ite_eq_right (by linarith : ¬‖y‖ ≤ 2 * ε), ite_eq_right (by linarith : ¬‖y‖ ≤ 2 * (r / 2)),
    ite_eq_left (by linarith : ε < ‖y‖), ite_eq_left (by linarith : r / 2 < ‖y‖)]
  simp

end KineticRiesz.Impl.LaneE.C4
