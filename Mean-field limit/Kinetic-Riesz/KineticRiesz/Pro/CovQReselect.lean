module
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.LaneG.OrbitExp
public import KineticRiesz.Frozen.LaneG.Extra
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG

/-- Imported worker q-reselection proof with duplicate frozen definitions deleted. -/
theorem q_reselect (d : ℕ) (s : ℝ) (hr : EqRange d s) (hev : Even d) (hd4 : 4 ≤ d) :
    1 ≤ d / 2 - 1 ∧ d / 2 - 1 ≤ d / 2 ∧ 2 ≤ d - (d / 2 - 1) ∧ orbitExp d s (d / 2 - 1) = 0 ∧
      orbitExp d s (d / 2 - 1) < 1 / 4 ∧ (4 ≤ d - (d / 2 - 1) → Extra d s (d / 2 - 1)) := by
  obtain ⟨k, rfl⟩ := hev
  have hk : 2 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  have hq : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hneg : s + 1 - (((k + k : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ)) / 2 ≤ 0 := by
    rw [hq]; push_cast
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h'⟩ | ⟨-, h'⟩
    · omega
    · omega
    · have : k = 2 := by omega
      subst this; norm_num at h' ⊢; linarith
    · push_cast at h'; nlinarith
  have he : orbitExp (k + k) s (k - 1) = 0 := by
    unfold orbitExp; exact max_eq_right hneg
  refine ⟨by omega, by omega, by omega, he, by rw [he]; norm_num, fun _ => ?_⟩
  unfold Extra; rw [he, hq]; push_cast
  have h1 : (0 : ℝ) < (k : ℝ) + k - (k - 1) - 2 := by linarith
  have h2 : (k : ℝ) + k - (k - 1) - 2 < (k : ℝ) + k - (k - 1) := by linarith
  simp only [mul_zero, zero_div, sub_zero, add_zero]
  exact one_div_lt_one_div_of_lt h1 h2

end KineticRiesz.LaneG
