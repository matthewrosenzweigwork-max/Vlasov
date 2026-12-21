module
public import KineticRiesz.Pro.MainCCorrect
public import KineticRiesz.Impl.LaneC.ShiftsKdiff
public import KineticRiesz.Impl.LaneC.ShiftsAdd

/-! Choice of the dyadic cutoff before m and the particle number. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.ShiftsAux

noncomputable def amplitude (ξ : ℝ) (m j : ℕ) : ℝ :=
  (m : ℝ) * ((2 : ℝ) ^ (-(j : ℝ))) ^ ξ

theorem amplitude_pos {m : ℕ} (hm : 1 ≤ m) (ξ : ℝ) (j : ℕ) :
    0 < amplitude ξ m j := by
  have : 0 < m := hm
  unfold amplitude
  positivity

theorem choose_cutoff {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ n₀ : ℕ, ∀ (s : Finset ℕ), (∀ j ∈ s, n₀ ≤ j) →
      ∀ m : ℕ, ∑ j ∈ s, 2 * amplitude ξ m j ≤ (m : ℝ) := by
  have hx : (2 : ℝ) ^ (-ξ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let a := 1 - (2 : ℝ) ^ (-ξ)
  have ha : 0 < a := sub_pos.mpr hx
  let M := (a / 2) ^ ξ⁻¹
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨n₀,h⟩ := exists_dyadic_lt hM
  refine ⟨n₀, fun s hs m => ?_⟩
  have hsum := dyadic_sum_pos_le hξ hM s (fun j hj => (h j (hs j hj)).le)
  have hratio : M ^ ξ / (1 - (2 : ℝ) ^ (-ξ)) = 1 / 2 := by
    change ((a / 2) ^ ξ⁻¹) ^ ξ / a = _
    rw [Real.rpow_inv_rpow (by positivity) hξ.ne']
    field_simp
  rw [hratio] at hsum
  unfold amplitude
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) m)]

#print axioms choose_cutoff
end KineticRiesz.Pro.MainC
