module

public import KineticRiesz.Impl.LemMom

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


theorem dyad_mass {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, ∑ k ∈ S, (b / 2 ^ k)^p ≤ C := by
  let r := ((2 : ℝ)^p)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hp)
  refine ⟨b^p * (1-r)⁻¹, mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hr')), ?_⟩
  intro S
  have he (k : ℕ) : (b / 2 ^ k)^p = b^p * r^k := by
    unfold r
    rw [Real.div_rpow hb.le (by positivity), inv_pow, div_eq_mul_inv, ← Real.rpow_natCast_mul,
      ← Real.rpow_mul_natCast (by norm_num), mul_comm (k:ℝ)]
    norm_num
  simp_rw [he]
  rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hr.le hr']
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr.le hr').sum_le_tsum
    S (fun _ _ => by positivity)) (by positivity)

theorem dyad_small {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (S : Finset ℕ), 0 ≤ r → (∀ k ∈ S, b/2^k ≤ r) →
      ∑ k ∈ S, (b / 2 ^ k)^p ≤ C * r^(p/2) := by
  obtain ⟨C,hC,h⟩ := dyad_mass hb (half_pos hp)
  refine ⟨C,hC,fun r S hr hS => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h S) (Real.rpow_nonneg hr (p/2)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  calc
    _ = (b / 2 ^ k)^(p/2) * (b / 2 ^ k)^(p/2) := by
      rw [← Real.rpow_add (by positivity : 0 < b / 2 ^ k), add_halves]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hS k hk) (by positivity)) (by positivity)

theorem dyad_large {b p t : ℝ} (hb : 0 < b) (hp : 0 < p) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (S : Finset ℕ), 0 < r → (∀ k ∈ S, r ≤ b/2^k) →
      ∑ k ∈ S, (b / 2 ^ k)^(-t) ≤ C * r^(-(t+p)) := by
  obtain ⟨C,hC,h⟩ := dyad_mass hb hp
  refine ⟨C,hC,fun r S hr hS => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h S) (Real.rpow_nonneg hr.le (-(t+p))))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  calc
    _ = (b / 2 ^ k)^p * (b / 2 ^ k)^(-(t+p)) := by
      rw [← Real.rpow_add (by positivity : 0 < b / 2 ^ k), show p + -(t+p) = -t by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr (hS k hk) (by linarith)) (by positivity)

end KineticRiesz.Pro.Class
