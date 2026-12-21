module

public import KineticRiesz.Pro.ClassDyadicSum
public import KineticRiesz.Pro.ClassLogBudget

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


theorem dyad_budget {b p a B C : ℝ} (hb : 0 < b) (hp : 0 < p) (ha : 0 ≤ a)
    (hB : 0 < B) (hBa : B*a < 1) (hC : 0 < C) :
    ∃ D L ε : ℝ, 0 < D ∧ 0 < L ∧ 0 < ε ∧
      (∀ (S : Finset ℕ) (r : ℝ), 0 ≤ r → (∀ k ∈ S, b/2^k ≤ r) →
        ∑ k ∈ S, C * (b/2^k)^p ≤ D * r^(p/2)) ∧
      (∀ (S : Finset ℕ) (n : ℕ), 1 ≤ n →
        ∑ k ∈ S, C * (1 + Real.log n)^C * (b/2^k)^p ≤ L * (1 + Real.log n)^L) ∧
      (∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ k ∈ S, (n : ℝ)^(-B) ≤ b/2^k) →
        ∑ k ∈ S, C * (1 + Real.log n)^C * (b/2^k)^(-a) ≤ (n : ℝ)^(1-ε)) := by
  let δ := (1-B*a)/(2*B)
  let ε := (1-B*a)/4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hBa) (by positivity)
  have hε : 0 < ε := div_pos (sub_pos.mpr hBa) (by norm_num)
  have hδ' : B*δ = (1-B*a)/2 := by unfold δ; field_simp
  have hgap : B*(a+δ) < 1-ε := by unfold ε; linarith
  obtain ⟨D,hD,h1⟩ := dyad_small hb hp
  obtain ⟨L,hL,h2⟩ := dyad_mass hb hp
  obtain ⟨M,hM,h3⟩ := dyad_large hb hδ ha
  refine ⟨C*D, max C (C*L), ε, by positivity, by positivity, hε, ?_, ?_, ?_⟩
  · intro S r hr hS
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 r S hr hS) hC.le
  · intro S n hn
    have hx : 1 ≤ 1 + Real.log n := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hn))
    rw [← Finset.mul_sum]
    calc
      _ ≤ C * (1 + Real.log n)^C * L :=
        mul_le_mul_of_nonneg_left (h2 S) (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))
      _ = C*L * (1+Real.log n)^C := by ring
      _ ≤ _ := mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _))
        (Real.rpow_nonneg (by linarith) _) (by positivity)
  · filter_upwards [log_power_budget (mul_pos hC hM) hC hgap, eventually_ge_atTop 1] with n hn hn'
    intro S hS
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
    have hx := Real.log_natCast_nonneg n
    rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (h3 _ S (by positivity) hS) (by positivity)) ?_
    rw [← Real.rpow_mul hn0.le, neg_mul_neg]
    convert hn using 1
    ring

end KineticRiesz.Pro.Class
