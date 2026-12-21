module

public import KineticRiesz.Impl.LaneA.ThClassExit
public import KineticRiesz.Impl.Holtsmark.FlowGronwall

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

/-- Excess of the frozen integrand above its scalar Gronwall comparison. -/
def residual (c C L I D : ℝ) := max (c * (D - C) - 2*I - 3*L) 0

/-- Weighted Young inequality with the density ratio still inside the weight. -/
theorem young_change {G G' L W : ℝ} (hG : 0 < G) (hG' : 0 < G') :
    G * W ≤ G * (L + Real.log (G/G')) + G' * (Real.exp (-L) * Real.exp W) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (W - (L + Real.log (G/G')))) hG.le
  have he : G * Real.exp (W - (L + Real.log (G/G'))) = G' * (Real.exp (-L) * Real.exp W) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (div_pos hG hG'), Real.exp_neg]
    field_simp
  rw [he] at h
  linarith

/-- The TC-12 estimate before integration. Applying Young first with the
current score and then with the residual removes both appearances of the
current score. The third application uses just the initial density. -/
theorem residual_change {G G' k c C L P E I D Q Q₀ A : ℝ}
    (hG : 0 < G) (hG' : 0 < G') (hc : 0 < c) (hE : 0 ≤ E) (hk : 0 ≤ k)
    (hr : G ≤ k * G') (hres : D ≤ C + P + E)
    (hchange : Real.log (G/G') = Q - Q₀ - A) (hA : |A| ≤ I) :
    G * residual c C L I D ≤
      G * (Real.exp (-L) * Real.exp (2*|Q₀|)) +
      G' * (Real.exp (-L) * (Real.exp (c*P) + Real.exp (2*|Q|)) + c*k*E) := by
  have hlog : G * Real.log (G/G') ≤ G * (|Q| + |Q₀| + I) := by
    rw [hchange]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self Q, neg_le_abs Q₀, neg_le_abs A]) hG.le
  have ht := young_change (L := L) (W := 2*|Q|) hG hG'
  have hp := young_change (L := L) (W := c*P) hG hG'
  have hi := young_change (L := L) (W := 2*|Q₀|) hG hG
  rw [div_self hG.ne', Real.log_one] at hi
  have hE' := mul_le_mul_of_nonneg_right hr (mul_nonneg hc.le hE)
  have hD := mul_le_mul_of_nonneg_left hres (mul_nonneg hG.le hc.le)
  unfold residual
  rw [mul_max_of_nonneg _ _ hG.le]
  apply max_le
  · linarith only [ht, hp, hi, hlog, hE', hD]
  · rw [mul_zero]; positivity

/-- A convenient common normalization for a slab of the residual. -/
theorem residual_scale {c C T n ξ l γ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hn : 1 ≤ n) (hg : 3*l + γ ≤ ξ) :
    T * (Real.exp (-(γ * Real.log n)) * C +
      (Real.exp (-(γ * Real.log n)) * (C + C) + c * n ^ (3*l) * (C * n ^ (-ξ)))) ≤
    T * (C + C + C + c*C) * n ^ (-γ) := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have he : Real.exp (-(γ * Real.log n)) = n ^ (-γ) := by
    rw [Real.rpow_def_of_pos hn0]; ring_nf
  have hp : n ^ (3*l) * n ^ (-ξ) ≤ n ^ (-γ) := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ T * c * C by positivity)]


end KineticRiesz.Pro.Class
