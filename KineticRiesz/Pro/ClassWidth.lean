module
public import KineticRiesz.Pro.ClassTrimRates

/-! Cost of the analytic extension of data on k vertices. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassFbAsym KineticRiesz.Impl.LaneA.ThClassFbGrowth
attribute [local instance] phaseHaar configHaar
variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c θ β η lam : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}


open Module

lemma dim_bound (d N : ℕ) : finrank ℝ (Config d N) = N * (d+d) := by
  simp [Config, Phase, Pos, Module.finrank_pi_fintype, Module.finrank_prod,
    finrank_euclideanSpace_fin]

lemma poly_width {B : ℝ} (hB : 0 < B) (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^B)
    (d k : ℕ) :
    2*((finrank ℝ (Config d N):ℝ)+1)*(1+liftCost n k N) ≤
      (2*((d:ℝ)+d+1)*(1+2*k*(1+Real.exp 2)^k)) *
        (n:ℝ) ^ (B + (1+(B*2)*k)) := by
  have hn0 := zero_lt_one.trans_le hn
  have hL := Real.one_le_rpow hn hB.le
  have hd : (finrank ℝ (Config d N):ℝ)+1 ≤ ((d:ℝ)+d+1)*(n:ℝ)^B := by
    rw [dim_bound]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hN
      (show 0 ≤ (d:ℝ)+d by positivity)]
  have hL' : 1 + liftCost n k N ≤ (1+2*k*(1+Real.exp 2)^k)*(n:ℝ)^(1+(B*2)*k) := by
    have h1 := Real.one_le_rpow hn (show 0 ≤ 1+(B*2)*(k:ℝ) by positivity)
    rw [add_mul,one_mul]
    refine add_le_add h1 ?_
    rw [Real.rpow_add hn0,Real.rpow_one,Real.rpow_mul_natCast hn0.le,
      Real.rpow_mul hn0.le,Real.rpow_two]
    calc
      _ ≤ 2 * (n:ℝ) * k * ((1 + Real.exp 2) * ((n:ℝ)^B)^2)^k := by
        unfold liftCost cost; gcongr
      _ = _ := by rw [mul_pow]; ring
  rw [Real.rpow_add hn0]
  refine le_trans (b := 2 * (((d:ℝ)+d+1)*(n:ℝ)^B) *
    ((1+2*k*(1+Real.exp 2)^k)*(n:ℝ)^(1+(B*2)*k))) ?_ (by ring_nf; exact le_rfl)
  have := liftCost_nn (n := n) (k := k) (m := N)
  gcongr

lemma width_rate {B : ℝ} (hB : 0 < B) (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hN : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ (nG N:ℝ)^B) (hθ : 0 < θ) (d k : ℕ) :
    ∀ᶠ N in atTop, (width d (nG N) N k N (jitScale (nG N) θ))⁻¹ ≤
      Real.exp (2*(nG N:ℝ)^θ) := by
  filter_upwards [hN, hn.eventually_ge_atTop 1, hn.eventually (ev_mul_rpow_le_exp hθ one_pos
    (2*((d:ℝ)+d+1)*(1+2*k*(1+Real.exp 2)^k)) (B + (1+(B*2)*k)))] with N hN' hn' hx
  rw [one_mul] at hx
  have h := (poly_width hB hn' hN' d k).trans hx
  rw [two_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [width,pad,jitScale,Real.exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  exact le_of_eq (by ring)

end KineticRiesz.Pro.Class
