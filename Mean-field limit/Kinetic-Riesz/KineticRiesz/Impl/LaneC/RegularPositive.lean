module

public import KineticRiesz.Impl.LaneC.GaussianPositive
public import KineticRiesz.Impl.LaneC.PairTest
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Conditional positivity of the regularized interaction. The logarithm
is obtained as a one-sided limit, with no diagonal exclusions. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Radial
open MeasureTheory Set Filter Topology Real
open KineticRiesz.Impl.LaneC.Elimination

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ}

theorem quad_power (x : ι → Space d) (c : ι → ℝ) (hδ : 0 < δ)
    {a : ℝ} (ha : 0 < a) :
    0 ≤ quad c (fun i j => (‖x i - x j‖^2 + δ) ^ (-a)) := by
  let R := fun i j => ‖x i - x j‖ ^ 2 + δ
  have hr (i j : ι) : 0 < R i j := by unfold R; positivity
  let J := fun (t : ℝ) i j => t ^ (a - 1) * Real.exp (-(R i j * t))
  have hi (i j : ι) : IntegrableOn (fun t => J t i j) (Ioi (0 : ℝ)) := by
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a-1) (p := 1)
      (by linarith) one_pos (hr i j)
    refine H.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [J,rpow_one,neg_mul]
  have hJ (i j : ι) : (∫ t in Ioi 0, J t i j) = (R i j)^(-a) * Real.Gamma a := by
    unfold J
    rw [integral_rpow_mul_exp_neg_mul_Ioi ha (hr i j),one_div,inv_rpow (hr i j).le,
      rpow_neg (hr i j).le]
  have hp (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ quad c (J t) := by
    have ht' : 0 < t := ht
    have he : J t = fun i j => (t^(a-1) * Real.exp (-(δ*t))) *
        Real.exp (-(‖x i-x j‖^2 * t)) := by
      funext i j
      unfold J R
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [he,quad_smul]
    exact mul_nonneg (by positivity) (quad_gaussian x ht'.le c)
  have H : 0 ≤ ∫ t in Ioi (0 : ℝ), quad c (J t) :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono hp)
  have hci (i j : ι) : IntegrableOn (fun t => c i*c j * J t i j) (Ioi (0 : ℝ)) :=
    (hi i j).const_mul _
  have H' : (∫ t in Ioi (0 : ℝ), quad c (J t)) =
      quad c (fun i j => (R i j)^(-a)) * Real.Gamma a := by
    unfold quad
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci i j,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hci i j,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,hJ]
    simp only [mul_assoc]
  rw [H'] at H
  exact nonneg_of_mul_nonneg_left H (Real.Gamma_pos_of_pos ha)

theorem log_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun a : ℝ => a⁻¹ * (u ^ (-a) - 1)) (𝓝[>] 0) (𝓝 (-Real.log u)) := by
  have h : HasDerivAt (fun a : ℝ => u ^ (-a)) (-Real.log u) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).neg.const_rpow hu)
  simpa [smul_eq_mul] using h.tendsto_slope_zero_right

theorem quad_log (x : ι → Space d) (c : ι → ℝ) (hc : ∑ i, c i = 0) (hδ : 0 < δ) :
    0 ≤ quad c (fun i j => -Real.log (‖x i - x j‖^2 + δ)) := by
  let R := fun i j => ‖x i - x j‖ ^ 2 + δ
  have hr (i j : ι) : 0 < R i j := by unfold R; positivity
  refine quad_limit (l := 𝓝[>] (0 : ℝ)) (K := fun (a : ℝ) i j =>
    a⁻¹ * ((R i j)^(-a) - 1)) c (fun i j => log_limit (hr i j)) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  have he : (fun i j => a⁻¹ * ((R i j)^(-a) - 1)) =
      (fun i j => a⁻¹ * ((R i j)^(-a) + (-1:ℝ) * 1)) := by
    funext i j; ring
  rw [he,quad_smul,quad_add,quad_smul,quad_one,hc]
  simpa using mul_nonneg (inv_nonneg.mpr ha'.le) (quad_power x c hδ ha')

def low (s δ : ℝ) (x y : Space d) : ℝ :=
  if s = 0 then (1/2) * (-Real.log (‖x-y‖^2 + δ))
  else s⁻¹ * ((‖x-y‖^2 + δ)^(-(s/2)))

theorem quad_low (x : ι → Space d) (c : ι → ℝ) (hc : ∑ i, c i = 0) (hδ : 0 < δ)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ quad c (fun i j => low s δ (x i) (x j)) := by
  unfold low
  rcases hs.eq_or_lt with h | h
  · simp only [h.symm, ite_true]
    rw [quad_smul]
    exact mul_nonneg (by positivity) (quad_log x c hc hδ)
  · simp only [ite_eq_right h.ne']
    rw [quad_smul]
    exact mul_nonneg (by positivity) (quad_power x c hδ (half_pos h))

theorem low_test {X : Type*} (posMap : X → Space d) (hδ : 0 < δ)
    {s : ℝ} (hs : 0 ≤ s) : pairTest (fun x y => low s δ (posMap x) (posMap y)) := by
  intro m z y
  let x : Fin m ⊕ Fin m → Space d := Sum.elim (posMap ∘ z) (posMap ∘ y)
  let c : Fin m ⊕ Fin m → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hc : ∑ i, c i = 0 := by simp [c,Fintype.sum_sum_type]
  have H := quad_low x c hc hδ hs
  have he : (∑ i, ∑ j, low s δ (posMap (y i)) (posMap (z j))) =
      ∑ i, ∑ j, low s δ (posMap (z i)) (posMap (y j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [low,norm_sub_rev (posMap (y j)) (posMap (z i))]
  simp only [quad,c,x,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    one_mul,neg_mul,neg_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib] at H
  rw [he] at H
  linarith

end KineticRiesz.Impl.LaneC.Radial
