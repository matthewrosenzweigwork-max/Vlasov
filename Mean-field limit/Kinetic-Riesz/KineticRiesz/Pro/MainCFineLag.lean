module
public import KineticRiesz.Pro.MainPCost
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatSum

/-! Integrating the position-displacement error in the lag variable, manuscript
lines 2913–2926. The lag exponent 0.99 gives exactly the two spatial losses in
`posRate`, also when α is at or below 1.99. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Fine
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemFieldderAux

theorem lag_kernel_le {α r τ : ℝ} (hα : 0.99 ≤ α) (hr : 0 < r) (hτ : 0 < τ) (hl : τ ≤ 1) :
    (r+τ)^(-α) ≤ r^(-α+0.99) * τ^(-(0.99:ℝ)) ∧
    τ * (r+τ)^(-α) ≤ r^(-(max (α-1.99) 0)) * τ^(-(0.99:ℝ)) := by
  constructor
  · rw [show -α+0.99 = -(α-0.99) by ring]
    exact rpow_sum_neg_le hr hτ (by norm_num) hα
  rcases le_total 1.99 α with h | h
  · rw [max_eq_left (by linarith : 0 ≤ α-1.99)]
    refine le_trans (mul_le_mul_of_nonneg_left (rpow_sum_neg_le hr hτ (by norm_num) h) hτ.le)
      (le_of_eq ?_)
    rw [mul_left_comm,mul_comm τ,← Real.rpow_add_one hτ.ne']
    norm_num
  · rw [max_eq_right (by linarith : α-1.99 ≤ 0),neg_zero,Real.rpow_zero,one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hτ (le_add_of_nonneg_left hr.le) (by linarith : -α ≤ 0)) hτ.le) ?_
    rw [mul_comm,← Real.rpow_add_one hτ.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hτ hl (by linarith)

private theorem lag_point {a b P V W q h τ J A B Y Cq : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hq : 0 ≤ q) (hτ : 0 < τ) (hτh : τ ≤ h) (hh : h ≤ 1) (hJ : 0 ≤ J)
    (hA : J ≤ A * Y) (hB : τ*J ≤ B * Y) (hCq : 0 ≤ Cq) :
    a*(P+q*J) + 2*b*(Cq*(τ*V+q*(τ*J)) + (τ*W+h^2*(q*(τ*J)))) ≤
    2*(Cq+1)*((a*P+b*h*(V+W))+(a*q*A+b*q*B)*Y) := by
  have hh0 := hτ.le.trans hτh
  have hsq : h^2 ≤ 1 := pow_le_one₀ hh0 hh
  have h1 : a*(P+q*J) ≤ 2*(Cq+1)*(a*(P+q*(A*Y))) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hA hq)) ha).trans ?_
    exact le_mul_of_one_le_left (mul_nonneg ha (add_nonneg hP
      (mul_nonneg hq (hJ.trans hA)))) (by linarith)
  have h2 : Cq*(τ*V+q*(τ*J)) + (τ*W+h^2*(q*(τ*J))) ≤
      (Cq+1)*(h*(V+W)+q*(B*Y)) := by
    rw [add_mul Cq,one_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left hB hq)) hCq)
      (add_le_add ?_ ?_)
    · exact mul_le_mul hτh (le_add_of_nonneg_right hW) hV hh0
    · exact mul_le_mul hτh (le_add_of_nonneg_left hV) hW hh0
    · exact (mul_le_of_le_one_left (by positivity) hsq).trans (mul_le_mul_of_nonneg_left hB hq)
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*b))).trans ?_
  exact le_of_eq (by ring)

private theorem lag_integral {A B h t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : h ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hF : ∀ τ, 0 < τ → τ ≤ h → F τ ≤ A + B * τ^(-(0.99:ℝ))) :
    (∫⁻ u in Ioc (max (t-h) 0) t, ENNReal.ofReal (F (t-u))) ≤
      ENNReal.ofReal (100 * (A*h+B)) := by
  have h0 : max (t-h) 0 ≤ t := max_le (by linarith [hh.1]) ht
  have h1 : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have hi := lintegral_lag_rpow_le h0 (h1.trans hh.2) (by norm_num : (0.99:ℝ) < 1)
  rw [Real.one_rpow,show (1:ℝ)/(1-0.99) = 100 by norm_num] at hi
  calc
    _ ≤ ∫⁻ u in Ioc (max (t-h) 0) t, ENNReal.ofReal A +
        ENNReal.ofReal B * ENNReal.ofReal ((t-u)^(-(0.99:ℝ))) := by
      apply lintegral_mono_ae
      have ht' : ∀ᵐ u : ℝ, u ≠ t := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae ht'] with u hu hne
      rw [← ENNReal.ofReal_mul hB]
      exact (ENNReal.ofReal_le_ofReal (hF (t-u) (sub_pos.mpr (lt_of_le_of_ne hu.2 hne))
        (by linarith [hu.1]))).trans ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal h + ENNReal.ofReal B * ENNReal.ofReal 100 := by
      rw [lintegral_add_left measurable_const,setLIntegral_const,Real.volume_Ioc,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _) (mul_le_mul_right hi _)
    _ ≤ _ := by
      have hh0 := hh.1
      rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul hB,← ENNReal.ofReal_add
        (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg hA hh0.le])

theorem lag_cost {d : ℕ} {e h M p n r t C Cq E : ℝ}
    (hα : 0.99 ≤ alpha d e) (hr : r ∈ Ioc (0:ℝ) (1/2)) (hh : h ∈ Ioc (0:ℝ) 1)
    (ht : 0 ≤ t) (hM : 0 < M) (hn : 0 < n) (hC : 0 ≤ C) (hq : 0 ≤ Cq) (hE : 0 ≤ E) :
    let α := alpha d e
    ENNReal.ofReal n * (∫⁻ u in Ioc (max (t-h) 0) t, ENNReal.ofReal
      (fullCost r α (t-u) C Cq (coarseCost d p E r α n (t-u))
        (devCost d e M E r α n (t-u)) (pushCost d h E r α n (t-u)))) ≤
      ENNReal.ofReal ((200 * C * E * (Cq+1)) * posRate d e h M p n r) := by
  intro α
  have hr0 := hr.1
  have hh0 := hh.1
  let A := 2*C*E*(Cq+1)*r^d *
    (r^(-α)*n^(-(1-p⁻¹)) + r^(-(α+1))*h*(M ^ rho d e + (h^2 * n^(-etaStar d) + 1/n)))
  let B := 2*C*E*(Cq+1)*r^d *
    (r^(-α)*(1/n)*r^(-α+0.99) + r^(-(α+1))*(1/n)*r^(-(max (α-1.99) 0)))
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let F := fun τ => fullCost r α τ C Cq (coarseCost d p E r α n τ)
    (devCost d e M E r α n τ) (pushCost d h E r α n τ)
  have hp (τ : ℝ) (hτ : 0 < τ) (hτh : τ ≤ h) : F τ ≤ A + B*τ^(-(0.99:ℝ)) := by
    obtain ⟨h1,h2⟩ := lag_kernel_le (α := α) hα hr0 hτ (hτh.trans hh.2)
    have h3 := lag_point (a := r^(-α)) (b := r^(-(α+1))) (P := n^(-(1-p⁻¹)))
      (V := M ^ rho d e) (W := h^2 * n^(-etaStar d) + 1/n) (q := 1/n)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) hτ hτh hh.2 (by positivity) h1 h2 hq
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ C * E * r^d)).trans (le_of_eq ?_))
    · unfold F fullCost coarseCost devCost pushCost
      ring
    · unfold A B
      ring
  refine (mul_le_mul_right (lag_integral hA hB hh ht hp) (ENNReal.ofReal n)).trans ?_
  rw [← ENNReal.ofReal_mul hn.le]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  unfold A B posRate
  dsimp only [α]
  ring

#print axioms lag_cost
end KineticRiesz.Pro.MainC.Fine
