module

public import KineticRiesz.Pro.ClassSameScale

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


theorem same_budget {X : Type*} [MeasurableSpace X] {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1/2 ∧ ∀ b C J : ℝ, 0 < b → 0 < C → 0 ≤ J →
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧
    ∀ᶠ n : ℕ in atTop, ∀ (μ : Measure X) (K : X → ℝ) (L : ℕ → X → ℝ) (S : Finset ℕ),
    Measurable K → (∀ k, Measurable (L k)) → (∀ x, 0 ≤ K x) → (∀ k x, 0 ≤ L k x) →
    (∫⁻ x, ENNReal.ofReal (K x ^ (8/5:ℝ)) ∂μ) ≤ ENNReal.ofReal J →
    (∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (K x * L k x) ∂μ ≤ ENNReal.ofReal (C * (b / 2^k)^p)) →
    (∀ k x, L k x ≤ C * (1+Real.log n)^C * (b/2^k)^(-a)) →
    let F := fun x => K x * ∑ k ∈ S, L k x
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B ∧
    (∫⁻ x, ENNReal.ofReal (F x - min (F x) ((n:ℝ)^(1/4:ℝ))) ∂μ) ≤ ENNReal.ofReal (D*(n:ℝ)^(-ξ)) := by
  let r := (1/64)/(a+1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r*(a+1) < 1/32 := by unfold r; rw [div_mul_cancel₀ _ (by positivity)]; norm_num
  let ξ := min (1/32) (r*(p/2))
  have hξ : ξ ≤ 1/32 := min_le_left _ _
  have hξ' : ξ ≤ r*(p/2) := min_le_right _ _
  refine ⟨ξ, by unfold ξ; positivity,by linarith,?_⟩
  intro b C J hb hC hJ
  obtain ⟨B,hB,h⟩ := dyad_mass hb hp
  obtain ⟨D,hD,h'⟩ := dyad_small hb hp
  refine ⟨C*B,C*D+J,by positivity,by positivity,?_⟩
  filter_upwards [scale_sup ha hb hC hr',eventually_ge_atTop 1] with n hsup hn
  intro μ K L S hm hm' h0 h0' hJ' hs hL F
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi := scale_lintegral hm hm' h0 h0' hC.le hb hs
  refine ⟨(hi S).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h S) hC.le)),?_⟩
  let R := S.filter fun k => b/2^k ≤ (n:ℝ)^(-r)
  let T := S.filter fun k => ¬b/2^k ≤ (n:ℝ)^(-r)
  let G := fun x => K x * ∑ k ∈ R, L k x
  have hG : Measurable G := hm.mul (Finset.measurable_fun_sum R (fun k _ => hm' k))
  have hG0 (x) : 0 ≤ G x := mul_nonneg (h0 x) (Finset.sum_nonneg (fun k _ => h0' k x))
  have hG' : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal (C*D*(n:ℝ)^(-ξ)) := by
    refine (hi R).trans (ENNReal.ofReal_le_ofReal ?_)
    have hR := h' ((n:ℝ)^(-r)) R (by positivity) (fun k hk => (Finset.mem_filter.mp hk).2)
    rw [← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))] at hR
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) hD.le)) hC.le
  have hT (x) : ∑ k ∈ T, L k x ≤ (n:ℝ)^(1/32:ℝ) :=
    hsup (fun k => L k x) T (fun k => hL k x)
      (fun k hk => le_of_not_ge (Finset.mem_filter.mp hk).2)
  refine (lintegral_mono (g := fun x => ENNReal.ofReal (G x) +
    ENNReal.ofReal ((n:ℝ)^(-ξ)) * ENNReal.ofReal (K x ^ (8/5:ℝ))) ?_).trans ?_
  · intro x
    dsimp only
    have hk := h0 x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (hG0 x) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : F x = G x + K x * ∑ k ∈ T, L k x := by
      unfold G F R T
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
    rcases le_total (F x) ((n:ℝ)^(1/4:ℝ)) with hx|hx
    · rw [min_eq_left hx,sub_self]
      exact add_nonneg (hG0 x) (by positivity)
    rw [min_eq_right hx]
    linarith [force_excess hn' hk (hT x) hξ]
  · rw [lintegral_add_left hG.ennreal_ofReal,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      add_mul,ENNReal.ofReal_add (by positivity) (by positivity),mul_comm J,
      ENNReal.ofReal_mul (show 0 ≤ (n:ℝ)^(-ξ) by positivity)]
    exact add_le_add hG' (mul_le_mul' le_rfl hJ')

#print axioms same_budget

end KineticRiesz.Pro.Class
