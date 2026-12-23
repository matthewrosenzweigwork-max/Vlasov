module
public import KineticRiesz.Pro.PrManyRealProcedure

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

theorem log_budget_block_limit (n : ℕ → ℕ) (hn : Tendsto (fun j => (n j:ℝ)) atTop atTop)
    {b : ℕ → ℝ} (hb0 : ∀ j, 0 ≤ b j) (hb : Tendsto (fun j => b j/Real.log j) atTop (𝓝 0))
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun j => ENNReal.ofReal (b (n j)) / ((n j/k:ℕ):ℝ≥0∞)) atTop (𝓝 0) := by
  have hn' : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [hn.eventually_ge_atTop (m:ℝ)] with j hj
    exact_mod_cast hj
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero)
  have hh := ((hb.comp hn').mul (hlog.comp hn)).const_mul (2*(k:ℝ))
  simp only [Function.comp_apply,mul_zero] at hh
  have hh' := ENNReal.tendsto_ofReal hh
  rw [ENNReal.ofReal_zero] at hh'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hn'.eventually_ge_atTop (max 2 k)] with j hj
  have hkn : k ≤ n j := (le_max_right _ _).trans hj
  have hn2 : 2 ≤ n j := (le_max_left _ _).trans hj
  have hp : 0 < n j / k := Nat.div_pos hkn hk
  have hcount : n j ≤ (2*k)*(n j/k) := by
    have h := Nat.mod_add_div (n j) k
    have hmod := Nat.mod_lt (n j) hk
    have hkm : k ≤ k*(n j/k) := by simpa using Nat.mul_le_mul_left k hp
    calc
      _ = n j % k + k * (n j/k) := h.symm
      _ ≤ k * (n j/k) + k * (n j/k) := Nat.add_le_add (hmod.le.trans hkm) le_rfl
      _ = _ := by ring
  have hn0 : 0 < (n j:ℝ) := by positivity
  have hd : 0 < ((n j/k:ℕ):ℝ) := by positivity
  have hlog0 : 0 < Real.log (n j) := Real.log_pos (by exact_mod_cast (show 1 < n j by omega))
  rw [← ENNReal.ofReal_natCast,←ENNReal.ofReal_div_of_pos hd]
  apply ENNReal.ofReal_le_ofReal
  rw [show (2*(k:ℝ))*((b (n j)/Real.log (n j))*(Real.log (n j)/(n j:ℝ))) =
      (b (n j))*((2*(k:ℝ))/(n j:ℝ)) by field_simp]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (hb0 _)
  rw [inv_eq_one_div,div_le_div_iff₀ hd hn0,one_mul]
  exact_mod_cast hcount

theorem fixed_good_cost_limit {A C B : ℕ → ℝ≥0∞} {n : ℕ → ℕ} (k : ℕ)
    (hA : Tendsto A atTop (𝓝 1)) (hC : Tendsto C atTop (𝓝 1))
    (hB : Tendsto (fun j => B j / ((n j/k:ℕ):ℝ≥0∞)) atTop (𝓝 0)) :
    Tendsto (fun j => fixedGoodCost (A j) (C j) (B j) (n j) k) atTop (𝓝 0) := by
  have cPow := ENNReal.Tendsto.pow (n := k) hC
  simp only [one_pow] at cPow
  have hcut := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) cPow
    (Or.inl ENNReal.one_ne_top)
  simp only [tsub_self] at hcut
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hcut
  simp only [ENNReal.toReal_zero] at ht
  have ht1 := ht.const_add 1
  rw [add_zero] at ht1
  have hLog := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp ht1
  simp only [add_zero,Real.log_one] at hLog
  have hA' := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hA
  have ha := (hA'.const_sub 1)
  simp only [ENNReal.toReal_one,sub_self] at ha
  have hBin := Real.binEntropy_continuous.continuousAt.tendsto.comp ha
  simp only [Real.binEntropy_zero] at hBin
  have hh := (hB.add (ENNReal.tendsto_ofReal hLog)).add (ENNReal.tendsto_ofReal hBin)
  simp only [ENNReal.ofReal_zero,add_zero] at hh
  have hi := hA.inv
  simp only [inv_one] at hi
  simpa only [fixedGoodCost,mul_zero,Function.comp_apply] using ENNReal.Tendsto.mul hi (Or.inl one_ne_zero) hh
    (Or.inr ENNReal.one_ne_top)

end KineticRiesz.Pro.PrMany
