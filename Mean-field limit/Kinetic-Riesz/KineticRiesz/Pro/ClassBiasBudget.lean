module
public import KineticRiesz.Pro.ClassBiasField
/-! The logarithmic loss of the score is absorbed uniformly after the choice of H. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneB.LemStats
open Triple
variable {d n : ℕ} {E : Type*} [MeasurableSpace E]

theorem bias_budget {U C D : ℝ} (hU : 0 ≤ U) (hC : 0 ≤ C) (hD : 0 ≤ D) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.sqrt n * ((U / n) * (C * (2 * (H * Real.log n))^2)) +
      2 * Real.sqrt n * ((U / n) * D) ≤ (n:ℝ)^((-1:ℝ)/4) := by
  let A := 2 * U * (C * (2*H)^2 + D) + 1
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [log_power_budget (C := 2) (r := (-1:ℝ)/2) (t := (-1:ℝ)/4) hA
    (by norm_num) (by norm_num), eventually_ge_atTop 1] with n hn hn'
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hl := Real.log_natCast_nonneg n
  have h1 : Real.sqrt n / (n:ℝ) = (n:ℝ)^((-1:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,show (-1:ℝ)/2 = 1/2-1 by norm_num, Real.rpow_sub_one hn0.ne']
  have h2 : C * (2 * (H * Real.log n))^2 + D ≤
      (C*(2*H)^2+D) * (1+Real.log n)^2 := by
    rw [add_mul, ←mul_assoc (2:ℝ), mul_pow, ←mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
    · gcongr; linarith
    · exact le_mul_of_one_le_right hD (one_le_pow₀ (by linarith))
  rw [Real.rpow_two] at hn
  calc
    _ = 2 * U * (C * (2 * (H * Real.log n))^2 + D) * (Real.sqrt n / n) := by ring
    _ ≤ 2 * U * ((C*(2*H)^2+D) * (1+Real.log n)^2) * (n:ℝ)^((-1:ℝ)/2) := by
      rw [h1]; gcongr
    _ ≤ A * (1+Real.log n)^2 * (n:ℝ)^((-1:ℝ)/2) := by
      rw [← mul_assoc (2*U)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)
    _ ≤ _ := hn

theorem bias_join {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf' : ∫⁻ z, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal A)
    (hg' : ∫⁻ z, ‖g z‖ₑ ∂ν ≤ ENNReal.ofReal B)
    (hD : A+B ≤ D) :
    Measurable (fun z => |f z| + |g z|) ∧
      ∫⁻ z, ENNReal.ofReal (|f z| + |g z|) ∂ν ≤ ENNReal.ofReal D := by
  refine ⟨hf.abs.add hg.abs,?_⟩
  simp_rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
  rw [lintegral_add_left hf.enorm]
  refine (add_le_add hf' hg').trans ?_
  rw [← ENNReal.ofReal_add hA hB]
  exact ENNReal.ofReal_le_ofReal hD

#print axioms bias_budget
