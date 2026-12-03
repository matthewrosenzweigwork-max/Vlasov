import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.NewtonFormula
import TerminalFieldCoulomb.Potential.Gradient
import TerminalFieldCoulomb.Potential.KernelSplit

/-! Node `prep_kernel_split`, second part: `‖D^j K_a(x)‖ ≤ C_j (‖x‖ ∨ a)^{-2-j}`. -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

theorem coulombForce_smul {c : ℝ} (hc : 0 < c) (z : Space) :
    coulombForce (c • z) = (c ^ 2)⁻¹ • coulombForce z := by
  unfold coulombForce
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
  by_cases hz : z = 0
  · simp [hz]
  · have : 0 < ‖z‖ := norm_pos_iff.mpr hz
    congr 1
    field_simp

theorem mollScale_one (ψ : Space → ℝ) (y : Space) : mollScale ψ 1 y = ψ y := by
  simp [mollScale]

namespace IsRadialMollifier

variable {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ)
include hψ

omit hψ in
/-- Scaling: `K_a(x) = a⁻² K₁(x/a)`. -/
theorem kernelSmooth_scale {a : ℝ} (ha : 0 < a) (x : Space) :
    kernelSmooth ψ a x = (a ^ 2)⁻¹ • kernelSmooth ψ 1 (a⁻¹ • x) := by
  unfold kernelSmooth
  have h := Measure.integral_comp_smul (μ := (volume : Measure Space))
    (fun y => mollScale ψ a y • coulombForce (x - y)) a
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [h3] at h
  have habs : |(a ^ 3)⁻¹| = (a ^ 3)⁻¹ := abs_of_pos (by positivity)
  rw [habs] at h
  have e : ∀ w : Space, mollScale ψ a (a • w) • coulombForce (x - a • w) =
      (a ^ 3)⁻¹ • ((a ^ 2)⁻¹ • (mollScale ψ 1 w • coulombForce (a⁻¹ • x - w))) := by
    intro w
    have h1 : mollScale ψ a (a • w) = (a ^ 3)⁻¹ * ψ w := by
      simp [mollScale, smul_smul, ha.ne']
    have h2 : x - a • w = a • (a⁻¹ • x - w) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [h1, h2, coulombForce_smul ha, mollScale_one]
    simp only [smul_smul]
    congr 1
    ring
  simp_rw [e] at h
  rw [integral_smul, integral_smul] at h
  have key : (a ^ 3)⁻¹ • ∫ y, mollScale ψ a y • coulombForce (x - y) =
      (a ^ 3)⁻¹ • ((a ^ 2)⁻¹ • ∫ w, mollScale ψ 1 w • coulombForce (a⁻¹ • x - w)) := h.symm
  exact smul_right_injective _ (inv_ne_zero (by positivity)) key

theorem norm_iteratedFDeriv_kernelSmooth {a : ℝ} (ha : 0 < a) (j : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ j (kernelSmooth ψ a) x‖ =
      (a ^ 2)⁻¹ * (a⁻¹) ^ j * ‖iteratedFDeriv ℝ j (kernelSmooth ψ 1) (a⁻¹ • x)‖ := by
  have hK1 : ContDiff ℝ ∞ (kernelSmooth ψ 1) := hψ.contDiff_kernelSmooth one_pos
  have hK1j : ContDiff ℝ j (kernelSmooth ψ 1) := hK1.of_le (by exact_mod_cast le_top)
  have hfun : kernelSmooth ψ a =
      fun z => (a ^ 2)⁻¹ • (fun w => kernelSmooth ψ 1 (a⁻¹ • w)) z :=
    funext (fun z => kernelSmooth_scale (ψ := ψ) ha z)
  have hcd : ContDiffAt ℝ j (fun w => kernelSmooth ψ 1 (a⁻¹ • w)) x :=
    (hK1j.comp (contDiff_const_smul a⁻¹)).contDiffAt
  rw [hfun, iteratedFDeriv_const_smul_apply' hcd,
    iteratedFDeriv_comp_const_smul a⁻¹ hK1j]
  simp only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (a ^ 2)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ (a⁻¹) ^ j), mul_assoc]

/-- Bound on the derivatives of `K₁` on the ball of radius `2`. -/
theorem exists_bound_kernelSmooth_one (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Space, ‖z‖ ≤ 2 → ‖iteratedFDeriv ℝ j (kernelSmooth ψ 1) z‖ ≤ M := by
  have hK1 : ContDiff ℝ ∞ (kernelSmooth ψ 1) := hψ.contDiff_kernelSmooth one_pos
  have hcont : Continuous (fun z => ‖iteratedFDeriv ℝ j (kernelSmooth ψ 1) z‖) :=
    (hK1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  have := hM z (by simpa using hz)
  rw [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact this.trans (le_max_left _ _)

/-- **`prep_kernel_split`, clause `‖D^j K_a(x)‖ ≤ C_j (‖x‖ ∨ a)^{-2-j}`.**
The constant `C_j` depends only on the mollifier `ψ` (and `j`), and is chosen before `a` and `x`;
the estimate holds for every `a > 0` (in particular for `a ∈ (0,1)`) and every `x`. -/
theorem exists_bound_iteratedFDeriv_kernelSmooth (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ x : Space,
      ‖iteratedFDeriv ℝ j (kernelSmooth ψ a) x‖ ≤ C * ((max ‖x‖ a) ^ (2 + j))⁻¹ := by
  obtain ⟨M, hM0, hM⟩ := hψ.exists_bound_kernelSmooth_one j
  refine ⟨2 ^ (2 + j) * M, by positivity, fun a ha x => ?_⟩
  have hK1 : ContDiff ℝ ∞ (kernelSmooth ψ 1) := hψ.contDiff_kernelSmooth one_pos
  rcases le_or_gt ‖x‖ a with hxa | hxa
  · rw [max_eq_right hxa, hψ.norm_iteratedFDeriv_kernelSmooth ha j x]
    have hz : ‖a⁻¹ • x‖ ≤ 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha]
      linarith
    have h1 := hM _ hz
    have h2 : (a ^ 2)⁻¹ * (a⁻¹) ^ j = ((a ^ (2 + j)))⁻¹ := by
      rw [pow_add, mul_inv, inv_pow]
    rw [h2]
    have h3 : (1 : ℝ) ≤ 2 ^ (2 + j) := one_le_pow₀ (by norm_num)
    calc ((a ^ (2 + j)))⁻¹ * ‖iteratedFDeriv ℝ j (kernelSmooth ψ 1) (a⁻¹ • x)‖
        ≤ ((a ^ (2 + j)))⁻¹ * M := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((a ^ (2 + j)))⁻¹ * (2 ^ (2 + j) * M) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = 2 ^ (2 + j) * M * ((a ^ (2 + j)))⁻¹ := by ring
  · have hxpos : 0 < ‖x‖ := ha.trans hxa
    rw [max_eq_left hxa.le]
    set a' : ℝ := ‖x‖ / 2 with ha'
    have ha'pos : 0 < a' := by positivity
    have ha'lt : a' < ‖x‖ := by rw [ha']; linarith
    -- both `K_a` and `K_{a'}` coincide with `K` near `x`
    have hev : kernelSmooth ψ a =ᶠ[𝓝 x] kernelSmooth ψ a' := by
      have hopen : {z : Space | max a a' < ‖z‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (max_lt hxa ha'lt)
      filter_upwards [hopen] with z hz
      rw [hψ.kernelSmooth_eq_of_gt ha (lt_of_le_of_lt (le_max_left _ _) hz),
        hψ.kernelSmooth_eq_of_gt ha'pos (lt_of_le_of_lt (le_max_right _ _) hz)]
    have hit := (hev.iteratedFDeriv ℝ j).self_of_nhds
    rw [hit, hψ.norm_iteratedFDeriv_kernelSmooth ha'pos j x]
    have hz : ‖a'⁻¹ • x‖ ≤ 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ha'pos.le, inv_mul_le_iff₀ ha'pos, ha']
      linarith
    have h1 := hM _ hz
    have h2 : (a' ^ 2)⁻¹ * (a'⁻¹) ^ j = 2 ^ (2 + j) * ((‖x‖ ^ (2 + j)))⁻¹ := by
      rw [ha', pow_add]
      have : ‖x‖ ≠ 0 := hxpos.ne'
      field_simp
      rw [div_pow, pow_add]
      field_simp
    rw [h2]
    calc 2 ^ (2 + j) * ((‖x‖ ^ (2 + j)))⁻¹ *
          ‖iteratedFDeriv ℝ j (kernelSmooth ψ 1) (a'⁻¹ • x)‖
        ≤ 2 ^ (2 + j) * ((‖x‖ ^ (2 + j)))⁻¹ * M :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 ^ (2 + j) * M * ((‖x‖ ^ (2 + j)))⁻¹ := by ring

end IsRadialMollifier

end TerminalFieldCoulomb.Potential
