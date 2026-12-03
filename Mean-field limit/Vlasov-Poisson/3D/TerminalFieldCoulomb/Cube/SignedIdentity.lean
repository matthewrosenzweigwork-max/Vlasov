import Mathlib
import TerminalFieldCoulomb.Frozen.CoulombField
import TerminalFieldCoulomb.Hierarchy.AuxDynamics
import TerminalFieldCoulomb.Potential.Gradient
import TerminalFieldCoulomb.Cube.NewtonMultiplier

/-!
# The deterministic identity behind `cube_signed_estimate` (manuscript the corresponding source passage)

With `ψ = φ * φ` (source the corresponding source passage, the corresponding source passage), `ψ_a = φ_a * φ_a`, `K_a = K * ψ_a` and
`D_s = (K * φ_a) * (μ_s^x - ρ_s)` (source the corresponding source passage), the source identity (the corresponding source passage)

  `(K * ψ_a) * μ_s^x - E = φ_a * D_s + (K * ψ_a - K) * ρ_s`,  `E = K * ρ_s`,

holds pointwise.  Helpers only; the `cube_signed_estimate` also needs `cube_occupation`.

* `cube_signed_mollScale_conv`: `ψ_a = φ_a * φ_a` (rescaling of a convolution);
* `cube_signed_kernelSmooth_conv`: `K * ψ_a = φ_a * (K * φ_a)` (associativity, Fubini);
* `cube_signed_identity`: the identity for an integrable, essentially bounded `ρ`;
* `cube_signed_identity_field`: the same with `E = coulombField f s`, `ρ_s = spatialDensity f s`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped Convolution
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy

variable {φ ψ : Space → ℝ}

/-- `ψ = φ * φ` implies `ψ_a = φ_a * φ_a` for `a > 0`. -/
theorem cube_signed_mollScale_conv (hψφ : ∀ x, ψ x = ∫ y, φ y * φ (x - y)) {a : ℝ} (ha : 0 < a)
    (x : Space) : mollScale ψ a x = ∫ y, mollScale φ a y * mollScale φ a (x - y) := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure Space))
    (fun w => φ w * φ (a⁻¹ • x - w)) a⁻¹
  simp only [finrank_euclideanSpace_fin] at h
  unfold mollScale
  have e : ∀ y : Space, (a ^ 3)⁻¹ * φ (a⁻¹ • y) * ((a ^ 3)⁻¹ * φ (a⁻¹ • (x - y))) =
      ((a ^ 3)⁻¹ * (a ^ 3)⁻¹) * (φ (a⁻¹ • y) * φ (a⁻¹ • x - a⁻¹ • y)) := fun y => by
    rw [smul_sub]; ring
  simp_rw [e, integral_const_mul, h, hψφ, smul_eq_mul]
  have ha3 : (a ^ 3) ≠ 0 := by positivity
  rw [inv_pow, inv_inv, abs_of_pos (by positivity : (0 : ℝ) < a ^ 3)]
  field_simp

/-- `K * ψ_a = φ_a * (K * φ_a)` when `ψ = φ * φ` (associativity of convolution). -/
theorem cube_signed_kernelSmooth_conv (hφ : IsRadialMollifier φ)
    (hψφ : ∀ x, ψ x = ∫ y, φ y * φ (x - y)) {a : ℝ} (ha : 0 < a) (u : Space) :
    kernelSmooth ψ a u = ∫ y, mollScale φ a y • kernelSmooth φ a (u - y) := by
  set f := mollScale φ a with hf
  have hfc : Continuous f := hφ.continuous_mollScale a
  have hfs : HasCompactSupport f := hφ.hasCompactSupport_mollScale ha
  have hconv : ∀ φ' : Space → ℝ, kernelSmooth φ' a =
      mollScale φ' a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] coulombForce := by
    intro φ'; funext x; simp [convolution, kernelSmooth]
  have hψa : mollScale ψ a = f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
    funext x
    rw [cube_signed_mollScale_conv hψφ ha x]
    simp [convolution, hf]
  have hK : AEStronglyMeasurable coulombForce volume :=
    measurable_coulombForce'.aestronglyMeasurable
  have hKn : LocallyIntegrable (fun x => ‖coulombForce x‖) volume :=
    fun x => by
      obtain ⟨U, hU, hi⟩ := locallyIntegrable_coulombForce x
      exact ⟨U, hU, hi.norm⟩
  have hassoc := convolution_assoc (𝕜 := ℝ) (μ := volume) (ν := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (f := f) (g := f) (k := coulombForce) (x₀ := u)
    (fun x y z => by
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_smul])
    hfc.aestronglyMeasurable hfc.aestronglyMeasurable hK
    (Eventually.of_forall fun y =>
      hfs.convolutionExists_left _ hfc hfc.locallyIntegrable y)
    (Eventually.of_forall fun y =>
      hfs.norm.convolutionExists_left _ hfc.norm hKn y)
    (hfs.norm.convolutionExists_left _ hfc.norm
      (hfs.norm.continuous_convolution_left _ hfc.norm hKn).locallyIntegrable u)
  rw [hconv ψ, hψa, hassoc, ← hconv φ]
  simp [convolution, hf]

/-- The deterministic identity of manuscript the corresponding source passage: for `ψ = φ * φ`, an integrable, essentially
bounded density `ρ`, and `D(y) = (K * φ_a) * (μ^x - ρ)(y)`,
`(K * ψ_a) * μ^x - K * ρ = φ_a * D + (K * ψ_a - K) * ρ` at every point `z`. -/
theorem cube_signed_identity (hφ : IsRadialMollifier φ)
    (hψφ : ∀ x, ψ x = ∫ y, φ y * φ (x - y)) {a : ℝ} (ha : 0 < a) (N : ℕ) (x : Existence.Cfg N)
    {ρ : Space → ℝ} (hρ : Integrable ρ) {M : ℝ} (hM : ∀ᵐ y, |ρ y| ≤ M) (z : Space) :
    empSmoothField ψ a N x z - ∫ y, ρ y • coulombForce (z - y) =
      (∫ y, mollScale φ a y •
          (empSmoothField φ a N x (z - y) - ∫ w, ρ w • kernelSmooth φ a (z - y - w))) +
        ∫ y, ρ y • (kernelSmooth ψ a (z - y) - coulombForce (z - y)) := by
  obtain ⟨C, hC0, hC⟩ := norm_kernelSmooth_le hφ ha
  set f := mollScale φ a with hf
  have hfi : Integrable f := hφ.integrable_mollScale ha
  have hfc : Continuous f := hφ.continuous_mollScale a
  have hKc : Continuous (kernelSmooth φ a) := (hφ.contDiff_kernelSmooth ha).continuous
  have hfb : ∀ g : Space → Space, Continuous g → ∀ B, (∀ y, ‖g y‖ ≤ B) →
      Integrable (fun y => f y • g y) := by
    intro g hg B hB
    refine Integrable.mono' (hfi.norm.mul_const B)
      (hfi.aestronglyMeasurable.smul hg.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
  -- the empirical part: `(K * ψ_a) * μ^x = φ_a * ((K * φ_a) * μ^x)`
  have hEsum : (fun y => f y • empSmoothField φ a N x (z - y)) =
      fun y => (N : ℝ)⁻¹ • ∑ j, f y • kernelSmooth φ a (z - y - x j) := by
    funext y
    unfold empSmoothField
    rw [smul_comm, Finset.smul_sum]
  have hEint : ∀ j, Integrable (fun y => f y • kernelSmooth φ a (z - y - x j)) := fun j =>
    hfb _ (hKc.comp (by fun_prop)) C (fun y => hC _)
  have hI4 : Integrable (fun y => f y • empSmoothField φ a N x (z - y)) := by
    rw [hEsum]
    exact (integrable_finsetSum _ fun j _ => hEint j).smul ((N : ℝ)⁻¹)
  have hA : empSmoothField ψ a N x z = ∫ y, f y • empSmoothField φ a N x (z - y) := by
    rw [hEsum, integral_smul, integral_finsetSum _ fun j _ => hEint j]
    unfold empSmoothField
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cube_signed_kernelSmooth_conv hφ hψφ ha]
    congr 1
    funext y
    rw [sub_right_comm]
  -- the density part, by Fubini
  set F : Space × Space → Space := fun p => ρ p.1 • (f p.2 • kernelSmooth φ a (z - p.1 - p.2))
    with hFdef
  have hF : Integrable F (volume.prod volume) := by
    refine Integrable.mono' ((hρ.norm.mul_prod hfi.norm).mul_const C) ?_
      (Eventually.of_forall fun p => ?_)
    · exact hρ.aestronglyMeasurable.comp_fst.smul
        ((hfc.comp continuous_snd).smul (hKc.comp (by fun_prop))).aestronglyMeasurable
    · simp only [hFdef, norm_smul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (norm_nonneg _)
  have e1 : (fun w => ρ w • kernelSmooth ψ a (z - w)) = fun w => ∫ y, F (w, y) := by
    funext w
    simp only [hFdef]
    rw [integral_smul, cube_signed_kernelSmooth_conv hφ hψφ ha]
  have e2 : (fun y => f y • ∫ w, ρ w • kernelSmooth φ a (z - y - w)) =
      fun y => ∫ w, F (w, y) := by
    funext y
    simp only [hFdef]
    rw [← integral_smul]
    congr 1
    funext w
    rw [smul_comm, sub_right_comm]
  have hswap : ∫ w, ρ w • kernelSmooth ψ a (z - w) =
      ∫ y, f y • ∫ w, ρ w • kernelSmooth φ a (z - y - w) := by
    rw [e1, e2]
    exact integral_integral_swap (f := fun w y => F (w, y)) hF
  have hI1 : Integrable (fun w => ρ w • kernelSmooth ψ a (z - w)) := by
    rw [e1]; exact hF.integral_prod_left
  have hI2 : Integrable (fun y => f y • ∫ w, ρ w • kernelSmooth φ a (z - y - w)) := by
    rw [e2]; exact hF.integral_prod_right
  have hI3 : Integrable (fun w => ρ w • coulombForce (z - w)) :=
    (field_sup_bound_of_ae_le ρ hρ hM z).1
  simp_rw [smul_sub]
  rw [hA, integral_sub hI4 hI2, integral_sub hI1 hI3, hswap]
  abel

/-- `cube_signed_identity` with `E = coulombField f s` and `ρ_s = spatialDensity f s`. -/
theorem cube_signed_identity_field (hφ : IsRadialMollifier φ)
    (hψφ : ∀ x, ψ x = ∫ y, φ y * φ (x - y)) {a : ℝ} (ha : 0 < a) (N : ℕ) (x : Existence.Cfg N)
    (f : ℝ → Phase → ℝ) (s : ℝ) (hρ : Integrable (spatialDensity f s)) {M : ℝ}
    (hM : ∀ᵐ y, |spatialDensity f s y| ≤ M) (z : Space) :
    empSmoothField ψ a N x z - coulombField f s z =
      (∫ y, mollScale φ a y •
          (empSmoothField φ a N x (z - y) -
            ∫ w, spatialDensity f s w • kernelSmooth φ a (z - y - w))) +
        ∫ y, spatialDensity f s y • (kernelSmooth ψ a (z - y) - coulombForce (z - y)) :=
  cube_signed_identity hφ hψφ ha N x hρ hM z

end TerminalFieldCoulomb.Cube
