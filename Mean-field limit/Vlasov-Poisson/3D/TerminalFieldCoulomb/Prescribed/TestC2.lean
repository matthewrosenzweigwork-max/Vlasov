import Mathlib
import TerminalFieldCoulomb.Prescribed.PresBackwardEq
import TerminalFieldCoulomb.Potential.KernelBounds

/-!
# `C²` packaging of the terminal tests and the tilted backward equation (A13 G1; the corresponding source passage, the corresponding source passage, the corresponding source passage)

`pres_backward_equation` needs a test `φ ∈ C²` with explicit bounds `|φ| ≤ A₀`, `‖Dφ‖ ≤ A₁`,
`‖D(Dφ)‖ ≤ A₂`. This file supplies them for the two tests of the source, at fixed `a`:

* `testH_C2`: `h(y, v) = K_a^ℓ(x - y)` (the corresponding source passage) is `C²` with `|h| ≤ C a⁻²`, `‖Dh‖ ≤ C a⁻³`,
  `‖D²h‖ ≤ C a⁻⁴`, `C` depending only on the mollifier (`prep_kernel_split` bounds
  `exists_bound_iteratedFDeriv_kernelSmooth`, transported through `z ↦ x - z.pos` and the
  coordinate projection; `‖iteratedFDeriv‖` is converted to `fderiv ∘ fderiv` by
  `norm_fderiv_fderiv_eq`);
* `expMul_C2` (generic) and `expTestH_C2`: `φ = e^{d h}` with
  `|φ| ≤ e^{|d| B₀}`, `‖Dφ‖ ≤ |d| e^{|d| B₀} B₁`, `‖D²φ‖ ≤ e^{|d| B₀}(d² B₁² + |d| B₂)`;
* `expTilt_backward` (generic chain rule, the corresponding source passage): if `u` solves the prescribed backward equation
  `∂ₛu = -(Du·(v, E) + ν Σᵢ D²u(eᵢ, eᵢ))`, then `w = e^{d(u - m)}` satisfies
  `∇w = d w ∇u` (in particular `∇_v w = d ∇_v u w`) and
  `(∂ₛ + v·∇_y + E·∇_v + νΔ_v) w = ν d² |∇_v u|² w`;
* `tilt_backward_equation`: the instance `u = P_{s,t} h` (the reviewed `pres_backward_equation`
  called with `φ = h`), giving the the corresponding source passage identity for `w = e^{d(u - m)}` at fixed `a, j`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped ContDiff NNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

universe u

theorem norm_fderiv_fderiv_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (z : X) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ = ‖iteratedFDeriv ℝ 2 f z‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem norm_negPosL_le : ‖-posL‖ ≤ 1 := by
  rw [norm_neg]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, posL_apply]; exact norm_pos_le z

theorem testH_eq (ψ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) :
    testH ψ a x ℓ = (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ) ∘
      ((fun w => kernelSmooth ψ a (w + x)) ∘ (-posL : Phase →L[ℝ] Space)) := by
  funext z
  simp [testH, kernelComponent, posL_apply, neg_add_eq_sub]

variable {ψ : Space → ℝ}

theorem norm_iteratedFDeriv_testH_le (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (x : Space)
    (ℓ : Fin 3) (j : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ j (testH ψ a x ℓ) z‖ ≤ ‖iteratedFDeriv ℝ j (kernelSmooth ψ a) (x - z.pos)‖ := by
  have hK : ContDiff ℝ ∞ (kernelSmooth ψ a) := hψ.contDiff_kernelSmooth ha
  have hKx : ContDiff ℝ ∞ (fun w => kernelSmooth ψ a (w + x)) := hK.comp (contDiff_id.add contDiff_const)
  have hc : ContDiff ℝ ∞ ((fun w => kernelSmooth ψ a (w + x)) ∘ (-posL : Phase →L[ℝ] Space)) :=
    hKx.comp (-posL : Phase →L[ℝ] Space).contDiff
  have hle : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [testH_eq]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hc.contDiffAt hle).trans ?_
  have hp : ‖(EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; simpa using PiLp.norm_apply_le w ℓ
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hKx z hle]
  have h2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j (fun w => kernelSmooth ψ a (w + x)) ((-posL : Phase →L[ℝ] Space) z))
    (fun _ : Fin j => (-posL : Phase →L[ℝ] Space))
  have h3 : ∏ _i : Fin j, ‖(-posL : Phase →L[ℝ] Space)‖ ≤ 1 :=
    by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) norm_negPosL_le
  have h4 : iteratedFDeriv ℝ j (fun w => kernelSmooth ψ a (w + x)) ((-posL : Phase →L[ℝ] Space) z) =
      iteratedFDeriv ℝ j (kernelSmooth ψ a) (x - z.pos) := by
    rw [iteratedFDeriv_comp_add_right]
    congr 1
    simp [posL_apply, neg_add_eq_sub]
  rw [h4] at h2 ⊢
  calc ‖(EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ)‖ * ‖_‖
      ≤ 1 * (‖iteratedFDeriv ℝ j (kernelSmooth ψ a) (x - z.pos)‖ * 1) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    _ = _ := by ring


section ExpC2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem hasFDerivAt_exp_mul {g : X → ℝ} {g' : X →L[ℝ] ℝ} {z : X} (hg : HasFDerivAt g g' z) (d : ℝ) :
    HasFDerivAt (fun z => Real.exp (d * g z)) ((d * Real.exp (d * g z)) • g') z := by
  have h := (Real.hasDerivAt_exp (d * g z)).comp_hasFDerivAt z (hg.const_mul d)
  rw [smul_smul, mul_comm] at h
  exact h

set_option synthInstance.maxHeartbeats 200000 in
theorem expMul_C2 {g : X → ℝ} (hg : ContDiff ℝ 2 g) {B₀ B₁ B₂ : ℝ} (h0 : ∀ z, |g z| ≤ B₀)
    (h1 : ∀ z, ‖fderiv ℝ g z‖ ≤ B₁) (h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ B₂) (d : ℝ) :
    ContDiff ℝ 2 (fun z => Real.exp (d * g z)) ∧
      (∀ z, |Real.exp (d * g z)| ≤ Real.exp (|d| * B₀)) ∧
      (∀ z, ‖fderiv ℝ (fun z => Real.exp (d * g z)) z‖ ≤ |d| * Real.exp (|d| * B₀) * B₁) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Real.exp (d * g z))) z‖ ≤
        Real.exp (|d| * B₀) * (d ^ 2 * B₁ ^ 2 + |d| * B₂) := by
  have hgd : ∀ z, HasFDerivAt g (fderiv ℝ g z) z := fun z =>
    ((hg.differentiable (by norm_num)) z).hasFDerivAt
  have hgdd : ∀ z, HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z := fun z =>
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z).hasFDerivAt
  have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans (h1 0)
  have hexp : ∀ z, Real.exp (d * g z) ≤ Real.exp (|d| * B₀) := fun z => by
    refine Real.exp_le_exp.2 ?_
    calc d * g z ≤ |d * g z| := le_abs_self _
      _ = |d| * |g z| := abs_mul _ _
      _ ≤ |d| * B₀ := mul_le_mul_of_nonneg_left (h0 z) (abs_nonneg _)
  have hfd : fderiv ℝ (fun z => Real.exp (d * g z)) =
      fun z => (d * Real.exp (d * g z)) • fderiv ℝ g z :=
    funext fun z => (hasFDerivAt_exp_mul (hgd z) d).fderiv
  have hc : ∀ z, HasFDerivAt (fun z => d * Real.exp (d * g z))
      (d • ((d * Real.exp (d * g z)) • fderiv ℝ g z)) z := fun z =>
    (hasFDerivAt_exp_mul (hgd z) d).const_mul d
  have hdd : ∀ z, HasFDerivAt (fderiv ℝ (fun z => Real.exp (d * g z)))
      ((d * Real.exp (d * g z)) • fderiv ℝ (fderiv ℝ g) z +
        (d • ((d * Real.exp (d * g z)) • fderiv ℝ g z)).smulRight (fderiv ℝ g z)) z := by
    intro z
    rw [hfd]
    exact (hc z).smul (hgdd z)
  refine ⟨Real.contDiff_exp.comp (contDiff_const.mul hg), fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]; exact hexp z
  · rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := hexp z
    have := h1 z
    gcongr
  · rw [(hdd z).fderiv]
    have he := hexp z
    have hg1 := h1 z
    have hg2 := h2 z
    have hE0 : 0 ≤ Real.exp (d * g z) := (Real.exp_pos _).le
    have hd : |d| * |d| = d ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
    have hA : ‖(d * Real.exp (d * g z)) • fderiv ℝ (fderiv ℝ g) z‖ ≤
        |d| * Real.exp (|d| * B₀) * B₂ := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hE0]
      gcongr
    have hc1 : ‖d • (d * Real.exp (d * g z)) • fderiv ℝ g z‖ ≤
        |d| * (|d| * Real.exp (|d| * B₀) * B₁) := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      gcongr
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hE0]
      gcongr
    have hB : ‖(d • (d * Real.exp (d * g z)) • fderiv ℝ g z).smulRight (fderiv ℝ g z)‖ ≤
        |d| * (|d| * Real.exp (|d| * B₀) * B₁) * B₁ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      gcongr
    calc _ ≤ ‖(d * Real.exp (d * g z)) • fderiv ℝ (fderiv ℝ g) z‖ +
          ‖(d • (d * Real.exp (d * g z)) • fderiv ℝ g z).smulRight (fderiv ℝ g z)‖ :=
          norm_add_le (E := X →L[ℝ] X →L[ℝ] ℝ) _ _
      _ ≤ |d| * Real.exp (|d| * B₀) * B₂ + |d| * (|d| * Real.exp (|d| * B₀) * B₁) * B₁ :=
          add_le_add hA hB
      _ = Real.exp (|d| * B₀) * (d ^ 2 * B₁ ^ 2 + |d| * B₂) := by rw [← hd]; ring

end ExpC2

/-- The tilted function `w(r, z) = exp(d (u(r, z) - m))` (the corresponding source passage). -/
noncomputable def expTilt (d m : ℝ) (u : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  Real.exp (d * (u r z - m))

set_option synthInstance.maxHeartbeats 200000 in
theorem expTilt_backward {u : ℝ → Phase → ℝ} {Du : ℝ → Phase → Phase →L[ℝ] ℝ}
    {D2u : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ)} {E : ℝ → Space → Space} {ν d m s : ℝ}
    {z : Phase} (hu1 : ∀ z', HasFDerivAt (u s) (Du s z') z')
    (hu2 : HasFDerivAt (Du s) (D2u s z) z)
    (hut : HasDerivAt (fun r => u r z)
      (-(Du s z (phase z.vel (E s z.pos)) + ν * ∑ i, D2u s z (velE i) (velE i))) s) :
    HasFDerivAt (expTilt d m u s) ((d * expTilt d m u s z) • Du s z) z ∧
      HasFDerivAt (fun z' => (d * expTilt d m u s z') • Du s z')
        ((d * expTilt d m u s z) • D2u s z +
          ((d * (d * expTilt d m u s z)) • Du s z).smulRight (Du s z)) z ∧
      HasDerivAt (fun r => expTilt d m u r z)
        (-(((d * expTilt d m u s z) • Du s z) (phase z.vel (E s z.pos)) +
            ν * ∑ i, ((d * expTilt d m u s z) • D2u s z +
              ((d * (d * expTilt d m u s z)) • Du s z).smulRight (Du s z)) (velE i) (velE i)) +
          ν * d ^ 2 * (∑ i, (Du s z (velE i)) ^ 2) * expTilt d m u s z) s := by
  have h1 : ∀ z', HasFDerivAt (expTilt d m u s) ((d * expTilt d m u s z') • Du s z') z' := by
    intro z'
    have h := (Real.hasDerivAt_exp (d * (u s z' - m))).comp_hasFDerivAt z'
      (((hu1 z').sub_const m).const_mul d)
    rw [smul_smul, mul_comm] at h
    exact h
  have hc : HasFDerivAt (fun z' => d * expTilt d m u s z')
      (d • ((d * expTilt d m u s z) • Du s z)) z := (h1 z).const_mul d
  have h2 := hc.smul hu2
  refine ⟨h1 z, ?_, ?_⟩
  · rw [smul_smul] at h2; exact h2
  · have ht := (Real.hasDerivAt_exp (d * (u s z - m))).comp s ((hut.sub_const m).const_mul d)
    have ht' : HasDerivAt (fun r => expTilt d m u r z) (Real.exp (d * (u s z - m)) *
        (d * -(Du s z (phase z.vel (E s z.pos)) + ν * ∑ i, D2u s z (velE i) (velE i)))) s := ht
    refine ht'.congr_deriv ?_
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, expTilt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring_nf
    rw [← Finset.mul_sum]
    ring


/-- **`C²` packaging of `h = K_a^ℓ(x - ·)`** (the corresponding source passage): `C` depends only on the mollifier `ψ` and is
chosen before `a`, `x`, `ℓ`. -/
theorem testH_C2 (hψ : IsRadialMollifier ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ (x : Space) (ℓ : Fin 3),
      ContDiff ℝ 2 (testH ψ a x ℓ) ∧ (∀ z, |testH ψ a x ℓ z| ≤ C * (a ^ 2)⁻¹) ∧
      (∀ z, ‖fderiv ℝ (testH ψ a x ℓ) z‖ ≤ C * (a ^ 3)⁻¹) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (testH ψ a x ℓ)) z‖ ≤ C * (a ^ 4)⁻¹ := by
  obtain ⟨C0, hC0, h0⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 0
  obtain ⟨C1, hC1, h1⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 1
  obtain ⟨C2, hC2, h2⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 2
  refine ⟨C0 + C1 + C2, by positivity, fun a ha x ℓ => ?_⟩
  have hbd : ∀ (j : ℕ) (Cj : ℝ), 0 ≤ Cj → (∀ y : Space,
      ‖iteratedFDeriv ℝ j (kernelSmooth ψ a) y‖ ≤ Cj * ((max ‖y‖ a) ^ (2 + j))⁻¹) →
      Cj ≤ C0 + C1 + C2 → ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (testH ψ a x ℓ) z‖ ≤ (C0 + C1 + C2) * (a ^ (2 + j))⁻¹ := by
    intro j Cj hCj hj hle z
    refine (norm_iteratedFDeriv_testH_le hψ ha x ℓ j z).trans ((hj _).trans ?_)
    have hinv : ((max ‖x - z.pos‖ a) ^ (2 + j))⁻¹ ≤ (a ^ (2 + j))⁻¹ :=
      inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le (le_max_right _ _) _)
    have : 0 ≤ ((max ‖x - z.pos‖ a) ^ (2 + j))⁻¹ := by
      have : 0 < max ‖x - z.pos‖ a := lt_max_of_lt_right ha
      positivity
    calc Cj * ((max ‖x - z.pos‖ a) ^ (2 + j))⁻¹ ≤ Cj * (a ^ (2 + j))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hCj
      _ ≤ (C0 + C1 + C2) * (a ^ (2 + j))⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  have hK : ContDiff ℝ ∞ (kernelSmooth ψ a) := hψ.contDiff_kernelSmooth ha
  refine ⟨?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [testH_eq]
    exact ((EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).contDiff.comp
      ((hK.comp (contDiff_id.add contDiff_const)).comp
        (-posL : Phase →L[ℝ] Space).contDiff)).of_le (WithTop.coe_le_coe.2 le_top)
  · have := hbd 0 C0 hC0 (h0 a ha) (by linarith) z
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  · have := hbd 1 C1 hC1 (h1 a ha) (by linarith) z
    rwa [norm_iteratedFDeriv_one] at this
  · have := hbd 2 C2 hC2 (h2 a ha) (by linarith) z
    rwa [← norm_fderiv_fderiv_eq] at this

/-- **`C²` packaging of `φ = e^{d h}`** (the corresponding source passage): with the constant `C` of `testH_C2`, chosen before
`a, x, ℓ, d`. -/
theorem expTestH_C2 (hψ : IsRadialMollifier ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ (x : Space) (ℓ : Fin 3) (d : ℝ),
      ContDiff ℝ 2 (fun z => Real.exp (d * testH ψ a x ℓ z)) ∧
      (∀ z, |Real.exp (d * testH ψ a x ℓ z)| ≤ Real.exp (|d| * (C * (a ^ 2)⁻¹))) ∧
      (∀ z, ‖fderiv ℝ (fun z => Real.exp (d * testH ψ a x ℓ z)) z‖ ≤
        |d| * Real.exp (|d| * (C * (a ^ 2)⁻¹)) * (C * (a ^ 3)⁻¹)) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Real.exp (d * testH ψ a x ℓ z))) z‖ ≤
        Real.exp (|d| * (C * (a ^ 2)⁻¹)) *
          (d ^ 2 * (C * (a ^ 3)⁻¹) ^ 2 + |d| * (C * (a ^ 4)⁻¹)) := by
  obtain ⟨C, hC, h⟩ := testH_C2 hψ
  exact ⟨C, hC, fun a ha x ℓ d =>
    let H := h a ha x ℓ
    expMul_C2 H.1 H.2.1 H.2.2.1 H.2.2.2 d⟩

set_option maxHeartbeats 400000 in
/-- **The tilted backward equation** (the corresponding source passage) at fixed `a, j`, for `u(s) = P_{s,t} h`,
`h = K_a^ℓ(x - ·)`. `C` (from `testH_C2`) depends only on `ψ`; `C₁, C₂` (from
`pres_backward_equation`) only on `B, B₂, T, a` (and `ψ`), and are chosen before the probability
space, the Brownian motion, `ν`, the field, `x`, `ℓ`, `t`, `d`, `m`. Conclusions: the reviewed
`pres_backward_equation` for `φ = h`, and for every `d, m` and `0 < s < t` the function
`w = e^{d(u - m)}` (`expTilt`) satisfies `∇w = d w ∇u`, has second derivative
`d w D²u + d² w Du ⊗ Du`, and `∂ₛw = -(Dw·(v, E) + ν Σᵢ D²w(eᵢ, eᵢ)) + ν d² |∇_v u|² w`. -/
theorem tilt_backward_equation (hψ : IsRadialMollifier ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B B₂ T M : ℝ}, 0 ≤ B → ∀ a : ℝ, 0 < a → ∃ C₁ C₂ : ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ, 0 ≤ ν →
      ∀ {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}, IsC1SpaceField E DE →
        (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
        (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
      ∀ (x : Space) (ℓ : Fin 3) (t : ℝ), t ≤ T →
      ∃ (Du : ℝ → Phase → Phase →L[ℝ] ℝ) (D2u : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ)),
        Continuous (fun p : ℝ × Phase => presTransition P Bm ν E p.1 t (testH ψ a x ℓ) p.2) ∧
        ContinuousOn (uncurry Du) (Icc (t - T) t ×ˢ univ) ∧
        ContinuousOn (uncurry D2u) (Icc (t - T) t ×ˢ univ) ∧
        (∀ s ∈ Icc (t - T) t, ∀ z,
          HasFDerivAt (presTransition P Bm ν E s t (testH ψ a x ℓ)) (Du s z) z ∧
          HasFDerivAt (Du s) (D2u s z) z ∧
          |presTransition P Bm ν E s t (testH ψ a x ℓ) z| ≤ C * (a ^ 2)⁻¹ ∧ ‖Du s z‖ ≤ C₁ ∧
          ‖D2u s z‖ ≤ C₂) ∧
        (∀ s ∈ Ioo 0 t, ∀ z : Phase,
          HasDerivAt (fun r => presTransition P Bm ν E r t (testH ψ a x ℓ) z)
            (-(Du s z (phase z.vel (E s z.pos)) + ν * ∑ i, D2u s z (velE i) (velE i))) s) ∧
        ∀ d m : ℝ, ∀ s ∈ Ioo 0 t, ∀ z : Phase,
          let u : ℝ → Phase → ℝ := fun r z' => presTransition P Bm ν E r t (testH ψ a x ℓ) z'
          HasFDerivAt (expTilt d m u s) ((d * expTilt d m u s z) • Du s z) z ∧
          HasFDerivAt (fun z' => (d * expTilt d m u s z') • Du s z')
            ((d * expTilt d m u s z) • D2u s z +
              ((d * (d * expTilt d m u s z)) • Du s z).smulRight (Du s z)) z ∧
          HasDerivAt (fun r => expTilt d m u r z)
            (-(((d * expTilt d m u s z) • Du s z) (phase z.vel (E s z.pos)) +
                ν * ∑ i, ((d * expTilt d m u s z) • D2u s z +
                  ((d * (d * expTilt d m u s z)) • Du s z).smulRight (Du s z)) (velE i) (velE i)) +
              ν * d ^ 2 * (∑ i, (Du s z (velE i)) ^ 2) * expTilt d m u s z) s := by
  obtain ⟨C, hC, hH⟩ := testH_C2 hψ
  refine ⟨C, hC, fun {B B₂ T M} hB a ha => ?_⟩
  obtain ⟨C₁, C₂, hbe⟩ := pres_backward_equation.{u} (B := B) (B₂ := B₂) (T := T)
    (A₀ := C * (a ^ 2)⁻¹) (A₁ := C * (a ^ 3)⁻¹) (A₂ := C * (a ^ 4)⁻¹) (M := M) hB
  refine ⟨C₁, C₂, fun P _ Bm hBm ν hν E DE D2E hE hD2 hD2c hM hDE hD2E x ℓ t htT => ?_⟩
  obtain ⟨hc2, hb0, hb1, hb2⟩ := hH a ha x ℓ
  obtain ⟨Du, D2u, hcont, hDuc, hD2uc, hprops, hpde⟩ :=
    hbe P Bm hBm ν hν hE hD2 hD2c hM hDE hD2E _ hc2 hb0 hb1 hb2 t htT
  refine ⟨Du, D2u, hcont, hDuc, hD2uc, hprops, hpde, fun d m s hs z => ?_⟩
  have hsS : s ∈ Icc (t - T) t := ⟨by linarith [hs.1, hs.2], hs.2.le⟩
  exact expTilt_backward (fun z' => (hprops s hsS z').1) (hprops s hsS z).2.1 (hpde s hs z)

end TerminalFieldCoulomb.Prescribed
