import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqPointwise
import TerminalFieldCoulomb.Hierarchy.RetFieldDiv

/-!
# Integrated exact-derivative terms (`hier_smooth_regularity`, the corresponding source passage)

The transport term `∫ D(χ G(F))(retField) = 0` and the diffusion integration by parts
`∫ χ D(Φ∘F)(e) Dφ(e) = −∫ Φ(F) (Dχ(e) Dφ(e) + χ D²φ(e,e))`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Integrated

variable {k : ℕ}

theorem contDiff_expWt {φ H : (Fin k → Phase1) → ℝ} {n : ℕ} (hφ : ContDiff ℝ n φ)
    (hH : ContDiff ℝ n H) : ContDiff ℝ n (expWt φ H) :=
  (Real.contDiff_exp.comp hφ).mul hH

theorem contDiff_thG {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 2 Θ) : ContDiff ℝ 1 (thG Θ) := by
  have h1 : ContDiff ℝ 1 (deriv Θ) := by
    have h : ContDiff ℝ (1 + 1) Θ := by norm_num; exact hΘ
    exact (contDiff_succ_iff_deriv.1 h).2.2
  exact (contDiff_id.mul h1).sub (hΘ.of_le (by norm_num))

theorem contDiff_thPhi {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 2 Θ) : ContDiff ℝ 1 (thPhi Θ) := by
  have h1 : ContDiff ℝ 1 (deriv Θ) := by
    have h : ContDiff ℝ (1 + 1) Θ := by norm_num; exact hΘ
    exact (contDiff_succ_iff_deriv.1 h).2.2
  exact (contDiff_id.mul h1).sub ((contDiff_const.mul (hΘ.of_le (by norm_num))))

/-- **Transport term** (`div retField = 0`): `∫ D(χ · G(F))(retField) = 0`. -/
theorem integral_transport_eq_zero {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space}
    {s : ℝ} {φ H χ : (Fin k → Phase1) → ℝ} {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 2 Θ)
    (hφ : ContDiff ℝ 1 φ) (hH : ContDiff ℝ 1 H) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hrf : Continuous (retField ψ ζ a N E s : (Fin k → Phase1) → Fin k → Phase1)) :
    ∫ Z, fderiv ℝ (fun z => χ z * thG Θ (expWt φ H z)) Z (retField ψ ζ a N E s Z) = 0 :=
  integral_fderiv_retField_eq_zero (g := fun z => χ z * thG Θ (expWt φ H z))
    (hχ.mul ((contDiff_thG hΘ).comp (contDiff_expWt hφ hH))) (hχc.mul_right) hrf

/-- Integration by parts in a coordinate direction. -/
theorem integral_mul_fderiv_ibp {f h : (Fin k → Phase1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hh : ContDiff ℝ 1 h) (v : Fin k → Phase1) :
    ∫ z, f z * fderiv ℝ h z v = -∫ z, fderiv ℝ f z v * h z := by
  have := isAddHaar_volume_markCarrier k
  have hhc : Continuous h := hh.continuous
  have hhd : Continuous fun z => fderiv ℝ h z v :=
    (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfdc : Continuous fun z => fderiv ℝ f z v :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfdS : HasCompactSupport fun z => fderiv ℝ f z v :=
    (hfs.fderiv ℝ).comp_left (g := fun L : (Fin k → Phase1) →L[ℝ] ℝ => L v) (by simp)
  have I1 : Integrable (fun z => fderiv ℝ f z v * h z) :=
    (hfdc.mul hhc).integrable_of_hasCompactSupport hfdS.mul_right
  have I2 : Integrable (fun z => f z * fderiv ℝ h z v) :=
    (hf.continuous.mul hhd).integrable_of_hasCompactSupport hfs.mul_right
  have I3 : Integrable (fun z => f z * h z) :=
    (hf.continuous.mul hhc).integrable_of_hasCompactSupport hfs.mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f) (g := h) (v := v)
    I1 I2 I3 (fun x _ => (hf.differentiable (by norm_num)) x)
    (fun x _ => (hh.differentiable (by norm_num)) x)

/-- **Diffusion term**: `∫ χ D(Φ∘F)(e) Dφ(e) = −∫ Φ(F) (Dχ(e) Dφ(e) + χ D²φ(e,e))`. -/
theorem integral_diffusion_term {φ H χ : (Fin k → Phase1) → ℝ} {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ 2 Θ) (hφ : ContDiff ℝ 2 φ) (hH : ContDiff ℝ 1 H) (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (v : Fin k → Phase1) :
    ∫ Z, χ Z * fderiv ℝ φ Z v * fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z v =
      -∫ Z, (fderiv ℝ χ Z v * fderiv ℝ φ Z v + χ Z * fderiv ℝ (fderiv ℝ φ) Z v v) *
        thPhi Θ (expWt φ H Z) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hDφ : ContDiff ℝ 1 (fun z => fderiv ℝ φ z v) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hf : ContDiff ℝ 1 (fun z => χ z * fderiv ℝ φ z v) := hχ.mul hDφ
  have hfs : HasCompactSupport (fun z => χ z * fderiv ℝ φ z v) := hχc.mul_right
  have := integral_mul_fderiv_ibp hf hfs ((contDiff_thPhi hΘ).comp (contDiff_expWt hφ1 hH)) v
  have e1 : ∀ Z, fderiv ℝ (fun z => χ z * fderiv ℝ φ z v) Z v =
      fderiv ℝ χ Z v * fderiv ℝ φ Z v + χ Z * fderiv ℝ (fderiv ℝ φ) Z v v := fun Z => by
    have h1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) Z) Z :=
      (((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) Z).hasFDerivAt
    have h2 := h1.clm_apply (hasFDerivAt_const v Z)
    have h3 := ((hχ.differentiable (by norm_num)) Z).hasFDerivAt.mul h2
    rw [show (fun z => χ z * fderiv ℝ φ z v) = χ * (fun z => fderiv ℝ φ z v) from rfl, h3.fderiv]
    simp
    ring
  have e2 : ∀ Z, χ Z * fderiv ℝ φ Z v * fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z v =
      (χ Z * fderiv ℝ φ Z v) * fderiv ℝ (thPhi Θ ∘ expWt φ H) Z v := fun Z => rfl
  simp only [e2]
  rw [this]
  simp only [e1]
  congr 1

theorem measurable_Kflux {J C : (Fin k → Phase1) → Fin k → Space}
    (hJ : ∀ i, Measurable fun Z => J Z i) (hC : ∀ i, Measurable fun Z => C Z i) :
    Measurable fun Z => ∑ i, vIn i (J Z i + C Z i) :=
  Finset.measurable_sum _ fun i _ => (vIn i).continuous.measurable.comp ((hJ i).add (hC i))

theorem norm_Kflux_le (J C : Fin k → Space) {M : ℝ} (hJ : ∀ i, ‖J i‖ ≤ M) (hC : ∀ i, ‖C i‖ ≤ M) :
    ‖∑ i, vIn i (J i + C i)‖ ≤ (∑ i : Fin k, ‖(vIn i : Space →L[ℝ] (Fin k → Phase1))‖) * (2 * M) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine ((vIn i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_add_le _ _).trans (by linarith [hJ i, hC i])

/-- A continuous coefficient times a continuous-linear functional applied to a measurable field
dominated by a continuous majorant is integrable. -/
theorem integrable_coef_clm_apply {p : (Fin k → Phase1) → ℝ} {g : (Fin k → Phase1) → (Fin k → Phase1) →L[ℝ] ℝ}
    (hp : Continuous p) (hg : Continuous g) {K : (Fin k → Phase1) → Fin k → Phase1}
    (hKm : Measurable K) {Mf : (Fin k → Phase1) → ℝ} (hMf : Continuous Mf)
    (hK : ∀ᵐ Z, ‖K Z‖ ≤ Mf Z)
    (hcs : HasCompactSupport fun Z => |p Z| * ‖g Z‖) :
    Integrable fun Z => p Z * g Z (K Z) := by
  have := isAddHaar_volume_markCarrier k
  have hb : Continuous fun Z => |p Z| * ‖g Z‖ * |Mf Z| :=
    ((hp.abs).mul hg.norm).mul hMf.abs
  have hbs : HasCompactSupport fun Z => |p Z| * ‖g Z‖ * |Mf Z| := hcs.mul_right
  refine Integrable.mono' (hb.integrable_of_hasCompactSupport hbs) ?_ ?_
  · have hc : Continuous fun q : ((Fin k → Phase1) →L[ℝ] ℝ) × (Fin k → Phase1) => q.1 q.2 :=
      isBoundedBilinearMap_apply.continuous
    exact (hp.measurable.mul (hc.measurable.comp (hg.measurable.prodMk hKm))).aestronglyMeasurable
  · filter_upwards [hK] with Z hZ
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |g Z (K Z)| ≤ ‖g Z‖ * ‖K Z‖ := by
      simpa [Real.norm_eq_abs] using (g Z).le_opNorm (K Z)
    calc |p Z| * |g Z (K Z)| ≤ |p Z| * (‖g Z‖ * |Mf Z|) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (hZ.trans (le_abs_self _)) (norm_nonneg _))) (abs_nonneg _)
      _ = |p Z| * ‖g Z‖ * |Mf Z| := by ring

theorem integrable_coef_mul {p : (Fin k → Phase1) → ℝ} (hp : Continuous p)
    (hps : HasCompactSupport p) {B : (Fin k → Phase1) → ℝ} (hB : Measurable B)
    {M : (Fin k → Phase1) → ℝ} (hM : Continuous M) (hbd : ∀ᵐ Z, |B Z| ≤ M Z) :
    Integrable fun Z => p Z * B Z := by
  have := isAddHaar_volume_markCarrier k
  have hb : Continuous fun Z => |p Z| * |M Z| := hp.abs.mul hM.abs
  have hbs : HasCompactSupport fun Z => |p Z| * |M Z| := hps.abs.mul_right
  refine Integrable.mono' (hb.integrable_of_hasCompactSupport hbs)
    (hp.measurable.mul hB).aestronglyMeasurable ?_
  filter_upwards [hbd] with Z hZ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hZ.trans (le_abs_self _)) (abs_nonneg _)

theorem hasCompactSupport_mul_fderiv_apply {χ : (Fin k → Phase1) → ℝ} (hχc : HasCompactSupport χ)
    (u : (Fin k → Phase1) → ℝ) (w : (Fin k → Phase1) → Fin k → Phase1) :
    HasCompactSupport fun Z => u Z * fderiv ℝ χ Z (w Z) := by
  refine (hχc.fderiv ℝ).mono' ?_
  intro Z hZ
  refine subset_tsupport _ ?_
  intro h
  exact hZ (by simp [h])

/-- **Integrated decomposition** (the corresponding source passage; A46): the integral of `Dψ(A) + ψB` for
`ψ = e^φ Θ'(e^φ H) χ` and `A = fluxA ν H rf · J C` equals the integral of `χ ·` the dissipation,
transport and flux/source bracket, plus the integrated-by-parts diffusion term, minus
`∫ G(F) Dχ(rf)` (the exact transport term `∫ D(χ G(F))(rf) = 0` having been removed), plus the
cut-off term `∫ e^φ Θ'(F) Dχ(A)`. -/
theorem integral_decomp {ψ' : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space} {s : ℝ}
    {φ H χ : (Fin k → Phase1) → ℝ} {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ 2 Θ) (hφ : ContDiff ℝ 2 φ) (hH : ContDiff ℝ 1 H) (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (ν : ℝ)
    (hrf : Continuous (retField ψ' ζ a N E s : (Fin k → Phase1) → Fin k → Phase1))
    {J C : (Fin k → Phase1) → Fin k → Space} {B : (Fin k → Phase1) → ℝ}
    (hJ : ∀ i, Measurable fun Z => J Z i) (hC : ∀ i, Measurable fun Z => C Z i)
    (hB : Measurable B) {M : (Fin k → Phase1) → ℝ} (hM : Continuous M)
    (hbd : ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖J Z i‖ ≤ M Z ∧ ‖C Z i‖ ≤ M Z) ∧ |B Z| ≤ M Z) :
    ∫ Z, (fderiv ℝ (psiTest φ H χ Θ) Z
        (fluxA ν H (retField ψ' ζ a N E s Z) Z (J Z) (C Z)) + psiTest φ H χ Θ Z * B Z) =
      (∫ Z, χ Z * (-ν * deriv (deriv Θ) (expWt φ H Z) *
          ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
        ν * expWt φ H Z * deriv Θ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
        deriv Θ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z (retField ψ' ζ a N E s Z) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z) *
          fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * B Z)) +
      (-ν * ∑ i, ∑ c, ∫ Z, (fderiv ℝ χ Z (velBasis i c) * fderiv ℝ φ Z (velBasis i c) +
          χ Z * fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)) *
          thPhi Θ (expWt φ H Z)) -
      (∫ Z, thG Θ (expWt φ H Z) * fderiv ℝ χ Z (retField ψ' ζ a N E s Z)) +
      ∫ Z, Real.exp (φ Z) * deriv Θ (expWt φ H Z) *
        fderiv ℝ χ Z (fluxA ν H (retField ψ' ζ a N E s Z) Z (J Z) (C Z)) := by
  have := isAddHaar_volume_markCarrier k
  set rf := (retField ψ' ζ a N E s : (Fin k → Phase1) → Fin k → Phase1) with hrfdef
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hFc : ContDiff ℝ 1 (expWt φ H) := contDiff_expWt hφ1 hH
  have hΘ1 : ContDiff ℝ 1 (deriv Θ) := by
    have h : ContDiff ℝ (1 + 1) Θ := by norm_num; exact hΘ
    exact (contDiff_succ_iff_deriv.1 h).2.2
  have hΘ'c : Continuous (deriv Θ) := hΘ1.continuous
  have hΘ''c : Continuous (deriv (deriv Θ)) := hΘ1.continuous_deriv le_rfl
  have hFcont : Continuous (expWt φ H) := hFc.continuous
  have hFd : ∀ v, Continuous fun Z => fderiv ℝ (expWt φ H) Z v := fun v =>
    (hFc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFD : Continuous (fderiv ℝ (expWt φ H)) := hFc.continuous_fderiv one_ne_zero
  have hφD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hφd : ∀ v, Continuous fun Z => fderiv ℝ φ Z v := fun v => hφD.clm_apply continuous_const
  have hHd : ∀ v, Continuous fun Z => fderiv ℝ H Z v := fun v =>
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hχD : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv one_ne_zero
  have hχd : ∀ v, Continuous fun Z => fderiv ℝ χ Z v := fun v => hχD.clm_apply continuous_const
  have hχcont : Continuous χ := hχ.continuous
  have hHcont : Continuous H := hH.continuous
  have hφcont : Continuous φ := hφ.continuous
  have hexp : Continuous fun Z => Real.exp (φ Z) := Real.continuous_exp.comp hφcont
  have hGc : Continuous fun Z => thG Θ (expWt φ H Z) :=
    (contDiff_thG hΘ).continuous.comp hFcont
  have hΦd : ∀ v, Continuous fun Z => fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z v := fun v =>
    (((contDiff_thPhi hΘ).comp hFc).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGdv : Continuous fun Z => fderiv ℝ (fun z => χ z * thG Θ (expWt φ H z)) Z (rf Z) :=
    ((hχ.mul ((contDiff_thG hΘ).comp hFc)).continuous_fderiv one_ne_zero).clm_apply hrf
  have hT0 := integral_transport_eq_zero (ψ := ψ') (ζ := ζ) (a := a) (N := N) (E := E) (s := s)
    hΘ hφ1 hH hχ hχc hrf
  -- dominated flux
  have hKm := measurable_Kflux hJ hC
  have hKb : ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      ‖∑ i, vIn i (J Z i + C Z i)‖ ≤ (∑ i : Fin k, ‖(vIn i : Space →L[ℝ] (Fin k → Phase1))‖) *
        (2 * M Z) := by
    filter_upwards [hbd] with Z hZ
    exact norm_Kflux_le (J Z) (C Z) (fun i => (hZ.1 i).1) (fun i => (hZ.1 i).2)
  set Mf : (Fin k → Phase1) → ℝ := fun Z =>
    (∑ i : Fin k, ‖(vIn i : Space →L[ℝ] (Fin k → Phase1))‖) * (2 * M Z) with hMf
  have hMfc : Continuous Mf := continuous_const.mul (continuous_const.mul hM)
  have hpt : ∀ Z, fderiv ℝ (psiTest φ H χ Θ) Z
        (fluxA ν H (rf Z) Z (J Z) (C Z)) + psiTest φ H χ Θ Z * B Z =
      (χ Z * (-ν * deriv (deriv Θ) (expWt φ H Z) *
          ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
        ν * expWt φ H Z * deriv Θ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
        deriv Θ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z (rf Z) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z) *
          fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * B Z)) +
      (ν * ∑ i, ∑ c, χ Z * fderiv ℝ φ Z (velBasis i c) *
        fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z (velBasis i c)) +
      (fderiv ℝ (fun z => χ z * thG Θ (expWt φ H z)) Z (rf Z) -
        thG Θ (expWt φ H Z) * fderiv ℝ χ Z (rf Z)) +
      Real.exp (φ Z) * deriv Θ (expWt φ H Z) * fderiv ℝ χ Z (fluxA ν H (rf Z) Z (J Z) (C Z)) := by
    intro Z
    have := pointwise_decomp (Z := Z) (φ := φ) (H := H) (χ := χ) hΘ
      ((hφ1.differentiable one_ne_zero) Z) ((hH.differentiable one_ne_zero) Z)
      ((hχ.differentiable one_ne_zero) Z) ν (rf Z) (J Z) (C Z) (B Z)
    rw [this]
    simp only [Finset.mul_sum]
    have : ∀ i c, ν * (χ Z * fderiv ℝ φ Z (velBasis i c) *
        fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z (velBasis i c)) =
        ν * χ Z * (fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z (velBasis i c) *
          fderiv ℝ φ Z (velBasis i c)) := fun i c => by ring
    simp only [this]
  have cs_chi : ∀ f : (Fin k → Phase1) → ℝ, (∀ Z, χ Z = 0 → f Z = 0) → HasCompactSupport f :=
    fun f hf => hχc.mono' fun Z hZ => subset_tsupport _ fun h => hZ (hf Z h)
  have cs_c : ∀ f : (Fin k → Phase1) → ℝ, (∀ Z, fderiv ℝ χ Z = 0 → f Z = 0) →
      HasCompactSupport f := fun f hf =>
    (hχc.fderiv ℝ).mono' fun Z hZ => subset_tsupport _ fun h => hZ (hf Z h)
  have hcrf : Continuous fun Z => fderiv ℝ χ Z (rf Z) := hχD.clm_apply hrf
  have hcvb : ∀ v, Continuous fun Z => fderiv ℝ χ Z v := hχd
  -- integrability of the five pieces
  have I3 : Integrable fun Z => fderiv ℝ (fun z => χ z * thG Θ (expWt φ H z)) Z (rf Z) := by
    refine hGdv.integrable_of_hasCompactSupport ?_
    have := hasCompactSupport_mul_fderiv_apply
      (χ := fun z => χ z * thG Θ (expWt φ H z)) hχc.mul_right (fun _ => 1) rf
    simpa only [one_mul] using this
  have I4 : Integrable fun Z => thG Θ (expWt φ H Z) * fderiv ℝ χ Z (rf Z) :=
    (hGc.mul hcrf).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_fderiv_apply hχc _ rf)
  have I2 : Integrable fun Z => ν * ∑ i, ∑ c, χ Z * fderiv ℝ φ Z (velBasis i c) *
        fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z (velBasis i c) := by
    refine (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun c _ => (hχcont.mul (hφd _)).mul (hΦd _))).integrable_of_hasCompactSupport
      (cs_chi _ fun Z h => by simp [h])
  have I1 : Integrable fun Z => χ Z * (-ν * deriv (deriv Θ) (expWt φ H Z) *
          ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
        ν * expWt φ H Z * deriv Θ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
        deriv Θ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z (rf Z) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z) *
          fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * B Z) := by
    have hpc : Continuous fun Z => χ Z * (Real.exp (φ Z) * deriv Θ (expWt φ H Z)) :=
      hχcont.mul (hexp.mul (hΘ'c.comp hFcont))
    have hpc2 : Continuous fun Z => χ Z * (Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z)) :=
      hχcont.mul (hexp.mul (hΘ''c.comp hFcont))
    have hcs1 : HasCompactSupport fun Z => |χ Z * (Real.exp (φ Z) * deriv Θ (expWt φ H Z))| *
        ‖fderiv ℝ φ Z‖ := cs_chi _ fun Z h => by simp [h]
    have hcs2 : HasCompactSupport fun Z => |χ Z * (Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z))| *
        ‖fderiv ℝ (expWt φ H) Z‖ := cs_chi _ fun Z h => by simp [h]
    have k1 := integrable_coef_clm_apply hpc hφD hKm hMfc hKb hcs1
    have k2 := integrable_coef_clm_apply hpc2 hFD hKm hMfc hKb hcs2
    have k3 := integrable_coef_mul hpc (cs_chi _ fun Z h => by simp [h]) hB hM
      (hbd.mono fun Z hZ => hZ.2)
    have k0 : Integrable fun Z => χ Z * (-ν * deriv (deriv Θ) (expWt φ H Z) *
          ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
        ν * expWt φ H Z * deriv Θ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
        deriv Θ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z (rf Z)) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (cs_chi _ fun Z h => by simp [h])
      refine hχcont.mul (((((continuous_const.mul (hΘ''c.comp hFcont)).mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => (hFd _).pow 2))).add
        (((continuous_const.mul hFcont).mul (hΘ'c.comp hFcont)).mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => (hφd _).pow 2))).add
        (((hΘ'c.comp hFcont).mul hFcont).mul (hφD.clm_apply hrf)))
    have e : (fun Z => χ Z * (-ν * deriv (deriv Θ) (expWt φ H Z) *
          ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
        ν * expWt φ H Z * deriv Θ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
        deriv Θ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z (rf Z) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z) *
          fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * B Z)) = fun Z =>
        (χ Z * (-ν * deriv (deriv Θ) (expWt φ H Z) *
          ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
        ν * expWt φ H Z * deriv Θ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
        deriv Θ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z (rf Z))) +
        (χ Z * (Real.exp (φ Z) * deriv Θ (expWt φ H Z))) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i)) +
        (χ Z * (Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z))) *
          fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i)) +
        (χ Z * (Real.exp (φ Z) * deriv Θ (expWt φ H Z))) * B Z := by funext Z; ring
    rw [e]
    exact ((k0.add k1).add k2).add k3
  have I5 : Integrable fun Z => Real.exp (φ Z) * deriv Θ (expWt φ H Z) *
        fderiv ℝ χ Z (fluxA ν H (rf Z) Z (J Z) (C Z)) := by
    have hpe : Continuous fun Z => Real.exp (φ Z) * deriv Θ (expWt φ H Z) :=
      hexp.mul (hΘ'c.comp hFcont)
    have e : (fun Z => Real.exp (φ Z) * deriv Θ (expWt φ H Z) *
        fderiv ℝ χ Z (fluxA ν H (rf Z) Z (J Z) (C Z))) = fun Z =>
        (Real.exp (φ Z) * deriv Θ (expWt φ H Z) * (H Z * fderiv ℝ χ Z (rf Z) -
          ν * ∑ i, ∑ c, fderiv ℝ H Z (velBasis i c) * fderiv ℝ χ Z (velBasis i c))) +
        (Real.exp (φ Z) * deriv Θ (expWt φ H Z)) * fderiv ℝ χ Z (∑ i, vIn i (J Z i + C Z i)) := by
      funext Z
      rw [apply_fluxA ν H (rf Z) Z (J Z) (C Z) (fderiv ℝ χ Z)]
      ring
    rw [e]
    refine Integrable.add ?_ ?_
    · refine Continuous.integrable_of_hasCompactSupport ?_ (cs_c _ fun Z h => by simp [h])
      exact hpe.mul ((hHcont.mul hcrf).sub (continuous_const.mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
          (hHd _).mul (hχd _))))
    · exact integrable_coef_clm_apply hpe hχD hKm hMfc hKb (cs_c _ fun Z h => by simp [h])
  have Ic : ∀ (i : Fin k) (c : Fin 3), Integrable fun Z => χ Z * fderiv ℝ φ Z (velBasis i c) *
        fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z (velBasis i c) := fun i c =>
    ((hχcont.mul (hφd _)).mul (hΦd _)).integrable_of_hasCompactSupport
      (cs_chi _ fun Z h => by simp [h])
  have hP2 : ∫ Z, ν * ∑ i, ∑ c, χ Z * fderiv ℝ φ Z (velBasis i c) *
        fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z (velBasis i c) =
      -ν * ∑ i, ∑ c, ∫ Z, (fderiv ℝ χ Z (velBasis i c) * fderiv ℝ φ Z (velBasis i c) +
          χ Z * fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)) *
          thPhi Θ (expWt φ H Z) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => Ic i c]
    simp only [integral_finsetSum _ fun c _ => Ic _ c]
    simp only [integral_diffusion_term hΘ hφ hH hχ hχc, Finset.sum_neg_distrib]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  have e1 := integral_add (((I1.add I2).add (I3.sub I4))) I5
  have e2 := integral_add (I1.add I2) (I3.sub I4)
  have e3 := integral_add I1 I2
  have e4 := integral_sub I3 I4
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4
  rw [e1, e2, e3, e4, hT0, hP2]
  ring

end Integrated
end TerminalFieldCoulomb.Hierarchy
