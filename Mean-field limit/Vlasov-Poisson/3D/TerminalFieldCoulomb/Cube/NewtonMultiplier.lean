import Mathlib
import TerminalFieldCoulomb.Glassey.Analytic.NewtonPairing
import TerminalFieldCoulomb.Potential.KernelSplit
import TerminalFieldCoulomb.Potential.KernelBounds
import TerminalFieldCoulomb.Potential.Gradient
import TerminalFieldCoulomb.Potential.NewtonFormula

/-!
# Newton fundamental solution: the weak identity behind the Coulomb multiplier
(supporting estimate `newton_fundamental_solution`, remaining clause (a); source the corresponding source passage, the corresponding source passage)

Everything here is for a radial mollifier `φ` (`IsRadialMollifier`) and `η > 0`, with `K_η = K * φ_η`
(`kernelSmooth`) and `G = g * φ_η` (`potentialSmooth`, `∇G = -K_η`).

* `pairing_of_integrable` / `pairing_complex`: `div K_η = 4π φ_η` weakly, tested against `C¹` functions
  with integrable value and gradient (cutoff extension of `Glassey.Analytic.weak_div`);
* `Kw`, `kvw`: `K_w = ⟨w, K_η⟩` and `k_{v,w} = ∂_v K_w`, the kernel `(∂_v K^w) * φ_η`
  (decay bounds `abs_kvw_le`);
* `scalar_pairing`: `∫ G Δs = -4π ∫ φ_η s` for Schwartz `s`;
* `kernel_identity`: `∫ k_{v,w} Δs = 4π ∫ φ_η ∂_w ∂_v s` for Schwartz `s`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap LineDeriv Laplacian
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Glassey.Analytic

section Pairing

variable {φ : Space → ℝ}

theorem norm_kernelSmooth_le (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖kernelSmooth φ η x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound_iteratedFDeriv_kernelSmooth 0
  refine ⟨C * ((η ^ 2)⁻¹), by positivity, fun x => ?_⟩
  have h := hC η hη x
  rw [norm_iteratedFDeriv_zero] at h
  refine h.trans ?_
  have h2 : η ^ 2 ≤ max ‖x‖ η ^ (2 + 0) := pow_le_pow_left₀ hη.le (le_max_right _ _) 2
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) hC0

/-- A cutoff: `χ_R x = b (R⁻¹ • x)`, `0 ≤ χ_R ≤ 1`, `= 1` on `‖x‖ ≤ R`, with `‖Dχ_R‖ ≤ B / R`. -/
theorem exists_cutoff :
    ∃ χ : ℝ → Space → ℝ, ∃ B : ℝ, 0 ≤ B ∧ (∀ R, 0 < R → ContDiff ℝ ∞ (χ R)) ∧
      (∀ R x, 0 ≤ χ R x ∧ χ R x ≤ 1) ∧ (∀ R, 0 < R → ∀ x, ‖x‖ ≤ R → χ R x = 1) ∧
      (∀ R, 0 < R → HasCompactSupport (χ R)) ∧
      (∀ R, 0 < R → ∀ x, ‖fderiv ℝ (χ R) x‖ ≤ B / R) := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbc : Continuous (fun x => ‖fderiv ℝ b x‖) :=
    (b.contDiff (n := 1)).continuous_fderiv one_ne_zero |>.norm
  have hbs : HasCompactSupport (fun x => ‖fderiv ℝ b x‖) := b.hasCompactSupport.fderiv (𝕜 := ℝ) |>.norm
  obtain ⟨B, hB⟩ := hbc.bounded_above_of_compact_support hbs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨fun R x => b (R⁻¹ • x), B, hB0, fun R hR => ?_, fun R x => ⟨b.nonneg, b.le_one⟩,
    fun R hR x hx => ?_, fun R hR => ?_, fun R hR x => ?_⟩
  · exact b.contDiff.comp (contDiff_const_smul _)
  · apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    rw [inv_mul_le_iff₀ hR]; simpa [show b.rIn = 1 from rfl] using hx
  · have : (fun x => b (R⁻¹ • x)) = b ∘ (fun x : Space => R⁻¹ • x) := rfl
    show HasCompactSupport (b ∘ _)
    refine b.hasCompactSupport.comp_isClosedEmbedding ?_
    exact (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')).isClosedEmbedding
  · have hd : HasFDerivAt (fun x : Space => R⁻¹ • x) (R⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    have h2 := ((b.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt.comp x hd
    show ‖fderiv ℝ (b ∘ (fun x : Space => R⁻¹ • x)) x‖ ≤ B / R
    rw [h2.fderiv]
    calc ‖(fderiv ℝ b (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Space)‖
        ≤ ‖fderiv ℝ b (R⁻¹ • x)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ Space‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * R⁻¹ := by
          gcongr
          · simpa using hB (R⁻¹ • x)
          · calc ‖R⁻¹ • ContinuousLinearMap.id ℝ Space‖ ≤ ‖R⁻¹‖ * ‖ContinuousLinearMap.id ℝ Space‖ :=
                  (norm_smul _ _).le
              _ ≤ R⁻¹ := by
                  rw [norm_inv, Real.norm_of_nonneg hR.le]
                  calc R⁻¹ * ‖ContinuousLinearMap.id ℝ Space‖ ≤ R⁻¹ * 1 := by
                        gcongr; exact ContinuousLinearMap.norm_id_le
                    _ = R⁻¹ := mul_one _
      _ = B / R := by rw [div_eq_mul_inv]

/-- **Weak divergence of the mollified Coulomb field against decaying test functions**:
`div (K * φ_η) = 4π φ_η`, i.e. `∫ Dv(K_η) = -4π ∫ φ_η v` for `v ∈ C¹` with `v` and `Dv` integrable. -/
theorem pairing_of_integrable (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) {v : Space → ℝ}
    (hv : ContDiff ℝ 1 v) (hv1 : Integrable v) (hdv : Integrable (fun x => fderiv ℝ v x)) :
    ∫ x, fderiv ℝ v x (kernelSmooth φ η x) = -(4 * Real.pi) * ∫ y, mollScale φ η y * v y := by
  obtain ⟨C, hC0, hC⟩ := norm_kernelSmooth_le hφ hη
  obtain ⟨χ, B, hB0, hχd, hχ01, hχ1, hχc, hχB⟩ := exists_cutoff
  have hρc := hφ.continuous_mollScale η
  have hρs := hφ.hasCompactSupport_mollScale hη
  obtain ⟨R0, hR0⟩ := hρs.isBounded.subset_closedBall (0 : Space)
  have hKc : Continuous (kernelSmooth φ η) :=
    (hφ.contDiff_kernelSmooth hη).continuous
  have hpos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hcv : ∀ n : ℕ, ContDiff ℝ 1 (fun x => χ (n + 1) x * v x) := fun n =>
    ((hχd _ (hpos n)).of_le (by exact_mod_cast le_top)).mul hv
  have hcs : ∀ n : ℕ, HasCompactSupport (fun x => χ (n + 1) x * v x) := fun n =>
    (hχc _ (hpos n)).mul_right
  have key : ∀ n : ℕ, ∫ x, fderiv ℝ (fun x => χ (n + 1) x * v x) x (kernelSmooth φ η x) =
      -(4 * Real.pi) * ∫ y, mollScale φ η y * (χ (n + 1) y * v y) :=
    fun n => weak_div hρc hρs (hcv n) (hcs n)
  have hexp : ∀ n : ℕ, ∀ x, fderiv ℝ (fun x => χ (n + 1) x * v x) x (kernelSmooth φ η x) =
      χ (n + 1) x * fderiv ℝ v x (kernelSmooth φ η x) +
        v x * fderiv ℝ (χ (n + 1)) x (kernelSmooth φ η x) := by
    intro n x
    have h1 : DifferentiableAt ℝ (χ (n + 1)) x :=
      ((hχd _ (hpos n)).differentiable (by simp)) x
    have h2 : DifferentiableAt ℝ v x := (hv.differentiable one_ne_zero) x
    rw [show (fun x => χ (n + 1) x * v x) = χ (n + 1) * v from rfl,
      (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv]
    simp [mul_comm]
  have hlim : Tendsto (fun n : ℕ => ∫ x, fderiv ℝ (fun x => χ (n + 1) x * v x) x
      (kernelSmooth φ η x)) atTop (𝓝 (∫ x, fderiv ℝ v x (kernelSmooth φ η x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => C * ‖fderiv ℝ v x‖ + B * C * |v x|) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (((hcv n).continuous_fderiv one_ne_zero).clm_apply hKc).aestronglyMeasurable
    · exact (hdv.norm.const_mul C).add (hv1.norm.const_mul (B * C))
    · refine Eventually.of_forall fun x => ?_
      rw [hexp]
      have h1 : ‖χ (n + 1) x * fderiv ℝ v x (kernelSmooth φ η x)‖ ≤ C * ‖fderiv ℝ v x‖ := by
        rw [norm_mul, Real.norm_of_nonneg (hχ01 _ x).1]
        calc χ (n + 1) x * ‖fderiv ℝ v x (kernelSmooth φ η x)‖
            ≤ 1 * ‖fderiv ℝ v x (kernelSmooth φ η x)‖ := by
              gcongr; exact (hχ01 _ x).2
          _ ≤ ‖fderiv ℝ v x‖ * ‖kernelSmooth φ η x‖ := by
              rw [one_mul]; exact (fderiv ℝ v x).le_opNorm _
          _ ≤ ‖fderiv ℝ v x‖ * C := by gcongr; exact hC x
          _ = C * ‖fderiv ℝ v x‖ := mul_comm _ _
      have h2 : ‖v x * fderiv ℝ (χ (n + 1)) x (kernelSmooth φ η x)‖ ≤ B * C * |v x| := by
        rw [norm_mul, Real.norm_eq_abs]
        have h3 : ‖fderiv ℝ (χ (n + 1)) x (kernelSmooth φ η x)‖ ≤ B * C := by
          calc _ ≤ ‖fderiv ℝ (χ (n + 1)) x‖ * ‖kernelSmooth φ η x‖ :=
                (fderiv ℝ (χ (n + 1)) x).le_opNorm _
            _ ≤ B / (n + 1) * C := by
                gcongr
                · exact hχB _ (hpos n) x
                · exact hC x
            _ ≤ B * C := by
                gcongr
                rw [div_le_iff₀ (hpos n)]
                have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                nlinarith
        calc |v x| * ‖fderiv ℝ (χ (n + 1)) x (kernelSmooth φ η x)‖ ≤ |v x| * (B * C) := by gcongr
          _ = B * C * |v x| := mul_comm _ _
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · refine Eventually.of_forall fun x => ?_
      have hz : Tendsto (fun n : ℕ => χ (n + 1) x * fderiv ℝ v x (kernelSmooth φ η x) +
          v x * fderiv ℝ (χ (n + 1)) x (kernelSmooth φ η x)) atTop
          (𝓝 (1 * fderiv ℝ v x (kernelSmooth φ η x) + v x * 0)) := by
        refine Tendsto.add ?_ ?_
        · refine Tendsto.mul_const _ (tendsto_const_nhds.congr' ?_)
          filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
          exact (hχ1 _ (hpos n) x ((Nat.le_ceil _).trans (by
            have : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
            linarith))).symm
        · refine Tendsto.const_mul _ ?_
          have h0 : Tendsto (fun n : ℕ => B * C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            have := (tendsto_const_div_atTop_nhds_zero_nat (B * C)).comp (tendsto_add_atTop_nat 1)
            refine this.congr (fun n => ?_)
            simp [Function.comp_def]
          refine squeeze_zero_norm (fun n => ?_) h0
          calc ‖fderiv ℝ (χ (n + 1)) x (kernelSmooth φ η x)‖
              ≤ ‖fderiv ℝ (χ (n + 1)) x‖ * ‖kernelSmooth φ η x‖ := (fderiv ℝ _ x).le_opNorm _
            _ ≤ B / (n + 1) * C := by gcongr; exact hχB _ (hpos n) x; exact hC x
            _ = B * C / ((n : ℝ) + 1) := by ring
      simp only [mul_zero, add_zero, one_mul] at hz
      exact hz.congr (fun n => (hexp n x).symm)
  have hrhs : ∀ᶠ n : ℕ in atTop, ∫ y, mollScale φ η y * (χ (n + 1) y * v y) =
      ∫ y, mollScale φ η y * v y := by
    filter_upwards [eventually_ge_atTop ⌈R0⌉₊] with n hn
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : mollScale φ η y = 0
    · simp [hy]
    · have hyS : y ∈ tsupport (mollScale φ η) := subset_tsupport _ hy
      have : ‖y‖ ≤ R0 := by simpa using hR0 hyS
      have h1 : χ (n + 1) y = 1 := hχ1 _ (hpos n) y (this.trans ((Nat.le_ceil _).trans (by
        have : (⌈R0⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
        linarith)))
      simp [h1]
  have hlim' : Tendsto (fun n : ℕ => ∫ x, fderiv ℝ (fun x => χ (n + 1) x * v x) x
      (kernelSmooth φ η x)) atTop (𝓝 (-(4 * Real.pi) * ∫ y, mollScale φ η y * v y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrhs] with n hn
    rw [key n, hn]
  exact tendsto_nhds_unique hlim hlim'

end Pairing


/-! ### Complex-valued test functions -/

section Complexpart

variable {φ : Space → ℝ}

/-- `pairing_of_integrable` for complex-valued `v`. -/
theorem pairing_complex (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) {v : Space → ℂ}
    (hv : ContDiff ℝ 1 v) (hv1 : Integrable v) (hdv : Integrable (fun x => fderiv ℝ v x)) :
    ∫ x, fderiv ℝ v x (kernelSmooth φ η x) =
      -(4 * Real.pi : ℂ) * ∫ y, (mollScale φ η y : ℂ) * v y := by
  obtain ⟨C, hC0, hC⟩ := norm_kernelSmooth_le hφ hη
  have hKc : Continuous (kernelSmooth φ η) := (hφ.contDiff_kernelSmooth hη).continuous
  have hint : Integrable (fun x => fderiv ℝ v x (kernelSmooth φ η x)) := by
    refine (hdv.norm.mul_const C).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((hv.continuous_fderiv one_ne_zero).clm_apply hKc).aestronglyMeasurable
    · calc ‖fderiv ℝ v x (kernelSmooth φ η x)‖ ≤ ‖fderiv ℝ v x‖ * ‖kernelSmooth φ η x‖ :=
            (fderiv ℝ v x).le_opNorm _
        _ ≤ ‖fderiv ℝ v x‖ * C := by gcongr; exact hC x
  have hρi : Integrable (mollScale φ η) := hφ.integrable_mollScale hη
  have hρc := hφ.continuous_mollScale η
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale hη
  have hint2 : Integrable (fun y => (mollScale φ η y : ℂ) * v y) := by
    refine (hv1.norm.const_mul M).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (Complex.continuous_ofReal.comp hρc).aestronglyMeasurable.mul hv1.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (by simpa using hM y) (norm_nonneg _)
  -- real and imaginary parts
  have hnorm : ∀ (L : Space →L[ℝ] ℂ) (P : ℂ →L[ℝ] ℝ), (∀ z, ‖P z‖ ≤ ‖z‖) → ‖P.comp L‖ ≤ ‖L‖ :=
    fun L P hP => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => by
      calc ‖P (L w)‖ ≤ ‖L w‖ := hP _
        _ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
  have hdiff : ∀ x, DifferentiableAt ℝ v x := fun x => (hv.differentiable one_ne_zero) x
  have part : ∀ P : ℂ →L[ℝ] ℝ, (∀ z, ‖P z‖ ≤ ‖z‖) →
      ∫ x, P (fderiv ℝ v x (kernelSmooth φ η x)) = -(4 * Real.pi) * ∫ y, mollScale φ η y * P (v y) := by
    intro P hP
    have hd : ∀ x, HasFDerivAt (fun x => P (v x)) (P.comp (fderiv ℝ v x)) x := fun x =>
      P.hasFDerivAt.comp x (hdiff x).hasFDerivAt
    have hf : fderiv ℝ (fun x => P (v x)) = fun x => P.comp (fderiv ℝ v x) :=
      funext fun x => (hd x).fderiv
    have hPc : Continuous (fun x => P.comp (fderiv ℝ v x)) :=
      continuous_const.clm_comp (hv.continuous_fderiv one_ne_zero)
    have h1 := pairing_of_integrable hφ hη (v := fun x => P (v x)) (P.contDiff.comp hv)
      (by refine (hv1.norm).mono' (P.continuous.comp hv.continuous).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          simpa using hP (v x))
      (by rw [hf]; refine hdv.norm.mono' hPc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
          simpa using hnorm _ P hP)
    rw [hf] at h1
    simpa using h1
  have hre := part Complex.reCLM (fun z => by simpa using Complex.abs_re_le_norm z)
  have him := part Complex.imCLM (fun z => by simpa using Complex.abs_im_le_norm z)
  have e1 : (∫ x, fderiv ℝ v x (kernelSmooth φ η x)).re = ∫ x, (fderiv ℝ v x (kernelSmooth φ η x)).re := by
    have := Complex.reCLM.integral_comp_comm hint
    simpa using this.symm
  have e2 : (∫ x, fderiv ℝ v x (kernelSmooth φ η x)).im = ∫ x, (fderiv ℝ v x (kernelSmooth φ η x)).im := by
    have := Complex.imCLM.integral_comp_comm hint
    simpa using this.symm
  have e3 : (∫ y, (mollScale φ η y : ℂ) * v y).re = ∫ y, mollScale φ η y * (v y).re := by
    have := Complex.reCLM.integral_comp_comm hint2
    simpa using this.symm
  have e4 : (∫ y, (mollScale φ η y : ℂ) * v y).im = ∫ y, mollScale φ η y * (v y).im := by
    have := Complex.imCLM.integral_comp_comm hint2
    simpa using this.symm
  apply Complex.ext
  · rw [e1]; simp only [Complex.re_mul_ofReal, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simpa [e3] using hre
  · rw [e2]; simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simpa [e4] using him

/-! ### The kernels `K_w` and `k_{v,w} = ∂_v K_w` (`= (∂_v K^w) * φ_η`) -/

/-- `K_w = ⟨w, K * φ_η⟩`, the `w`-component of the mollified Coulomb force. -/
noncomputable def Kw (φ : Space → ℝ) (η : ℝ) (w : Space) (x : Space) : ℝ :=
  innerSL ℝ w (kernelSmooth φ η x)

/-- `k_{v,w} = ∂_v K_w`: the kernel `(∂_v K^w) * φ_η` (distributional derivative of the force
convolved with the mollifier; `K^w * φ_η` is smooth). -/
noncomputable def kvw (φ : Space → ℝ) (η : ℝ) (v w : Space) (x : Space) : ℝ :=
  fderiv ℝ (Kw φ η w) x v

theorem Kw_hasFDerivAt (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (w x : Space) :
    HasFDerivAt (Kw φ η w) ((innerSL ℝ w).comp (fderiv ℝ (kernelSmooth φ η) x)) x :=
  (innerSL ℝ w).hasFDerivAt.comp x
    (((hφ.contDiff_kernelSmooth hη).differentiable (by simp)) x).hasFDerivAt

theorem kvw_eq (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (v w x : Space) :
    kvw φ η v w x = innerSL ℝ w (fderiv ℝ (kernelSmooth φ η) x v) := by
  unfold kvw; rw [(Kw_hasFDerivAt hφ hη w x).fderiv]; rfl

theorem contDiff_Kw (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (w : Space) :
    ContDiff ℝ ∞ (Kw φ η w) :=
  (innerSL ℝ w).contDiff.comp (hφ.contDiff_kernelSmooth hη)

theorem continuous_kvw (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (v w : Space) :
    Continuous (kvw φ η v w) := by
  have hK := hφ.contDiff_kernelSmooth hη
  have h1 : Continuous (fun x => fderiv ℝ (kernelSmooth φ η) x) :=
    hK.continuous_fderiv (by simp)
  have : kvw φ η v w = fun x => innerSL ℝ w (fderiv ℝ (kernelSmooth φ η) x v) :=
    funext fun x => kvw_eq hφ hη v w x
  rw [this]
  exact (innerSL ℝ w).continuous.comp (h1.clm_apply continuous_const)

theorem abs_Kw_le (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (w : Space) :
    ∃ C : ℝ, ∀ x, |Kw φ η w x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := norm_kernelSmooth_le hφ hη
  refine ⟨‖w‖ * C, fun x => ?_⟩
  unfold Kw
  rw [← Real.norm_eq_abs]
  calc ‖innerSL ℝ w (kernelSmooth φ η x)‖ ≤ ‖innerSL ℝ w‖ * ‖kernelSmooth φ η x‖ :=
        (innerSL ℝ w).le_opNorm _
    _ ≤ ‖w‖ * C := by
        gcongr
        · exact (innerSL_apply_norm ℝ w).le
        · exact hC x

/-- Decay of `k_{v,w}`: `|k_{v,w}(x)| ≤ C ‖v‖ ‖w‖ (‖x‖ ∨ η)^{-3}`. -/
theorem abs_kvw_le (hφ : IsRadialMollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ v w x : Space,
      |kvw φ η v w x| ≤ C * ‖v‖ * ‖w‖ * ((max ‖x‖ η) ^ 3)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound_iteratedFDeriv_kernelSmooth 1
  refine ⟨C, hC0, fun η hη v w x => ?_⟩
  have h := hC η hη x
  rw [norm_iteratedFDeriv_one] at h
  rw [kvw_eq hφ hη, ← Real.norm_eq_abs]
  calc ‖innerSL ℝ w (fderiv ℝ (kernelSmooth φ η) x v)‖
      ≤ ‖innerSL ℝ w‖ * ‖fderiv ℝ (kernelSmooth φ η) x v‖ := (innerSL ℝ w).le_opNorm _
    _ ≤ ‖w‖ * (‖fderiv ℝ (kernelSmooth φ η) x‖ * ‖v‖) := by
        gcongr
        · exact (innerSL_apply_norm ℝ w).le
        · exact (fderiv ℝ (kernelSmooth φ η) x).le_opNorm v
    _ ≤ ‖w‖ * ((C * ((max ‖x‖ η) ^ (2 + 1))⁻¹) * ‖v‖) := by gcongr
    _ = C * ‖v‖ * ‖w‖ * ((max ‖x‖ η) ^ 3)⁻¹ := by ring

/-! ### The potential `G = g * φ_η` -/

theorem hasLineDerivAt_potentialSmooth (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η)
    (w x : Space) :
    HasLineDerivAt ℝ (potentialSmooth φ η) (-(Kw φ η w x)) x w := by
  have h := (hφ.hasFDerivAt_potentialSmooth hη x).hasLineDerivAt w
  convert h using 1
  simp [Kw, real_inner_comm]

theorem continuous_potentialSmooth (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) :
    Continuous (potentialSmooth φ η) :=
  continuous_iff_continuousAt.2 fun x => (hφ.hasFDerivAt_potentialSmooth hη x).continuousAt

theorem abs_potentialSmooth_le (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ x, |potentialSmooth φ η x| ≤ C := by
  have hc := continuous_potentialSmooth hφ hη
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have := hC x (by simpa using hx)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · push_neg at hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
    have h1 := hφ.potentialSmooth_le hη hx0
    have h2 : 0 ≤ potentialSmooth φ η x :=
      integral_nonneg fun y => mul_nonneg (hφ.mollScale_nonneg hη y) (by positivity)
    rw [abs_of_nonneg h2]
    refine h1.trans ((inv_le_one_of_one_le₀ hx.le).trans (le_max_right _ _))

/-! ### Integration by parts: real function against complex function -/

theorem ibp_rc {f f' : Space → ℝ} {s s' : Space → ℂ} {v : Space}
    (hf : ∀ x, HasLineDerivAt ℝ f (f' x) x v) (hs : ∀ x, HasLineDerivAt ℝ s (s' x) x v)
    (h1 : Integrable (fun x => f' x • s x)) (h2 : Integrable (fun x => f x • s' x))
    (h3 : Integrable (fun x => f x • s x)) :
    ∫ x, f x • s' x = -∫ x, f' x • s x := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Space)) (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ))
    (f := f) (f' := f') (g := s) (g' := s') (v := v) h1 h2 h3 (fun x _ => hf x) (fun x _ => hs x)
  simpa using this

theorem integrable_smul_bdd {f : Space → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (s : 𝓢(Space, ℂ)) : Integrable (fun x => f x • s x) := by
  refine (s.integrable.norm.const_mul C).mono' (hf.aestronglyMeasurable.smul s.integrable.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem hasLineDerivAt_schwartz (s : 𝓢(Space, ℂ)) (v x : Space) :
    HasLineDerivAt ℝ s ((∂_{v} s) x) x v :=
  s.differentiableAt.hasFDerivAt.hasLineDerivAt v

/-! ### Commutation of derivatives on Schwartz space -/

theorem lineDerivOp_comm' (m n : Space) (s : 𝓢(Space, ℂ)) :
    ∂_{m} (∂_{n} s) = ∂_{n} (∂_{m} s) := by
  ext x
  have h : ∀ a b : Space, (∂_{a} (∂_{b} s)) x = fderiv ℝ (fderiv ℝ s) x a b := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ s y b) x a = _
    rw [fderiv_clm_apply ((((s.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x) (differentiableAt_const b)]
    simp
  rw [h, h]
  have hs : IsSymmSndFDerivAt ℝ s x :=
    (s.smooth ⊤).contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs.eq m n

theorem lineDerivOp_laplacian_comm (m : Space) (t : 𝓢(Space, ℂ)) :
    ∂_{m} (Δ t) = Δ (∂_{m} t) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h1 := SchwartzMap.laplacian_eq_sum b t
  have h2 := SchwartzMap.laplacian_eq_sum b (∂_{m} t)
  rw [h1, h2]
  have := map_sum (LineDeriv.lineDerivOpCLM ℝ 𝓢(Space, ℂ) m) (fun i => ∂_{b i} (∂_{b i} t))
    Finset.univ
  simp only [LineDeriv.lineDerivOpCLM_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineDerivOp_comm' m (b i), lineDerivOp_comm' m (b i)]

/-- `∫ G ∂_w t = ∫ K_w t` for Schwartz `t` (integration by parts, `∂_w G = -K_w`). -/
theorem ibp_G (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (w : Space) (t : 𝓢(Space, ℂ)) :
    ∫ x, potentialSmooth φ η x • (∂_{w} t) x = ∫ x, Kw φ η w x • t x := by
  obtain ⟨CG, hCG⟩ := abs_potentialSmooth_le hφ hη
  obtain ⟨CK, hCK⟩ := abs_Kw_le hφ hη w
  have hGc := continuous_potentialSmooth hφ hη
  have hKc : Continuous (Kw φ η w) := (contDiff_Kw hφ hη w).continuous
  have hKn : Continuous (fun x => -(Kw φ η w x)) := hKc.neg
  have hKnb : ∀ x, |-(Kw φ η w x)| ≤ CK := fun x => by simpa using hCK x
  have := ibp_rc (f := potentialSmooth φ η) (f' := fun x => -(Kw φ η w x))
    (s := fun x => t x) (s' := fun x => (∂_{w} t) x) (v := w)
    (hasLineDerivAt_potentialSmooth hφ hη w) (hasLineDerivAt_schwartz t w)
    (integrable_smul_bdd hKn hKnb t) (integrable_smul_bdd hGc hCG (∂_{w} t))
    (integrable_smul_bdd hGc hCG t)
  simpa only [neg_smul, integral_neg, neg_neg] using this

/-- `∫ K_w ∂_v t = -∫ k_{v,w} t` for Schwartz `t`. -/
theorem ibp_K (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (v w : Space) (t : 𝓢(Space, ℂ)) :
    ∫ x, Kw φ η w x • (∂_{v} t) x = -∫ x, kvw φ η v w x • t x := by
  obtain ⟨CK, hCK⟩ := abs_Kw_le hφ hη w
  obtain ⟨Ck, hCk0, hCk⟩ := abs_kvw_le hφ
  have hKc : Continuous (Kw φ η w) := (contDiff_Kw hφ hη w).continuous
  have hkc := continuous_kvw hφ hη v w
  have hkb : ∀ x, |kvw φ η v w x| ≤ Ck * ‖v‖ * ‖w‖ * (η ^ 3)⁻¹ := by
    intro x
    refine (hCk η hη v w x).trans ?_
    have : η ^ 3 ≤ (max ‖x‖ η) ^ 3 := pow_le_pow_left₀ hη.le (le_max_right _ _) 3
    gcongr
  have hlineK : ∀ x, HasLineDerivAt ℝ (Kw φ η w) (kvw φ η v w x) x v := by
    intro x
    have := (Kw_hasFDerivAt hφ hη w x).hasLineDerivAt v
    convert this using 1
    rw [kvw_eq hφ hη]; rfl
  exact ibp_rc (f := Kw φ η w) (f' := kvw φ η v w) (s := fun x => t x) (s' := fun x => (∂_{v} t) x)
    (v := v) hlineK (hasLineDerivAt_schwartz t v) (integrable_smul_bdd hkc hkb t)
    (integrable_smul_bdd hKc hCK (∂_{v} t)) (integrable_smul_bdd hKc hCK t)

/-- **Scalar Newton pairing**: `-ΔG = 4π φ_η` for `G = g * φ_η`, tested against Schwartz functions. -/
theorem scalar_pairing (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (s : 𝓢(Space, ℂ)) :
    ∫ x, potentialSmooth φ η x • (Δ s) x =
      -(4 * Real.pi : ℂ) * ∫ y, (mollScale φ η y : ℂ) * s y := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨CG, hCG⟩ := abs_potentialSmooth_le hφ hη
  have hGc := continuous_potentialSmooth hφ hη
  have hlap : ∀ x, (Δ s) x = ∑ i, (∂_{b i} (∂_{b i} s)) x := by
    intro x; rw [SchwartzMap.laplacian_eq_sum b s]; simp
  have hterm : ∀ i, ∫ x, potentialSmooth φ η x • (∂_{b i} (∂_{b i} s)) x =
      ∫ x, Kw φ η (b i) x • (∂_{b i} s) x := fun i => ibp_G hφ hη (b i) (∂_{b i} s)
  have hsum : ∫ x, potentialSmooth φ η x • (Δ s) x =
      ∫ x, fderiv ℝ s x (kernelSmooth φ η x) := by
    simp_rw [hlap, Finset.smul_sum]
    rw [integral_finset_sum _ (fun i _ => integrable_smul_bdd hGc hCG (∂_{b i} (∂_{b i} s)))]
    simp_rw [hterm]
    rw [← integral_finset_sum]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e := b.sum_repr' (kernelSmooth φ η x)
      calc ∑ i, Kw φ η (b i) x • (∂_{b i} s) x
          = ∑ i, inner ℝ (b i) (kernelSmooth φ η x) • fderiv ℝ s x (b i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Kw, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        _ = fderiv ℝ s x (∑ i, inner ℝ (b i) (kernelSmooth φ η x) • b i) := by
            simp [map_sum, map_smul]
        _ = _ := by rw [e]
    · intro i _
      obtain ⟨CK, hCK⟩ := abs_Kw_le hφ hη (b i)
      exact integrable_smul_bdd (contDiff_Kw hφ hη (b i)).continuous hCK (∂_{b i} s)
  rw [hsum]
  exact pairing_complex hφ hη (s.smooth 1) s.integrable (by
    exact (SchwartzMap.fderivCLM ℝ Space ℂ s).integrable (μ := volume))

/-- **Distributional identity for the mollified kernel**: with `k_{v,w} = (∂_v K^w) * φ_η`,
`∫ k_{v,w} Δs = 4π ∫ φ_η ∂_w ∂_v s` for every Schwartz function `s`. -/
theorem kernel_identity (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (v w : Space)
    (s : 𝓢(Space, ℂ)) :
    ∫ x, kvw φ η v w x • (Δ s) x =
      (4 * Real.pi : ℂ) * ∫ y, (mollScale φ η y : ℂ) * (∂_{w} (∂_{v} s)) y := by
  have e3 := ibp_K hφ hη v w (Δ s)
  have e4 := ibp_G hφ hη w (∂_{v} (Δ s))
  have e5 := scalar_pairing hφ hη (∂_{w} (∂_{v} s))
  have hcomm : ∂_{w} (∂_{v} (Δ s)) = Δ (∂_{w} (∂_{v} s)) := by
    rw [lineDerivOp_laplacian_comm v s, lineDerivOp_laplacian_comm w (∂_{v} s)]
  rw [hcomm] at e4
  rw [e5] at e4
  have : ∫ x, kvw φ η v w x • (Δ s) x = -∫ x, Kw φ η w x • (∂_{v} (Δ s)) x := by
    rw [e3, neg_neg]
  rw [this, ← e4]
  ring

end Complexpart

end TerminalFieldCoulomb.Cube
