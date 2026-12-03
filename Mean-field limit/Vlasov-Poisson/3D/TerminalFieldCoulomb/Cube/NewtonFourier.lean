import Mathlib
import TerminalFieldCoulomb.Cube.NewtonMultiplier

/-!
# `newton_fundamental_solution`: the Fourier multiplier of `(∂_v K^w) * φ_η` is bounded by `4π`

Stage B: from the distributional identity `kernel_identity`
(`∫ k_{v,w} Δs = 4π ∫ φ_η ∂_w ∂_v s`) to the `L²` Fourier transform of `k_{v,w} = (∂_v K^w) * φ_η`:
`k̂_{v,w}(ξ) = 4π ⟨ξ,v⟩⟨ξ,w⟩ ‖ξ‖⁻² φ̂_η(ξ)` a.e., hence `|k̂_{v,w}| ≤ 4π ‖v‖ ‖w‖`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap LineDeriv Laplacian FourierTransform
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

section L2

variable {φ : Space → ℝ}

theorem inv_max_le {η : ℝ} (hη : 0 < η) (x : Space) :
    (max ‖x‖ η)⁻¹ ≤ ((1 + η) / η) * (1 + ‖x‖)⁻¹ := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hm : 0 < max ‖x‖ η := lt_max_of_lt_right hη
  have h : (1 + ‖x‖) * η ≤ (1 + η) * max ‖x‖ η := by
    rcases le_total ‖x‖ η with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have e : ((1 + η) / η) * (1 + ‖x‖)⁻¹ = (1 + η) / (η * (1 + ‖x‖)) := by field_simp
  rw [e, inv_eq_one_div, div_le_div_iff₀ hm (by positivity)]
  nlinarith

/-- `k_{v,w} ∈ L²(ℝ³)` (complex-valued version). -/
theorem memLp_kvw (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (v w : Space) :
    MemLp (fun x => ((kvw φ η v w x : ℝ) : ℂ)) 2 volume := by
  obtain ⟨C, hC0, hC⟩ := abs_kvw_le hφ
  have hcont : Continuous (fun x => ((kvw φ η v w x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_kvw hφ hη v w)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  set A : ℝ := C * ‖v‖ * ‖w‖ * ((1 + η) / η) ^ 3 with hA
  have hint : Integrable (fun x : Space => A ^ 2 * (1 + ‖x‖) ^ (-(6 : ℝ))) := by
    refine Integrable.const_mul (integrable_one_add_norm ?_) _
    rw [finrank_euclideanSpace_fin]; norm_num
  refine hint.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 : |kvw φ η v w x| ≤ A * (1 + ‖x‖)⁻¹ ^ 3 := by
    refine (hC η hη v w x).trans ?_
    have := inv_max_le hη x
    have h3 : ((max ‖x‖ η) ^ 3)⁻¹ ≤ (((1 + η) / η) * (1 + ‖x‖)⁻¹) ^ 3 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) this 3
    calc C * ‖v‖ * ‖w‖ * ((max ‖x‖ η) ^ 3)⁻¹
        ≤ C * ‖v‖ * ‖w‖ * ((((1 + η) / η) * (1 + ‖x‖)⁻¹) ^ 3) := by gcongr
      _ = A * (1 + ‖x‖)⁻¹ ^ 3 := by rw [hA, mul_pow]; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  calc |kvw φ η v w x| ^ 2 ≤ (A * (1 + ‖x‖)⁻¹ ^ 3) ^ 2 := by gcongr
    _ = A ^ 2 * (1 + ‖x‖) ^ (-(6 : ℝ)) := by
        rw [mul_pow, ← pow_mul, Real.rpow_neg (by positivity)]
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]

/-- Gradient bound for the regularized kernels (`Banuelos`' hypothesis `|∇K| ≤ B |x|^{-n-1}`,
`n = 3`): `‖D k_{v,w}(x)‖ ≤ C ‖v‖ ‖w‖ (‖x‖ ∨ η)^{-4} ≤ C ‖v‖ ‖w‖ ‖x‖^{-4}`, `C` independent of `η`. -/
theorem norm_fderiv_kvw_le (hφ : IsRadialMollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ v w x : Space,
      ‖fderiv ℝ (kvw φ η v w) x‖ ≤ C * ‖v‖ * ‖w‖ * ((max ‖x‖ η) ^ 4)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound_iteratedFDeriv_kernelSmooth 2
  refine ⟨C, hC0, fun η hη v w x => ?_⟩
  have hK := hφ.contDiff_kernelSmooth hη
  have h2 := hC η hη x
  have e : ‖fderiv ℝ (fderiv ℝ (kernelSmooth φ η)) x‖ = ‖iteratedFDeriv ℝ 2 (kernelSmooth φ η) x‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  have hd1 : Differentiable ℝ (fderiv ℝ (kernelSmooth φ η)) :=
    (hK.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfun : kvw φ η v w = fun y => innerSL ℝ w (fderiv ℝ (kernelSmooth φ η) y v) :=
    funext fun y => kvw_eq hφ hη v w y
  have hderiv : HasFDerivAt (kvw φ η v w)
      ((innerSL ℝ w).comp ((ContinuousLinearMap.apply ℝ Space v).comp (fderiv ℝ (fderiv ℝ (kernelSmooth φ η)) x))) x := by
    rw [hfun]
    exact (innerSL ℝ w).hasFDerivAt.comp x ((ContinuousLinearMap.apply ℝ Space v).hasFDerivAt.comp x (hd1 x).hasFDerivAt)
  rw [hderiv.fderiv]
  calc ‖(innerSL ℝ w).comp ((ContinuousLinearMap.apply ℝ Space v).comp (fderiv ℝ (fderiv ℝ (kernelSmooth φ η)) x))‖
      ≤ ‖innerSL ℝ w‖ * (‖ContinuousLinearMap.apply ℝ Space v‖ * ‖fderiv ℝ (fderiv ℝ (kernelSmooth φ η)) x‖) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖w‖ * (‖v‖ * (C * ((max ‖x‖ η) ^ (2 + 2))⁻¹)) := by
        gcongr
        · exact (innerSL_apply_norm ℝ w).le
        · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
            (fun f => by simpa [mul_comm] using f.le_opNorm v)
        · rw [e]; exact h2
    _ = C * ‖v‖ * ‖w‖ * ((max ‖x‖ η) ^ 4)⁻¹ := by ring

end L2

section Dist

variable {φ : Space → ℝ}

/-- `φ_η` as a (complex-valued) Schwartz function. -/
noncomputable def rhoS (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) : 𝓢(Space, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => ((mollScale φ η x : ℝ) : ℂ))
    ((hφ.hasCompactSupport_mollScale hη).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (hφ.contDiff_mollScale η))

theorem rhoS_apply (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (x : Space) :
    rhoS hφ hη x = ((mollScale φ η x : ℝ) : ℂ) := rfl

/-- The distributional identity `Δ k_{v,w} = 4π ∂_v ∂_w φ_η` in `𝓢'`. -/
theorem laplacian_kvw (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (v w : Space)
    (hk : MemLp (fun x => ((kvw φ η v w x : ℝ) : ℂ)) 2 volume) :
    Δ (Lp.toTemperedDistribution (hk.toLp _ : Lp (α := Space) ℂ 2)) =
      (4 * Real.pi : ℂ) • ∂_{v} (∂_{w} ((rhoS hφ hη : 𝓢(Space, ℂ)) : 𝓢'(Space, ℂ))) := by
  ext u
  rw [TemperedDistribution.laplacian_apply_apply, Lp.toTemperedDistribution_apply]
  have h1 : ∫ x, (Δ u) x • (MemLp.toLp (fun x => ((kvw φ η v w x : ℝ) : ℂ)) hk) x =
      ∫ x, kvw φ η v w x • (Δ u) x := by
    refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp] with x hx
    rw [hx, Complex.real_smul, smul_eq_mul, mul_comm]
  rw [h1, kernel_identity hφ hη v w u]
  simp [TemperedDistribution.lineDerivOp_apply_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [rhoS_apply]; rw [mul_comm])

open TemperedDistribution in
theorem fourier_kvw (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (v w : Space) :
    ∃ hk : MemLp (fun x => ((kvw φ η v w x : ℝ) : ℂ)) 2 volume,
      ∀ᵐ ξ : Space, (⇑(𝓕 (hk.toLp _ : Lp (α := Space) ℂ 2) : Lp (α := Space) ℂ 2)) ξ =
        ((4 * Real.pi * (inner ℝ ξ v * inner ℝ ξ w / ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          ((𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) ξ) := by
  have hk := memLp_kvw hφ hη v w
  refine ⟨hk, ?_⟩
  have hD := laplacian_kvw hφ hη v w hk
  have hF := congrArg (fun X : 𝓢'(Space, ℂ) => 𝓕 X) hD
  simp only [laplacian_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM, map_smul,
    fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq] at hF
  rw [← Complex.coe_smul (-(2 * Real.pi) ^ 2)] at hF
  simp only [FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq] at hF
  rw [Lp.fourier_toTemperedDistribution_eq, fourier_toTemperedDistributionCLM_eq] at hF
  have hT : ∀ t : 𝓢(Space, ℂ), _ := fun t => congrArg (fun X : 𝓢'(Space, ℂ) => X t) hF
  simp only [ContinuousLinearMap.smul_apply, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply] at hT
  set M : Lp ℂ 2 (volume : Measure Space) := 𝓕 (MemLp.toLp (fun x => ((kvw φ η v w x : ℝ) : ℂ)) hk) with hM
  have hg1 : (fun x : Space => ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hgv : (fun x : Space => ((⟪x, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hgw : (fun x : Space => ((⟪x, w⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [SchwartzMap.smulLeftCLM_apply_apply hg1, SchwartzMap.smulLeftCLM_apply_apply hgv,
    SchwartzMap.smulLeftCLM_apply_apply hgw] at hT
  have hMloc : LocallyIntegrable (fun x => (M : Space → ℂ) x) volume :=
    (Lp.memLp M).locallyIntegrable (by norm_num)
  have hρloc : LocallyIntegrable (fun x => ((𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) x)) volume :=
    (SchwartzMap.continuous _).locallyIntegrable
  set c₁ : ℂ := ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) with hc₁
  set c₂ : ℂ := (4 * Real.pi) * (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I) with hc₂
  set F₁ : Space → ℂ := fun x => ((‖x‖ ^ 2 : ℝ) : ℂ) * (M : Space → ℂ) x with hF₁
  set F₂ : Space → ℂ := fun x => (((⟪x, v⟫ : ℝ) : ℂ) * ((⟪x, w⟫ : ℝ) : ℂ)) *
    ((𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) x) with hF₂
  have hF₁loc : LocallyIntegrable F₁ volume :=
    LocallyIntegrable.continuous_mul (by fun_prop) hMloc
  have hF₂loc : LocallyIntegrable F₂ volume :=
    LocallyIntegrable.continuous_mul (by fun_prop) hρloc
  have hh : LocallyIntegrable (fun x => c₁ * F₁ x - c₂ * F₂ x) volume := by
    exact (hF₁loc.smul c₁).sub (hF₂loc.smul c₂)
  have hzero : ∀ᵐ x : Space, c₁ * F₁ x - c₂ * F₂ x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh ?_
    intro g hg hgc
    have hgcC : HasCompactSupport (fun x => ((g x : ℝ) : ℂ)) := hgc.comp_left Complex.ofReal_zero
    set t : 𝓢(Space, ℂ) := hgcC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg) with ht
    have ht' : ∀ x, t x = ((g x : ℝ) : ℂ) := fun x => rfl
    have e1 := hT t
    have hgc' : Continuous g := hg.continuous
    have i1 : Integrable (fun x => g x • F₁ x) volume :=
      hF₁loc.integrable_smul_left_of_hasCompactSupport hgc' hgc
    have i2 : Integrable (fun x => g x • F₂ x) volume :=
      hF₂loc.integrable_smul_left_of_hasCompactSupport hgc' hgc
    have j1 : ∫ x, (((‖x‖ ^ 2 : ℝ) : ℂ) • t x) • (M : Space → ℂ) x = ∫ x, g x • F₁ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ht', hF₁, smul_eq_mul, Complex.real_smul]; ring
    have j2 : ∫ x, (((⟪x, w⟫ : ℝ) : ℂ) • (((⟪x, v⟫ : ℝ) : ℂ) • t x)) •
        ((𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) x) = ∫ x, g x • F₂ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ht', hF₂, smul_eq_mul, Complex.real_smul]; ring
    rw [j1, j2] at e1
    have e2 : ∫ x, g x • (c₁ * F₁ x - c₂ * F₂ x) =
        c₁ * (∫ x, g x • F₁ x) - c₂ * (∫ x, g x • F₂ x) := by
      have e : ∀ x, g x • (c₁ * F₁ x - c₂ * F₂ x) = c₁ • (g x • F₁ x) - c₂ • (g x • F₂ x) := by
        intro x; simp only [Complex.real_smul, smul_eq_mul]; ring
      simp_rw [e]
      rw [integral_sub (f := fun x => c₁ • (g x • F₁ x)) (g := fun x => c₂ • (g x • F₂ x))
        (i1.smul c₁) (i2.smul c₂), integral_smul, integral_smul]
      simp only [smul_eq_mul]
    rw [e2]
    simp only [smul_eq_mul] at e1
    rw [hc₂]
    linear_combination e1
  filter_upwards [hzero, ae_ne_point (0 : Space)] with ξ h h0
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hnC : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [hF₁, hF₂, hc₁, hc₂] at h
  push_cast at h ⊢
  field_simp
  have h2 : (2 * (Real.pi : ℂ)) ^ 2 * ((M : Space → ℂ) ξ * (‖ξ‖ : ℂ) ^ 2 -
      4 * Real.pi * ((⟪ξ, v⟫ : ℝ) : ℂ) * ((⟪ξ, w⟫ : ℝ) : ℂ) * (𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) ξ) = 0 := by
    linear_combination (-1 : ℂ) * h + (-(4 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) ^ 2 *
      (((⟪ξ, v⟫ : ℝ) : ℂ) * ((⟪ξ, w⟫ : ℝ) : ℂ) * (𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) ξ)) * Complex.I_sq
  have h3 : (2 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero hπ)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)

theorem norm_fourier_rhoS_le (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (ξ : Space) :
    ‖(𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) ξ‖ ≤ 1 := by
  calc ‖(𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) ξ‖
      = ‖∫ (x : Space), 𝐞 (-inner ℝ x ξ) • (rhoS hφ hη) x‖ := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    _ ≤ ∫ (x : Space), ‖𝐞 (-inner ℝ x ξ) • (rhoS hφ hη) x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, mollScale φ η x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [rhoS_apply, abs_of_nonneg (hφ.mollScale_nonneg hη x)]
    _ = 1 := hφ.integral_mollScale hη

/-- **`newton_fundamental_solution`, multiplier clause.** For `k_{v,w} = (∂_v K^w) * φ_η`
(`K^w = ⟨w, K⟩`), `k_{v,w} ∈ L²` and its `L²` Fourier transform equals
`4π ⟨ξ,v⟩⟨ξ,w⟩ ‖ξ‖⁻² φ̂_η(ξ)` almost everywhere, in particular `|k̂_{v,w}| ≤ 4π ‖v‖ ‖w‖`
(`≤ 4π` for unit vectors, e.g. `v = e_j`, `w = e_ℓ`). -/
theorem multiplier_bound (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (v w : Space) :
    ∃ hk : MemLp (fun x => ((kvw φ η v w x : ℝ) : ℂ)) 2 volume,
      (∀ᵐ ξ : Space, (⇑(𝓕 (hk.toLp _ : Lp (α := Space) ℂ 2) : Lp (α := Space) ℂ 2)) ξ =
        ((4 * Real.pi * (inner ℝ ξ v * inner ℝ ξ w / ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          ((𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) ξ)) ∧
      ∀ᵐ ξ : Space, ‖(⇑(𝓕 (hk.toLp _ : Lp (α := Space) ℂ 2) : Lp (α := Space) ℂ 2)) ξ‖ ≤
        4 * Real.pi * (‖v‖ * ‖w‖) := by
  obtain ⟨hk, h⟩ := fourier_kvw hφ hη v w
  refine ⟨hk, h, ?_⟩
  filter_upwards [h] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_fourier_rhoS_le hφ hη ξ
  have h2 : |4 * Real.pi * (inner ℝ ξ v * inner ℝ ξ w / ‖ξ‖ ^ 2)| ≤ 4 * Real.pi * (‖v‖ * ‖w‖) := by
    rcases eq_or_ne ξ 0 with rfl | h0
    · simp; positivity
    have hn : 0 < ‖ξ‖ ^ 2 := by positivity
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    gcongr
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, abs_mul]
    have a1 := abs_real_inner_le_norm ξ v
    have a2 := abs_real_inner_le_norm ξ w
    calc |inner ℝ ξ v| * |inner ℝ ξ w| ≤ (‖ξ‖ * ‖v‖) * (‖ξ‖ * ‖w‖) := by gcongr
      _ = ‖v‖ * ‖w‖ * ‖ξ‖ ^ 2 := by ring
  calc |4 * Real.pi * (inner ℝ ξ v * inner ℝ ξ w / ‖ξ‖ ^ 2)| * ‖(𝓕 (rhoS hφ hη) : 𝓢(Space, ℂ)) ξ‖
      ≤ (4 * Real.pi * (‖v‖ * ‖w‖)) * 1 := by gcongr
    _ = _ := mul_one _

end Dist

end TerminalFieldCoulomb.Cube



