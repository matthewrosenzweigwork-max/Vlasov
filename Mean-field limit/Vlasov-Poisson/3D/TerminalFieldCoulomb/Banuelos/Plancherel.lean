import Mathlib

/-!
# Bañuelos, eq. (6.13): Plancherel (supporting estimate `b_plancherel`)

Source: `external:banuelos2020#eq6.13`.  Hypotheses: `f ∈ L¹ ∩ L²`.  Conclusion: the Fourier
transform extends to an `L²` isometry.

* `plancherel_norm`: `‖𝓕 f‖₂ = ‖f‖₂` for every `f ∈ L²` (Mathlib's extension of the Fourier
  transform of Schwartz functions);
* `fourierL2_ae_eq_integral`: for `f ∈ L¹ ∩ L²`, the `L²` Fourier transform is a.e. equal to the
  integral `∫ e^{-2πi⟨x,ξ⟩} f(x) dx` (the "extension" is an extension of the integral transform);
* `eLpNorm_fourier_eq`, `integral_norm_sq_fourier_eq`: the identity `‖f̂‖₂ = ‖f‖₂` for `f ∈ L¹ ∩ L²`
  with the integral transform `f̂`.

All for a finite-dimensional real inner product space `E` with its Haar volume.
-/

namespace TerminalFieldCoulomb.Banuelos

open MeasureTheory Filter FourierTransform SchwartzMap
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Plancherel: the `L²` Fourier transform is an isometry. -/
theorem plancherel_norm (f : Lp (α := E) ℂ 2 volume) : ‖𝓕 f‖ = ‖f‖ := Lp.norm_fourier_eq f

/-- For `f ∈ L¹ ∩ L²` the `L²` Fourier transform is a.e. the integral Fourier transform. -/
theorem fourierL2_ae_eq_integral {f : E → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∀ᵐ ξ : E, (⇑(𝓕 (hf2.toLp f : Lp (α := E) ℂ 2 volume) : Lp (α := E) ℂ 2 volume)) ξ = 𝓕 f ξ := by
  set T : Lp (α := E) ℂ 2 volume := hf2.toLp f with hT
  set G : Lp (α := E) ℂ 2 volume := 𝓕 T with hG
  have hHc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hHloc : LocallyIntegrable (𝓕 f) volume := hHc.locallyIntegrable
  have hGloc : LocallyIntegrable (fun x => (G : E → ℂ) x) volume :=
    (Lp.memLp G).locallyIntegrable (by norm_num)
  have hh : LocallyIntegrable (fun x => (G : E → ℂ) x - 𝓕 f x) volume := hGloc.sub hHloc
  have hzero : ∀ᵐ x : E, (G : E → ℂ) x - 𝓕 f x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh ?_
    intro g hg hgc
    have hgcC : HasCompactSupport (fun x => ((g x : ℝ) : ℂ)) := hgc.comp_left Complex.ofReal_zero
    set t : 𝓢(E, ℂ) := hgcC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg) with ht
    have ht' : ∀ x, t x = ((g x : ℝ) : ℂ) := fun x => rfl
    have hgc' : Continuous g := hg.continuous
    have i1 : Integrable (fun x => g x • (G : E → ℂ) x) volume :=
      hGloc.integrable_smul_left_of_hasCompactSupport hgc' hgc
    have i2 : Integrable (fun x => g x • 𝓕 f x) volume :=
      hHloc.integrable_smul_left_of_hasCompactSupport hgc' hgc
    -- distributional side
    have e1 : ∫ x, t x • (G : E → ℂ) x = ∫ x, (𝓕 t) x • f x := by
      have h := congrArg (fun X : 𝓢'(E, ℂ) => X t)
        (Lp.fourier_toTemperedDistribution_eq T)
      simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hT, hx]
    -- classical side
    have e2 : ∫ x, t x • 𝓕 f x = ∫ x, (𝓕 t) x • f x := by
      have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
        Real.continuous_fourierChar continuous_inner hf1 (t.integrable (μ := volume))
      have hflip : (innerₗ E).flip = innerₗ E := by
        ext x y; simp [real_inner_comm]
      rw [hflip] at this
      have this' : ∫ ξ, 𝓕 f ξ * t ξ = ∫ x, f x * (𝓕 t) x := this
      calc ∫ x, t x • 𝓕 f x = ∫ ξ, 𝓕 f ξ * t ξ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            simp only [smul_eq_mul]; ring
        _ = ∫ x, f x * (𝓕 t) x := this'
        _ = ∫ x, (𝓕 t) x • f x := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            simp only [smul_eq_mul]; ring
      all_goals rfl
    have j1 : ∫ x, g x • (G : E → ℂ) x = ∫ x, t x • (G : E → ℂ) x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [ht', Complex.real_smul, smul_eq_mul]
    have j2 : ∫ x, g x • 𝓕 f x = ∫ x, t x • 𝓕 f x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [ht', Complex.real_smul, smul_eq_mul]
    have : ∫ x, g x • ((G : E → ℂ) x - 𝓕 f x) =
        (∫ x, g x • (G : E → ℂ) x) - ∫ x, g x • 𝓕 f x := by
      simp_rw [smul_sub]
      exact integral_sub i1 i2
    rw [this, j1, j2, e1, e2, sub_self]
  filter_upwards [hzero] with x hx using sub_eq_zero.1 hx

/-- `‖f̂‖₂ = ‖f‖₂` for `f ∈ L¹ ∩ L²`, with `f̂` the integral Fourier transform (as an `eLpNorm`). -/
theorem eLpNorm_fourier_eq {f : E → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  have hae := fourierL2_ae_eq_integral hf1 hf2
  have h1 : eLpNorm (𝓕 f) 2 volume =
      eLpNorm (⇑(𝓕 (hf2.toLp f : Lp (α := E) ℂ 2 volume) : Lp (α := E) ℂ 2 volume)) 2 volume :=
    eLpNorm_congr_ae (hae.mono fun x hx => hx.symm)
  have hn := plancherel_norm (hf2.toLp f : Lp (α := E) ℂ 2 volume)
  rw [Lp.norm_def, Lp.norm_def] at hn
  have h2 := (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1 hn
  rw [h1, h2]
  exact eLpNorm_congr_ae hf2.coeFn_toLp

end TerminalFieldCoulomb.Banuelos
