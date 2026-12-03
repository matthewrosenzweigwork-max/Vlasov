import Mathlib
import TerminalFieldCoulomb.Banuelos.Plancherel

/-!
# `L²` convolution bound for kernels with bounded Fourier transform (input to `banuelos_thm_7_2`)

Source: Bañuelos Thm 7.2 proof, the `p = 2` step "by Plancherel, `‖K * f‖₂ ≤ B ‖f‖₂`".

* `young_L2_L1`, `eLpNorm_convolution_le`: `‖K ⋆ f‖₂ ≤ ‖K‖₂ ‖f‖₁` (Cauchy–Schwarz form of Young).
* `tendsto_eLpNorm_sub_truncate`: `K 1_{|x|≤N} → K` in `L²`.
* `eLpNorm_fourierL2_sub`: `‖𝓕K' - G‖₂ ≤ ‖K' - K‖₂` for `K' ∈ L¹ ∩ L²`, `G` a representative of `𝓕_{L²}K`.
* `l2_multiplier_bound`: for `K ∈ L²` with `‖G‖ ≤ B` a.e. (`G` a representative of the `L²` Fourier
  transform of `K`, Mathlib normalisation `e^{-2πi⟨x,ξ⟩}`) and `f ∈ L¹ ∩ L²`:
  `‖K ⋆ f‖₂ ≤ B ‖f‖₂`, with `(K ⋆ f)(x) = ∫ K(t) f(x-t) dt`.  The convolution theorem for `L²`
  kernels is used through truncation (`𝓕(K_N ⋆ f) = 𝓕K_N · 𝓕f` pointwise for `K_N ∈ L¹`).
-/

namespace TerminalFieldCoulomb.Banuelos
open MeasureTheory ENNReal Convolution ContinuousLinearMap
variable {α : Type*} [MeasurableSpace α]

theorem lintegral_mul_sq_le (μ : Measure α) {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ^ 2 ∂μ) * ∫⁻ x, b x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (by constructor <;> norm_num) ha hb
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow] at h2
  refine h2.trans (le_of_eq ?_)
  simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem young_L2_L1 {K f : E → ℂ} (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ‖(K ⋆[mul ℂ ℂ] f) x‖ₑ ^ 2 ≤ (∫⁻ t, ‖K t‖ₑ ^ 2) * (∫⁻ t, ‖f t‖ₑ) ^ 2 := by
  have hKm : AEMeasurable (fun t => ‖K t‖ₑ) volume := hK.enorm
  have hfm : AEMeasurable (fun t => ‖f t‖ₑ) volume := hf.enorm
  have hfsq : ∀ x : E, AEMeasurable (fun t => ‖f (x - t)‖ₑ) volume := fun x =>
    hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
  have hh : ∀ w : ℝ≥0∞, (w ^ (1/2:ℝ)) ^ 2 = w := by
    intro w; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hpt : ∀ x : E, ‖(K ⋆[mul ℂ ℂ] f) x‖ₑ ^ 2 ≤
      (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
    intro x
    have h1 : ‖(K ⋆[mul ℂ ℂ] f) x‖ₑ ≤ ∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      simp [enorm_mul]
    have h2 : (∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ) ^ 2 ≤
        (∫⁻ t, (‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) * ∫⁻ t, (‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2 := by
      have := lintegral_mul_sq_le volume (a := fun t => ‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ))
        (b := fun t => ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) (hKm.mul ((hfsq x).pow_const _)) ((hfsq x).pow_const _)
      refine le_trans (le_of_eq ?_) this
      congr 1
      refine lintegral_congr fun t => ?_
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have h3 : (∫⁻ t, (‖K t‖ₑ * ‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) = ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
      refine lintegral_congr fun t => ?_
      rw [mul_pow, hh]
    have h4 : (∫⁻ t, (‖f (x - t)‖ₑ ^ (1/2 : ℝ)) ^ 2) = ∫⁻ t, ‖f t‖ₑ := by
      rw [← lintegral_sub_left_eq_self (fun t => ‖f t‖ₑ) x]
      refine lintegral_congr fun t => ?_
      rw [hh]
    rw [h3, h4, mul_comm] at h2
    exact (pow_le_pow_left' h1 2).trans h2
  have hpm : AEMeasurable (fun p : E × E => ‖K p.2‖ₑ ^ 2 * ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) := by
    have a1 : AEMeasurable (fun p : E × E => ‖K p.2‖ₑ) (volume.prod volume) :=
      hKm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have a2 : AEMeasurable (fun p : E × E => ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) :=
      hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact (a1.pow_const 2).mul a2
  calc ∫⁻ x, ‖(K ⋆[mul ℂ ℂ] f) x‖ₑ ^ 2
      ≤ ∫⁻ x, (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := lintegral_mono hpt
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ x, ∫⁻ t, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
        rw [lintegral_const_mul'' _ (by exact hpm.lintegral_prod_right')]
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ∫⁻ x, ‖K t‖ₑ ^ 2 * ‖f (x - t)‖ₑ := by
        rw [lintegral_lintegral_swap hpm]
    _ = (∫⁻ t, ‖f t‖ₑ) * ∫⁻ t, ‖K t‖ₑ ^ 2 * ∫⁻ x, ‖f x‖ₑ := by
        congr 1
        refine lintegral_congr fun t => ?_
        have hm : AEMeasurable (fun x => ‖f (x - t)‖ₑ) volume :=
          hfm.comp_quasiMeasurePreserving (measurePreserving_sub_right volume t).quasiMeasurePreserving
        rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) t]
    _ = _ := by
        rw [lintegral_mul_const'' _ (hKm.pow_const 2)]; ring

theorem eLpNorm_two_eq {g : E → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume = (∫⁻ x, ‖g x‖ₑ ^ 2) ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  simp

theorem eLpNorm_convolution_le {K f : E → ℂ} (hK : AEStronglyMeasurable K volume)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (K ⋆[mul ℂ ℂ] f) 2 volume ≤ eLpNorm K 2 volume * eLpNorm f 1 volume := by
  rw [eLpNorm_two_eq (hK.convolution _ hf), eLpNorm_two_eq hK, eLpNorm_one_eq_lintegral_enorm]
  all_goals try exact hf
  have h := young_L2_L1 hK hf
  calc (∫⁻ x, ‖(K ⋆[mul ℂ ℂ] f) x‖ₑ ^ 2) ^ (1/2 : ℝ)
      ≤ ((∫⁻ t, ‖K t‖ₑ ^ 2) * (∫⁻ t, ‖f t‖ₑ) ^ 2) ^ (1/2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = (∫⁻ t, ‖K t‖ₑ ^ 2) ^ (1/2 : ℝ) * ∫⁻ t, ‖f t‖ₑ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

open Filter Topology Metric

theorem tendsto_eLpNorm_sub_truncate {K : E → ℂ} (hK : MemLp K 2) :
    Tendsto (fun N : ℕ => eLpNorm (K - (closedBall (0:E) N).indicator K) 2 volume) atTop (𝓝 0) := by
  have hKm := hK.aestronglyMeasurable
  have hfin : ∫⁻ x, ‖K x‖ₑ ^ 2 ≠ ∞ := by
    have := hK.eLpNorm_lt_top
    rw [eLpNorm_two_eq hKm] at this
    intro h; rw [h] at this; simp at this
  have hsq : Tendsto (fun N : ℕ => ∫⁻ x, ‖(K - (closedBall (0:E) N).indicator K) x‖ₑ ^ 2) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := volume)
      (F := fun (N : ℕ) x => ‖(K - (closedBall (0:E) N).indicator K) x‖ₑ ^ 2)
      (f := fun _ => 0) (bound := fun x => ‖K x‖ₑ ^ 2)
      (fun N => by
        have : AEStronglyMeasurable (K - (closedBall (0:E) N).indicator K) volume :=
          hKm.sub (hKm.indicator measurableSet_closedBall)
        exact this.enorm.pow_const 2)
      (fun N => Eventually.of_forall fun x => by
        by_cases h : x ∈ closedBall (0:E) N <;> simp [h])
      hfin
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
        filter_upwards [eventually_ge_atTop M] with N hN
        have : x ∈ closedBall (0:E) N := by
          simp only [mem_closedBall, dist_zero_right]; exact hM.trans (by exact_mod_cast hN)
        simp [this])
    simpa using this
  have hmeas : ∀ N : ℕ, AEStronglyMeasurable (K - (closedBall (0:E) N).indicator K) volume := fun N =>
    hKm.sub (hKm.indicator measurableSet_closedBall)
  simp_rw [eLpNorm_two_eq (hmeas _)]
  have := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ)) |>.tendsto 0).comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact this

open FourierTransform

theorem eLpNorm_fourierL2_sub {K K' : E → ℂ} (hK : MemLp K 2 volume) (hK' : MemLp K' 2 volume)
    (hK'1 : Integrable K' volume) {G : E → ℂ}
    (hG : G =ᵐ[volume] ⇑(𝓕 (hK.toLp K : Lp (α := E) ℂ 2 volume) : Lp (α := E) ℂ 2 volume)) :
    eLpNorm (fun ξ => 𝓕 K' ξ - G ξ) 2 volume ≤ eLpNorm (K' - K) 2 volume := by
  set a : Lp (α := E) ℂ 2 volume := hK'.toLp K'
  set b : Lp (α := E) ℂ 2 volume := hK.toLp K
  have hae := fourierL2_ae_eq_integral hK'1 hK'
  have h1 : (fun ξ => 𝓕 K' ξ - G ξ) =ᵐ[volume] ⇑(𝓕 (a - b) : Lp (α := E) ℂ 2 volume) := by
    have hs : (𝓕 (a - b) : Lp (α := E) ℂ 2 volume) = 𝓕 a - 𝓕 b := by
      exact (Lp.fourierTransformₗᵢ E ℂ).map_sub a b
    rw [hs]
    filter_upwards [hae, hG, Lp.coeFn_sub (𝓕 a : Lp (α := E) ℂ 2 volume) (𝓕 b)] with ξ h1 h2 h3
    rw [h3]; simp only [Pi.sub_apply]; rw [h2, ← h1]
  have h2 : ⇑(a - b) =ᵐ[volume] K' - K := by
    filter_upwards [Lp.coeFn_sub a b, hK'.coeFn_toLp, hK.coeFn_toLp] with x h1 h2 h3
    rw [h1]; simp only [Pi.sub_apply]; rw [h2, h3]
  have hn := plancherel_norm (a - b)
  rw [Lp.norm_def, Lp.norm_def] at hn
  have h3 := (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1 hn
  rw [eLpNorm_congr_ae h1, h3, eLpNorm_congr_ae h2]

theorem fourier_norm_le_integral_norm {f : E → ℂ} (_hf : Integrable f volume) (ξ : E) :
    ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := by
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- Bound for a truncated kernel. -/
theorem eLpNorm_conv_trunc_le {K' f : E → ℂ} (hK' : MemLp K' 2 volume)
    (hK'1 : Integrable K' volume) (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    {K : E → ℂ} (hK : MemLp K 2 volume) {G : E → ℂ}
    (hG : G =ᵐ[volume] ⇑(𝓕 (hK.toLp K : Lp (α := E) ℂ 2 volume) : Lp (α := E) ℂ 2 volume))
    {B : ℝ} (hB : ∀ᵐ ξ, ‖G ξ‖ ≤ B) :
    eLpNorm (K' ⋆[mul ℂ ℂ] f) 2 volume ≤
      ENNReal.ofReal (∫ x, ‖f x‖) * eLpNorm (K' - K) 2 volume + ENNReal.ofReal B * eLpNorm f 2 volume := by
  set c : ℝ := ∫ x, ‖f x‖ with hc
  have hc0 : 0 ≤ c := integral_nonneg fun _ => norm_nonneg _
  have hT1 : Integrable (K' ⋆[mul ℂ ℂ] f) volume := hK'1.integrable_convolution _ hf1
  have hT2 : MemLp (K' ⋆[mul ℂ ℂ] f) 2 volume := by
    refine lt_of_le_of_lt (eLpNorm_convolution_le hK'.aestronglyMeasurable hf1.aestronglyMeasurable) ?_
    exact ENNReal.mul_lt_top hK'.eLpNorm_lt_top (memLp_one_iff_integrable.2 hf1).eLpNorm_lt_top
  rw [← eLpNorm_fourier_eq hT1 hT2]
  have hF : ∀ ξ, 𝓕 (K' ⋆[mul ℂ ℂ] f) ξ = 𝓕 K' ξ * 𝓕 f ξ := fun ξ =>
    Real.fourier_mul_convolution_eq hK'1 hf1 ξ
  have hφc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hKc : Continuous (𝓕 K') :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hK'1
  have hGm : AEStronglyMeasurable G volume := (Lp.aestronglyMeasurable _).congr hG.symm
  have hDm : AEStronglyMeasurable (fun ξ => 𝓕 K' ξ - G ξ) volume := hKc.aestronglyMeasurable.sub hGm
  have hφb : ∀ ξ, ‖𝓕 f ξ‖₊ ≤ c.toNNReal := fun ξ => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal c hc0]
    exact fourier_norm_le_integral_norm hf1 ξ
  have e1 : 𝓕 (K' ⋆[mul ℂ ℂ] f) =
      (fun ξ => (𝓕 K' ξ - G ξ) * 𝓕 f ξ) + (fun ξ => G ξ * 𝓕 f ξ) := by
    funext ξ; simp only [hF, Pi.add_apply]; ring
  have t1 : eLpNorm (fun ξ => (𝓕 K' ξ - G ξ) * 𝓕 f ξ) 2 volume ≤
      ENNReal.ofReal c * eLpNorm (fun ξ => 𝓕 K' ξ - G ξ) 2 volume := by
    have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume) (c := c.toNNReal)
      (f := fun ξ => (𝓕 K' ξ - G ξ) * 𝓕 f ξ) (g := fun ξ => 𝓕 K' ξ - G ξ)
      (hDm.mul hφc.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by
        rw [nnnorm_mul, mul_comm]; exact mul_le_mul_left (hφb ξ) _) 2
    simpa [ENNReal.smul_def, ENNReal.ofReal] using this
  have t2 : eLpNorm (fun ξ => G ξ * 𝓕 f ξ) 2 volume ≤ ENNReal.ofReal B * eLpNorm (𝓕 f) 2 volume := by
    have hBn : ∀ᵐ ξ ∂volume, ‖G ξ * 𝓕 f ξ‖₊ ≤ B.toNNReal * ‖𝓕 f ξ‖₊ := by
      filter_upwards [hB] with ξ h
      rw [nnnorm_mul]
      refine mul_le_mul_left ?_ _
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact h.trans (Real.le_coe_toNNReal B)
    have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume) (c := B.toNNReal)
      (f := fun ξ => G ξ * 𝓕 f ξ) (g := 𝓕 f) (hGm.mul hφc.aestronglyMeasurable) hBn 2
    simpa [ENNReal.smul_def, ENNReal.ofReal] using this
  rw [e1]
  calc eLpNorm ((fun ξ => (𝓕 K' ξ - G ξ) * 𝓕 f ξ) + (fun ξ => G ξ * 𝓕 f ξ)) 2 volume
      ≤ eLpNorm (fun ξ => (𝓕 K' ξ - G ξ) * 𝓕 f ξ) 2 volume + eLpNorm (fun ξ => G ξ * 𝓕 f ξ) 2 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal c * eLpNorm (K' - K) 2 volume + ENNReal.ofReal B * eLpNorm f 2 volume := by
        gcongr
        · exact t1.trans (by gcongr; exact eLpNorm_fourierL2_sub hK hK'  hK'1 hG)
        · rw [eLpNorm_fourier_eq hf1 hf2] at t2; exact t2

/-- **L² convolution multiplier bound.** For `K ∈ L²` whose `L²` Fourier transform (any
representative `G`) satisfies `|G| ≤ B` a.e., and `f ∈ L¹ ∩ L²`: `‖K ⋆ f‖₂ ≤ B ‖f‖₂`.
(Here `K ⋆ f (x) = ∫ K(t) f(x - t) dt`, which exists everywhere for `K, f ∈ L²`.) -/
theorem l2_multiplier_bound {K f : E → ℂ} (hK : MemLp K 2 volume)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) {G : E → ℂ}
    (hG : G =ᵐ[volume] ⇑(𝓕 (hK.toLp K : Lp (α := E) ℂ 2 volume) : Lp (α := E) ℂ 2 volume))
    {B : ℝ} (hB : ∀ᵐ ξ, ‖G ξ‖ ≤ B) :
    eLpNorm (K ⋆[mul ℂ ℂ] f) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by
  set c : ℝ := ∫ x, ‖f x‖ with hc
  set Kn : ℕ → E → ℂ := fun N => (closedBall (0:E) N).indicator K with hKn
  have hKn2 : ∀ N, MemLp (Kn N) 2 volume := fun N => hK.indicator measurableSet_closedBall
  have hKn1 : ∀ N, Integrable (Kn N) volume := fun N => by
    have : IsFiniteMeasure (volume.restrict (closedBall (0:E) N)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0:E) N).measure_lt_top⟩
    have : MemLp K 2 (volume.restrict (closedBall (0:E) N)) := hK.restrict _
    have h1 : Integrable K (volume.restrict (closedBall (0:E) N)) :=
      this.integrable (by norm_num)
    exact (integrable_indicator_iff measurableSet_closedBall).2 h1
  have hex : ∀ g : E → ℂ, MemLp g 2 volume → ConvolutionExists g f (mul ℂ ℂ) volume := fun g hg =>
    ConvolutionExists.of_memLp_memLp (mul ℂ ℂ) hg hf2
  have hsplit : ∀ N, K ⋆[mul ℂ ℂ] f = (K - Kn N) ⋆[mul ℂ ℂ] f + Kn N ⋆[mul ℂ ℂ] f := fun N => by
    rw [← ConvolutionExists.add_distrib (hex _ (hK.sub (hKn2 N))) (hex _ (hKn2 N))]
    simp
  set ε : ℕ → ℝ≥0∞ := fun N => eLpNorm (K - Kn N) 2 volume with hε
  have hK1 : ∀ N, eLpNorm ((K - Kn N) ⋆[mul ℂ ℂ] f) 2 volume ≤ ε N * eLpNorm f 1 volume := fun N =>
    eLpNorm_convolution_le (hK.aestronglyMeasurable.sub (hK.aestronglyMeasurable.indicator measurableSet_closedBall)) hf1.aestronglyMeasurable
  have hbound : ∀ N, eLpNorm (K ⋆[mul ℂ ℂ] f) 2 volume ≤
      ε N * eLpNorm f 1 volume + (ENNReal.ofReal c * ε N + ENNReal.ofReal B * eLpNorm f 2 volume) := fun N => by
    rw [hsplit N]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add (hK1 N) ?_)
    have := eLpNorm_conv_trunc_le (hKn2 N) (hKn1 N) hf1 hf2 hK hG hB
    rwa [eLpNorm_sub_comm (f := Kn N) (g := K)] at this
  have hlim : Tendsto (fun N : ℕ => ε N * eLpNorm f 1 volume +
      (ENNReal.ofReal c * ε N + ENNReal.ofReal B * eLpNorm f 2 volume)) atTop
      (𝓝 (0 * eLpNorm f 1 volume + (ENNReal.ofReal c * 0 + ENNReal.ofReal B * eLpNorm f 2 volume))) := by
    have h0 := tendsto_eLpNorm_sub_truncate hK
    have h1 : eLpNorm f 1 volume ≠ ∞ := (memLp_one_iff_integrable.2 hf1).eLpNorm_lt_top.ne
    exact (ENNReal.Tendsto.mul_const h0 (Or.inr h1)).add
      ((ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds)
  simp only [zero_mul, mul_zero, zero_add] at hlim
  exact ge_of_tendsto' hlim hbound

section Real

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem ofReal_convolution (K f : E → ℝ) :
    (fun x => (((K ⋆[mul ℝ ℝ] f) x : ℝ) : ℂ)) =
      (fun x => (K x : ℂ)) ⋆[mul ℂ ℂ] (fun x => (f x : ℂ)) := by
  funext x
  simp only [convolution_def, mul_apply']
  rw [← integral_complex_ofReal]
  simp

/-- Real-valued form of `l2_multiplier_bound` (the `L²` Fourier transform of the complexified
kernel is bounded by `B`). -/
theorem l2_multiplier_bound_real {K f : E → ℝ} (hKm : AEStronglyMeasurable K volume)
    (hK : MemLp (fun x => (K x : ℂ)) 2 volume)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) {G : E → ℂ}
    (hG : G =ᵐ[volume] ⇑(𝓕 (hK.toLp (fun x => (K x : ℂ)) : Lp (α := E) ℂ 2 volume) :
      Lp (α := E) ℂ 2 volume))
    {B : ℝ} (hB : ∀ᵐ ξ, ‖G ξ‖ ≤ B) :
    eLpNorm (K ⋆[mul ℝ ℝ] f) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by
  have h := l2_multiplier_bound hK (f := fun x => (f x : ℂ))
    hf1.ofReal hf2.ofReal hG hB
  rw [← ofReal_convolution] at h
  have e1 : eLpNorm (fun x => (((K ⋆[mul ℝ ℝ] f) x : ℝ) : ℂ)) 2 volume =
      eLpNorm (K ⋆[mul ℝ ℝ] f) 2 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable (hKm.convolution _ hf2.aestronglyMeasurable))
      (hKm.convolution _ hf2.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by simp)
  have e2 : eLpNorm (fun x => ((f x : ℝ) : ℂ)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf2.aestronglyMeasurable)
      hf2.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by simp)
  rwa [e1, e2] at h

end Real

end TerminalFieldCoulomb.Banuelos
