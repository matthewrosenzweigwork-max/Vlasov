module
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.LaneE.InitFluct
public import KineticRiesz.Frozen.LaneE.FluctCov
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Integral.Pi

/-! Adapted from LaneE/CLT.lean 019aed10 for bounded continuous tests in the frozen covariance. -/
set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix RealInnerProductSpace

namespace KineticRiesz.Pro.Fluct

open KineticRiesz.Fluct

section Basic

variable {d : ℕ} {f₀ : Phase d → ℝ}

theorem densMeas_isProbabilityMeasure' (hf : IsProbDensity f₀) :
    IsProbabilityMeasure (densMeas f₀) := by
  constructor
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (Filter.Eventually.of_forall hf.1), hf.2.2,
    ENNReal.ofReal_one]

theorem prodLaw_isProbabilityMeasure' (hf : IsProbDensity f₀) (N : ℕ) :
    IsProbabilityMeasure (prodLaw f₀ N) := by
  have := densMeas_isProbabilityMeasure' hf
  unfold prodLaw
  infer_instance

theorem integral_densMeas (hf : IsProbDensity f₀) (u : Phase d → ℝ) :
    ∫ z, u z ∂(densMeas f₀) = ∫ z, u z * f₀ z := by
  rw [densMeas, integral_withDensity_eq_integral_toReal_smul₀
    hf.2.1.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hf.1 z), smul_eq_mul, mul_comm]

theorem integrable_densMeas_of_bound (hf : IsProbDensity f₀) {u : Phase d → ℝ} (hu : Continuous u)
    {C : ℝ} (hC : ∀ z, ‖u z‖ ≤ C) : Integrable u (densMeas f₀) :=
  haveI := densMeas_isProbabilityMeasure' hf
  Integrable.of_bound hu.aestronglyMeasurable C (Eventually.of_forall hC)

/-- `∫ (u - ⟨u⟩)(v - ⟨v⟩) f₀ = fluctCov f₀ u v` for bounded continuous `u, v`. -/
theorem integral_centered_mul (hf : IsProbDensity f₀) {u v : Phase d → ℝ} (hu : Continuous u)
    (hv : Continuous v) {Cu Cv : ℝ} (hCu : ∀ z, ‖u z‖ ≤ Cu) (hCv : ∀ z, ‖v z‖ ≤ Cv) :
    ∫ z, (u z - ∫ y, u y * f₀ y) * (v z - ∫ y, v y * f₀ y) ∂(densMeas f₀) = fluctCov f₀ u v := by
  have := densMeas_isProbabilityMeasure' hf
  set a := ∫ y, u y * f₀ y
  set b := ∫ y, v y * f₀ y
  have iu := integrable_densMeas_of_bound hf hu hCu
  have iv := integrable_densMeas_of_bound hf hv hCv
  have iuv : Integrable (fun z => u z * v z) (densMeas f₀) :=
    integrable_densMeas_of_bound hf (hu.mul hv) (C := Cu * Cv) fun z => by
      rw [norm_mul]; exact mul_le_mul (hCu z) (hCv z) (norm_nonneg _) ((norm_nonneg _).trans (hCu z))
  have e : ∀ z, (u z - a) * (v z - b) = u z * v z - b * u z - a * v z + a * b := fun z => by ring
  simp_rw [e]
  have i2 : Integrable (fun z => u z * v z - b * u z) (densMeas f₀) := iuv.sub (iu.const_mul b)
  have i1 : Integrable (fun z => u z * v z - b * u z - a * v z) (densMeas f₀) :=
    i2.sub (iv.const_mul a)
  have i3 : Integrable (fun z => b * u z) (densMeas f₀) := iu.const_mul b
  have i4 : Integrable (fun z => a * v z) (densMeas f₀) := iv.const_mul a
  rw [integral_add i1 (integrable_const _), integral_sub i2 i4, integral_sub iuv i3,
    integral_const_mul, integral_const_mul, integral_const, integral_densMeas hf,
    integral_densMeas hf u, integral_densMeas hf v]
  simp only [probReal_univ, one_smul, fluctCov]
  ring

end Basic

section Cov

variable {d : ℕ} {f₀ : Phase d → ℝ} {m : ℕ}

/-- Centered tests `g_k - ∫ g_k f₀`. -/
def centered (f₀ : Phase d → ℝ) (g : Fin m → Phase d → ℝ) (k : Fin m) (z : Phase d) : ℝ :=
  g k z - ∫ y, g k y * f₀ y

theorem centered_bound {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C)
    (k : Fin m) : ∃ C, ∀ z, ‖centered f₀ g k z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hgc k
  exact ⟨C + ‖∫ y, g k y * f₀ y‖, fun z => (norm_sub_le _ _).trans (by gcongr; exact hC z)⟩

theorem continuous_centered {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (k : Fin m) :
    Continuous (centered f₀ g k) :=
  (hg k).sub continuous_const

theorem integrable_centered_mul (hf : IsProbDensity f₀) {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C)
    (k l : Fin m) : Integrable (fun z => centered f₀ g k z * centered f₀ g l z) (densMeas f₀) := by
  obtain ⟨Ck, hCk⟩ := centered_bound (f₀ := f₀) hg hgc k
  obtain ⟨Cl, hCl⟩ := centered_bound (f₀ := f₀) hg hgc l
  refine integrable_densMeas_of_bound hf ((continuous_centered hg k).mul (continuous_centered hg l))
    (C := Ck * Cl) fun z => ?_
  rw [norm_mul]
  exact mul_le_mul (hCk z) (hCl z) (norm_nonneg _) ((norm_nonneg _).trans (hCk z))

/-- The quadratic form of the covariance matrix is the variance of `∑ x_k g_k`. -/
theorem quadForm_fluctCov (hf : IsProbDensity f₀) {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C)
    (x : Fin m → ℝ) :
    x ⬝ᵥ (Matrix.of fun k l => fluctCov f₀ (g k) (g l)) *ᵥ x =
      ∫ z, (∑ k, x k * centered f₀ g k z) ^ 2 ∂(densMeas f₀) := by
  have hcov : ∀ k l, ∫ z, centered f₀ g k z * centered f₀ g l z ∂(densMeas f₀) =
      fluctCov f₀ (g k) (g l) := fun k l => by
    obtain ⟨Ck, hCk⟩ := hgc k
    obtain ⟨Cl, hCl⟩ := hgc l
    exact integral_centered_mul hf (hg k) (hg l) hCk hCl
  have hint := integrable_centered_mul hf hg hgc
  calc x ⬝ᵥ (Matrix.of fun k l => fluctCov f₀ (g k) (g l)) *ᵥ x
      = ∑ k, ∑ l, x k * x l * fluctCov f₀ (g k) (g l) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ k, ∑ l, ∫ z, x k * x l * (centered f₀ g k z * centered f₀ g l z) ∂(densMeas f₀) := by
        simp_rw [integral_const_mul, hcov]
    _ = ∫ z, ∑ k, ∑ l, x k * x l * (centered f₀ g k z * centered f₀ g l z) ∂(densMeas f₀) := by
        rw [integral_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => (hint k l).const_mul _]
    _ = ∫ z, (∑ k, x k * centered f₀ g k z) ^ 2 ∂(densMeas f₀) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring

/-- The covariance matrix of the limit is positive semidefinite. -/
theorem fluctCov_posSemidef (hf : IsProbDensity f₀)
    (g : Fin m → Phase d → ℝ) (hg : ∀ k, Continuous (g k))
    (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C) :
    (Matrix.of fun k l => fluctCov f₀ (g k) (g l)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext k l
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, fluctCov]
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
    · ring
  · rw [star_trivial, quadForm_fluctCov hf hg hgc]
    exact integral_nonneg fun z => sq_nonneg _

end Cov

section CLT

open Complex

variable {d : ℕ} {f₀ : Phase d → ℝ} {m : ℕ}

/-- `h_t = ∑_k t_k (g_k - ∫ g_k f₀)`. -/
def linComb (f₀ : Phase d → ℝ) (g : Fin m → Phase d → ℝ) (t : EuclideanSpace ℝ (Fin m))
    (z : Phase d) : ℝ :=
  ∑ k, t k * centered f₀ g k z

theorem continuous_linComb {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (t : EuclideanSpace ℝ (Fin m)) :
    Continuous (linComb f₀ g t) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_centered hg k)

theorem continuous_initFluctVec {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (N : ℕ) :
    Continuous fun Z : Config d N => WithLp.toLp 2 fun k => initFluct f₀ N (g k) Z := by
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun k => ?_)
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    ((hg k).comp (continuous_apply i)).sub continuous_const)

theorem inner_initFluctVec (g : Fin m → Phase d → ℝ) (N : ℕ) (Z : Config d N)
    (t : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (WithLp.toLp 2 (fun k => initFluct f₀ N (g k) Z)) t =
      (Real.sqrt N)⁻¹ * ∑ i, linComb f₀ g t (Z i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, initFluct, linComb, centered,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem charFun_initFluctVec (hf : IsProbDensity f₀) {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (N : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    charFun ((prodLaw f₀ N).map fun Z => WithLp.toLp 2 fun k => initFluct f₀ N (g k) Z) t =
      charFun ((densMeas f₀).map (linComb f₀ g t)) (Real.sqrt N)⁻¹ ^ N := by
  have := densMeas_isProbabilityMeasure' hf
  have hX := continuous_initFluctVec (f₀ := f₀) hg N
  have hh := continuous_linComb (f₀ := f₀) hg t
  rw [charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  simp_rw [inner_initFluctVec]
  have e : ∀ Z : Config d N, exp (((Real.sqrt N)⁻¹ * ∑ i, linComb f₀ g t (Z i) : ℝ) * I) =
      ∏ i, exp (((Real.sqrt N)⁻¹ * linComb f₀ g t (Z i) : ℝ) * I) := fun Z => by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [e]
  unfold prodLaw
  rw [integral_fintype_prod_eq_prod (f := fun _ z => exp (((Real.sqrt N)⁻¹ * linComb f₀ g t z : ℝ) * I)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, charFun_apply_real,
    integral_map hh.aemeasurable (by fun_prop)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  push_cast
  ring_nf

theorem integral_linComb (hf : IsProbDensity f₀) {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C)
    (t : EuclideanSpace ℝ (Fin m)) : ∫ z, linComb f₀ g t z ∂(densMeas f₀) = 0 := by
  have := densMeas_isProbabilityMeasure' hf
  have hi : ∀ k, Integrable (centered f₀ g k) (densMeas f₀) := fun k => by
    obtain ⟨C, hC⟩ := centered_bound (f₀ := f₀) hg hgc k
    exact integrable_densMeas_of_bound hf (continuous_centered hg k) hC
  unfold linComb
  rw [integral_finsetSum _ fun k _ => (hi k).const_mul _]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨C, hC⟩ := hgc k
  rw [integral_const_mul]
  unfold centered
  rw [integral_sub (integrable_densMeas_of_bound hf (hg k) hC)
    (integrable_const _), integral_const, integral_densMeas hf]
  simp

theorem integral_linComb_sq (hf : IsProbDensity f₀) {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C)
    (t : EuclideanSpace ℝ (Fin m)) :
    ∫ z, linComb f₀ g t z ^ 2 ∂(densMeas f₀) =
      t.ofLp ⬝ᵥ (Matrix.of fun k l => fluctCov f₀ (g k) (g l)) *ᵥ t.ofLp := by
  rw [quadForm_fluctCov hf hg hgc]
  rfl

theorem tendsto_charFun_linComb_pow (hf : IsProbDensity f₀) {g : Fin m → Phase d → ℝ}
    (hg : ∀ k, Continuous (g k)) (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C)
    (t : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun N : ℕ => charFun ((densMeas f₀).map (linComb f₀ g t)) (Real.sqrt N)⁻¹ ^ N) atTop
      (𝓝 (exp (-((∫ z, linComb f₀ g t z ^ 2 ∂(densMeas f₀) : ℝ) : ℂ) / 2))) := by
  have := densMeas_isProbabilityMeasure' hf
  set h := linComb f₀ g t with hh_def
  have hh : Continuous h := continuous_linComb hg t
  set V := ∫ z, h z ^ 2 ∂(densMeas f₀) with hV
  have hV0 : 0 ≤ V := integral_nonneg fun z => sq_nonneg _
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖h z‖ ≤ C := by
    choose Ck hCk using fun k => centered_bound (f₀ := f₀) hg hgc k
    refine ⟨∑ k, ‖t k‖ * Ck k, fun z => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hCk k z) (norm_nonneg _)
  have hsq : Integrable (fun z => h z ^ 2) (densMeas f₀) :=
    integrable_densMeas_of_bound hf (hh.pow 2) (C := C ^ 2) fun z => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC z) 2
  rcases hV0.eq_or_lt with hV0 | hVpos
  · -- degenerate direction: `h = 0` a.e.
    have hae : h =ᵐ[densMeas f₀] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (h z)) hsq).1 hV0.symm
      filter_upwards [this] with z hz
      simpa using hz
    have h1 : ∀ s : ℝ, charFun ((densMeas f₀).map h) s = 1 := fun s => by
      rw [charFun_apply_real, integral_map hh.aemeasurable (by fun_prop)]
      rw [integral_congr_ae (g := fun _ => (1 : ℂ)) (by
        filter_upwards [hae] with z hz
        simp [hz])]
      simp
    simp_rw [h1, one_pow, ← hV0]
    simp
  · set σ := Real.sqrt V
    have hσ : σ ≠ 0 := (Real.sqrt_pos.2 hVpos).ne'
    have hσsq : σ ^ 2 = V := Real.sq_sqrt hV0
    have hY : AEMeasurable (fun z => σ⁻¹ * h z) (densMeas f₀) := (continuous_const.mul hh).aemeasurable
    have h0 : ∫ z, (fun z => σ⁻¹ * h z) z ∂(densMeas f₀) = 0 := by
      simp only [integral_const_mul, hh_def, integral_linComb hf hg hgc, mul_zero]
    have h1 : ∫ z, ((fun z => σ⁻¹ * h z) ^ 2) z ∂(densMeas f₀) = 1 := by
      simp only [Pi.pow_apply, mul_pow, integral_const_mul, ← hV, inv_pow, hσsq]
      exact inv_mul_cancel₀ hVpos.ne'
    have key := tendsto_charFun_inv_sqrt_mul_pow hY h0 h1 σ
    have e : ∀ n : ℕ, charFun ((densMeas f₀).map fun z => σ⁻¹ * h z) ((Real.sqrt n)⁻¹ * σ) =
        charFun ((densMeas f₀).map h) (Real.sqrt n)⁻¹ := fun n => by
      rw [charFun_map_mul_comp hh.aemeasurable]
      congr 1
      field_simp
    simp_rw [e] at key
    convert key using 3
    rw [← hσsq]
    push_cast
    ring

/-- Multivariate CLT for the initial fluctuations of i.i.d. data. -/
theorem initFluct_prodLaw_clt (hf : IsProbDensity f₀)
    (g : Fin m → Phase d → ℝ) (hg : ∀ k, Continuous (g k))
    (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C) :
    letI := fun N => prodLaw_isProbabilityMeasure' hf N
    TendstoInDistribution (fun N Z => WithLp.toLp 2 fun k => initFluct f₀ N (g k) Z) atTop id
      (fun N => prodLaw f₀ N) (multivariateGaussian 0 (Matrix.of fun k l => fluctCov f₀ (g k) (g l))) := by
  have hP : ∀ N, IsProbabilityMeasure (prodLaw f₀ N) := fun N => prodLaw_isProbabilityMeasure' hf N
  have hS := fluctCov_posSemidef hf g hg hgc
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N => (continuous_initFluctVec hg N).aemeasurable) aemeasurable_id fun t => ?_
  rw [Measure.map_id, charFun_multivariateGaussian hS]
  simp_rw [charFun_initFluctVec hf hg]
  convert tendsto_charFun_linComb_pow hf hg hgc t using 2
  rw [integral_linComb_sq hf hg hgc]
  simp [neg_div]

#print axioms initFluct_prodLaw_clt
#print axioms fluctCov_posSemidef
end CLT
end KineticRiesz.Pro.Fluct
