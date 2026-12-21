module

public import KineticRiesz.Impl.LaneC.PropGradientFineCov

/-!
# prop:gradient G7-L part 2 (generic, author E, reviewer C): a.e. Jacobian bounds and the dual L¹ estimate for `id + e`

For `A : E →L[ℝ] E` with `‖A‖ < 1`: `(1 - ‖A‖)^n ≤ |det (id + A)| ≤ (1 + ‖A‖)^n` (volume of the image of the unit ball), hence
`| |det (id + A)| - 1 | ≤ n 2^n ‖A‖`. For `φ = id + e`, `e` `ε`-Lipschitz with `ε` small, the a.e. Jacobian `J = |det Dφ|`
(Rademacher; route PRD-69) satisfies `|J - 1| ≤ n 2^n ‖De‖` a.e., and for integrable `p` and measurable `|Ψ| ≤ M`:
`|∫ p Ψ∘φ - ∫ p Ψ| ≤ M ∫ |p - J p∘φ|`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory MeasureTheory.Measure Set Metric Module Filter
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Volume bounds for `|det (id + A)|`, `‖A‖ < 1`. -/
theorem abs_det_id_add_bounds (A : E →L[ℝ] E) (ha : ‖A‖ < 1) :
    (1 - ‖A‖) ^ finrank ℝ E ≤ |(ContinuousLinearMap.id ℝ E + A).det| ∧
      |(ContinuousLinearMap.id ℝ E + A).det| ≤ (1 + ‖A‖) ^ finrank ℝ E := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + A with hT
  set a := ‖A‖ with ha_def
  have ha0 : 0 ≤ a := norm_nonneg _
  have hTx : ∀ x, ‖T x‖ ≤ (1 + a) * ‖x‖ := fun x => by
    simp only [hT, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply]
    calc ‖x + A x‖ ≤ ‖x‖ + ‖A x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + a * ‖x‖ := by gcongr; exact A.le_opNorm x
      _ = (1 + a) * ‖x‖ := by ring
  have hTx' : ∀ x, (1 - a) * ‖x‖ ≤ ‖T x‖ := fun x => by
    simp only [hT, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply]
    have h1 : ‖x‖ ≤ ‖x + A x‖ + ‖A x‖ := by
      calc ‖x‖ = ‖(x + A x) - A x‖ := by simp
        _ ≤ ‖x + A x‖ + ‖A x‖ := norm_sub_le _ _
    have h2 := A.le_opNorm x
    nlinarith
  have hm0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hmt : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hB : μ (closedBall (0 : E) 1) = μ (ball 0 1) := by
    rw [addHaar_closedBall μ 0 zero_le_one]; simp
  have himg := addHaar_image_continuousLinearMap μ T (closedBall 0 1)
  rw [hB] at himg
  have hdet : (T : E →L[ℝ] E).det = LinearMap.det (T : E →ₗ[ℝ] E) := rfl
  constructor
  · have hinj : Function.Injective (T : E →ₗ[ℝ] E) := by
      intro x y hxy
      have h := hTx' (x - y)
      have : T (x - y) = 0 := by
        rw [map_sub]; exact sub_eq_zero.2 hxy
      rw [this, norm_zero] at h
      have hpos : 0 < 1 - a := by linarith
      have : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have hsurj := LinearMap.injective_iff_surjective.1 hinj
    have hsub : closedBall (0 : E) (1 - a) ⊆ T '' closedBall 0 1 := by
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨x, ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hy ⊢
      have h := hTx' x
      have hpos : 0 < 1 - a := by linarith
      change ‖T x‖ ≤ 1 - a at hy
      nlinarith [norm_nonneg x]
    have hle := measure_mono (μ := μ) hsub
    rw [himg, addHaar_closedBall μ 0 (by linarith : (0 : ℝ) ≤ 1 - a)] at hle
    have := (ENNReal.mul_le_mul_iff_left hm0 hmt).1 hle
    rw [hdet]
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 this
  · have hsub : T '' closedBall (0 : E) 1 ⊆ closedBall 0 (1 + a) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      calc ‖T x‖ ≤ (1 + a) * ‖x‖ := hTx x
        _ ≤ (1 + a) * 1 := by gcongr
        _ = 1 + a := by ring
    have hle := measure_mono (μ := μ) hsub
    rw [himg, addHaar_closedBall μ 0 (by linarith : (0 : ℝ) ≤ 1 + a)] at hle
    have := (ENNReal.mul_le_mul_iff_left hm0 hmt).1 hle
    rw [hdet]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

theorem one_add_pow_sub_one_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (1 + a) ^ n - 1 ≤ n * 2 ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (1 + a) ^ n := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h3 : (1 + a) ^ (n + 1) - 1 = (1 + a) * ((1 + a) ^ n - 1) + a := by ring
    rw [h3]; push_cast
    have h4 : (1 + a) * ((1 + a) ^ n - 1) ≤ 2 * (n * 2 ^ n * a) := by
      have : (0 : ℝ) ≤ (1 + a) ^ n - 1 := by linarith
      nlinarith
    have h5 : a ≤ 2 ^ n * a := by nlinarith
    rw [pow_succ]
    nlinarith

theorem one_sub_one_sub_pow_le {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) :
    1 - (1 - a) ^ n ≤ n * a := by
  have h := one_add_mul_le_pow (a := -a) (by linarith) n
  have : (1 : ℝ) + -a = 1 - a := by ring
  rw [this] at h
  linarith

/-- The dimensional constant `n 2^n`, `n = finrank ℝ E`. -/
noncomputable def jacConst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  (finrank ℝ E : ℝ) * 2 ^ finrank ℝ E

omit [FiniteDimensional ℝ E] in
theorem jacConst_nonneg : 0 ≤ jacConst E := by unfold jacConst; positivity

/-- `| |det (id + A)| - 1 | ≤ n 2^n ‖A‖` for `‖A‖ < 1`. -/
theorem abs_abs_det_id_add_sub_one_le (A : E →L[ℝ] E) (ha : ‖A‖ < 1) :
    |(|(ContinuousLinearMap.id ℝ E + A).det| - 1)| ≤ jacConst E * ‖A‖ := by
  obtain ⟨hlo, hhi⟩ := abs_det_id_add_bounds A ha
  have ha0 : 0 ≤ ‖A‖ := norm_nonneg _
  have hu := one_add_pow_sub_one_le ha0 ha.le (finrank ℝ E)
  have hl := one_sub_one_sub_pow_le ha.le (finrank ℝ E)
  have h2 : (1 : ℝ) ≤ 2 ^ finrank ℝ E := one_le_pow₀ (by norm_num)
  have hn : (0 : ℝ) ≤ finrank ℝ E := by positivity
  have hl' : (finrank ℝ E : ℝ) * ‖A‖ ≤ jacConst E * ‖A‖ := by
    unfold jacConst
    have : (finrank ℝ E : ℝ) ≤ finrank ℝ E * 2 ^ finrank ℝ E := by nlinarith
    exact mul_le_mul_of_nonneg_right this ha0
  unfold jacConst at hl' ⊢
  rw [abs_le]; constructor <;> nlinarith

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A.e. Jacobian bound for `φ = id + e`, `e` `ε`-Lipschitz with `ε < 1`. -/
theorem ae_abs_jac_sub_one_le {e : E → E} {ε : ℝ≥0} (he : LipschitzWith ε e) (hε : ε < 1) :
    ∀ᵐ y ∂μ, |(|(fderiv ℝ (fun x => x + e x) y).det| - 1)| ≤ jacConst E * ‖fderiv ℝ e y‖ ∧
      ‖fderiv ℝ e y‖ ≤ ε := by
  filter_upwards [he.ae_differentiableAt (μ := μ)] with y hy
  have hle : ‖fderiv ℝ e y‖ ≤ ε := norm_fderiv_le_of_lipschitz ℝ he
  have hlt : ‖fderiv ℝ e y‖ < 1 := hle.trans_lt (by exact_mod_cast hε)
  have hD : fderiv ℝ (fun x => x + e x) y = ContinuousLinearMap.id ℝ E + fderiv ℝ e y :=
    ((hasFDerivAt_id y).add hy.hasFDerivAt).fderiv
  rw [hD]
  exact ⟨abs_abs_det_id_add_sub_one_le _ hlt, hle⟩

/-- Pointwise a.e. splitting of the dual integrand. -/
theorem ae_abs_sub_jac_mul_le {e : E → E} {ε : ℝ≥0} (he : LipschitzWith ε e) (hε : ε < 1) (p : E → ℝ) :
    ∀ᵐ y ∂μ, |p y - |(fderiv ℝ (fun x => x + e x) y).det| * p (y + e y)| ≤
      |p y - p (y + e y)| + jacConst E * ‖fderiv ℝ e y‖ * |p (y + e y)| := by
  filter_upwards [ae_abs_jac_sub_one_le μ he hε] with y hy
  set J := |(fderiv ℝ (fun x => x + e x) y).det|
  have h : p y - J * p (y + e y) = (p y - p (y + e y)) + (1 - J) * p (y + e y) := by ring
  rw [h]
  calc |(p y - p (y + e y)) + (1 - J) * p (y + e y)|
      ≤ |p y - p (y + e y)| + |(1 - J) * p (y + e y)| := abs_add_le _ _
    _ = |p y - p (y + e y)| + |J - 1| * |p (y + e y)| := by rw [abs_mul, abs_sub_comm 1 J]
    _ ≤ |p y - p (y + e y)| + jacConst E * ‖fderiv ℝ e y‖ * |p (y + e y)| := by
        gcongr; exact hy.1

/-- `p ∘ φ` is integrable for `p` integrable, `φ = id + e`, `e` Lipschitz-small. -/
theorem exists_eps_integrable_comp :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : E → E) (ε : ℝ≥0), LipschitzWith ε e → ε ≤ ε₀ →
      ∀ p : E → ℝ, Integrable p μ → Integrable (fun y => p (y + e y)) μ := by
  obtain ⟨ε₀, h0, h1, h⟩ := exists_eps_preimage μ (E := E)
  refine ⟨ε₀, h0, h1, fun e ε he hε p hp => ?_⟩
  have hφ : Measurable (fun x => x + e x) := (continuous_id.add he.continuous).measurable
  have hmap : Measure.map (fun x => x + e x) μ ≤ (2 : ℝ≥0∞) • μ := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply hφ hA, Measure.smul_apply, smul_eq_mul]
    exact (h e ε he hε A).1
  have hpm : Integrable p (Measure.map (fun x => x + e x) μ) :=
    (hp.smul_measure (by simp)).mono_measure hmap
  exact (integrable_map_measure hpm.aestronglyMeasurable hφ.aemeasurable).1 hpm

/-- Dual L¹ estimate (G7-L (L3)): `|∫ p Ψ∘φ - ∫ p Ψ| ≤ M ∫ |p - J p∘φ|`, `J = |det Dφ|` a.e. (Rademacher). -/
theorem exists_eps_dual :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : E → E) (ε : ℝ≥0), LipschitzWith ε e → ε ≤ ε₀ →
      ∀ (p Ψ : E → ℝ) (M : ℝ), Integrable p μ → Measurable Ψ → (∀ x, |Ψ x| ≤ M) →
        Integrable (fun y => p y - |(fderiv ℝ (fun x => x + e x) y).det| * p (y + e y)) μ ∧
        |∫ y, p y * Ψ (y + e y) ∂μ - ∫ x, p x * Ψ x ∂μ| ≤
          M * ∫ y, |p y - |(fderiv ℝ (fun x => x + e x) y).det| * p (y + e y)| ∂μ := by
  obtain ⟨ε₁, h01, h11, hcov⟩ := exists_eps_cov μ (E := E)
  obtain ⟨ε₂, h02, h12, hint⟩ := exists_eps_integrable_comp μ (E := E)
  refine ⟨min ε₁ ε₂, lt_min h01 h02, (min_le_left _ _).trans_lt h11,
    fun e ε he hε p Ψ M hp hΨ hM => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := hε.trans (min_le_right _ _)
  have hlt : ε < 1 := hε1.trans_lt h11
  set φ : E → E := fun x => x + e x with hφdef
  have hφc : Continuous φ := continuous_id.add he.continuous
  set J : E → ℝ := fun y => |(fderiv ℝ φ y).det| with hJdef
  have hJm : Measurable J :=
    continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ φ))
  have hJb : ∀ᵐ y ∂μ, ‖J y‖ ≤ 1 + jacConst E := by
    filter_upwards [ae_abs_jac_sub_one_le μ he hlt] with y hy
    have hc := jacConst_nonneg (E := E)
    have hJ1 : J y - 1 ≤ jacConst E * ‖fderiv ℝ e y‖ := (abs_le.1 hy.1).2
    have hJ0 : 0 ≤ J y := abs_nonneg _
    have hle1 : ‖fderiv ℝ e y‖ ≤ 1 := hy.2.trans (by exact_mod_cast hlt.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hJ0]
    nlinarith [norm_nonneg (fderiv ℝ e y)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hΨφ : AEStronglyMeasurable (fun y => Ψ (φ y)) μ :=
    (hΨ.comp hφc.measurable).aestronglyMeasurable
  have hΨφb : ∀ᵐ y ∂μ, ‖Ψ (φ y)‖ ≤ M := Eventually.of_forall fun y => hM _
  have hpφ : Integrable (fun y => p (φ y)) μ := hint e ε he hε2 p hp
  have hJp : Integrable (fun y => J y * p (φ y)) μ := hpφ.bdd_mul hJm.aestronglyMeasurable hJb
  have hD : Integrable (fun y => p y - J y * p (φ y)) μ := hp.sub hJp
  refine ⟨hD, ?_⟩
  have h1 : Integrable (fun y => p y * Ψ (φ y)) μ := hp.mul_bdd hΨφ hΨφb
  have h2 : Integrable (fun y => J y * p (φ y) * Ψ (φ y)) μ := hJp.mul_bdd hΨφ hΨφb
  have hc : ∫ x, p x * Ψ x ∂μ = ∫ y, J y * p (φ y) * Ψ (φ y) ∂μ := by
    rw [hcov e ε he hε1 (fun x => p x * Ψ x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hJdef, hφdef]; ring
  have hdiff : ∫ y, p y * Ψ (φ y) ∂μ - ∫ x, p x * Ψ x ∂μ =
      ∫ y, (p y - J y * p (φ y)) * Ψ (φ y) ∂μ := by
    rw [hc, ← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; ring
  change |∫ y, p y * Ψ (φ y) ∂μ - ∫ x, p x * Ψ x ∂μ| ≤ M * ∫ y, |p y - J y * p (φ y)| ∂μ
  rw [hdiff, ← integral_const_mul]
  calc |∫ y, (p y - J y * p (φ y)) * Ψ (φ y) ∂μ|
      ≤ ∫ y, |(p y - J y * p (φ y)) * Ψ (φ y)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |p y - J y * p (φ y)| ∂μ := by
        refine integral_mono (hD.mul_bdd hΨφ hΨφb).abs (hD.abs.const_mul M) fun y => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)

end KineticRiesz.Impl.LaneC.PropGradientAux
