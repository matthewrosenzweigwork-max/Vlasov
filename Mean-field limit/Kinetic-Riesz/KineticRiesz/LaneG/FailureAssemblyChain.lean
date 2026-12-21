module

public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.LaneG.FailureScaleDyn

/-!
# th:failure, F20-main: the per-`N` chain (rescale, restore) for one sampled law `P₀`

For a coupling-`λ` law `P₀ = fc^{⊗N}.withDensity g` (bounded `g`, symmetric, probability) whose first
marginal is dominated, `(1-γ) P₀₁ ≤ fc`, the witness law of PRD-41 (option (a) of B's verdict) is
`R = restoreQ h1 f₀ ((1-γ) • D♯P₀) γ` with `f₀ = D♯ fc`, `D = phaseScale a a`. Here:
* `restored_shape`: `R = f₀^{⊗N}.withDensity gR`, `gR` bounded, probability, symmetric, marginals `f₀`;
* `kl_marg_chain`, `kl_full_chain`: KL of marginals / full law of `R` against `f₀^{⊗k}` in terms of
  KL of `P₀` against `fc^{⊗k}` (eq:correctentropy, F15b, with `D`-invariance of KL, F17a);
* `c9_chain`: `E_R[φ(x₁(1))] ≤ (1-γ) E_{P₀}[φ₀(x₁^λ(1))] + γ` for `φ = φ₀(a⁻¹ ·)`, `λ a^{s+2} = 1`.

Proof-internal helpers; unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF
open scoped ENNReal

variable {d : ℕ}

theorem margLE_self {N : ℕ} (μ : Measure (Config d N)) : margLE N le_rfl μ = μ := by
  unfold margLE
  exact Measure.map_id'

/-- `f₀ = D♯ fc` is a `C_c^∞` probability density. -/
theorem isCcProbDensity_f₀ {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) :
    IsCcProbDensity (pushDens (phaseScale d ha.ne' ha.ne') fc) := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact isCcProbDensity_pushDens (phaseScale d ha.ne' ha.ne') hfc

theorem restored_shape {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc)
    {N : ℕ} (h1 : 1 ≤ N) {P₀ : Measure (Config d N)} [IsProbabilityMeasure P₀]
    (hsym : IsSymmetric P₀) {g : Config d N → ℝ} (hgm : Measurable g) {C : ℝ}
    (hgC : ∀ Z, g Z ∈ Icc 0 C) (hP₀ : P₀ = (prodLaw fc N).withDensity fun Z => ENNReal.ofReal (g Z))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc) :
    ∃ gR : Config d N → ℝ, Measurable gR ∧ (∀ Z, gR Z ∈ Icc 0 ((1 - γ) * C + γ * γ⁻¹ ^ N)) ∧
      restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
          (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ =
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N).withDensity
          (fun Z => ENNReal.ofReal (gR Z)) ∧
      IsProbabilityMeasure ((prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N).withDensity
          (fun Z => ENNReal.ofReal (gR Z))) ∧
      IsSymmetric ((prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N).withDensity
          (fun Z => ENNReal.ofReal (gR Z))) ∧
      ∀ i, ((prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N).withDensity
          (fun Z => ENNReal.ofReal (gR Z))).map (fun Z => Z i) =
        densMeas (pushDens (phaseScale d ha.ne' ha.ne') fc) := by
  have hfm := hfc.1.continuous.measurable
  obtain ⟨hshape, hg'm, hg'C⟩ := shape_map_scale ha hfm hgm hgC
  have hP' : P₀.map (scaleMap a a) = (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N).withDensity
      (fun Z => ENNReal.ofReal (g (scaleMap a⁻¹ a⁻¹ Z))) := by rw [hP₀]; exact hshape
  have hf₀ := isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ ha hfc)
  have hpr : IsProbabilityMeasure (P₀.map (scaleMap a a)) :=
    inferInstance
  have := restoreQ_shape h1 hf₀ hg'm hg'C (by rw [← hP']; exact hpr)
    (by rw [← hP']; exact isSymmetric_map_scaleMap hsym) hγ0 hγ1
    (by rw [← hP']; exact hdom_map_scale ha hfm h1 P₀ _ hdom)
  rw [← hP'] at this
  exact this

/-- KL of a marginal of the witness law (eq:correctentropy after `D`). -/
theorem kl_marg_chain {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc)
    {N : ℕ} (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (k n : ℕ) (e : k + n = N) (hk : k ≤ N)
    (hKL : InformationTheory.klDiv (margLE k hk P₀) (prodLaw fc k) ≠ ⊤) :
    InformationTheory.klDiv (marg k n (e ▸ restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
        (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ))
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
      ENNReal.ofReal (1 - γ) * InformationTheory.klDiv (margLE k hk P₀) (prodLaw fc k) +
        ENNReal.ofReal (k * γ * Real.log (1 / γ)) ∧
    ENNReal.ofReal (1 - γ) * InformationTheory.klDiv (margLE k hk P₀) (prodLaw fc k) ≤
      InformationTheory.klDiv (marg k n (e ▸ restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
        (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ))
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) +
        ENNReal.ofReal (Real.binEntropy γ) := by
  subst e
  have hfm := hfc.1.continuous.measurable
  have hf := isProbDensity_of_isCcProbDensity hfc
  have hf₀ := isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ ha hfc)
  have hpr : IsProbabilityMeasure (P₀.map (scaleMap a a)) :=
    inferInstance
  have hm : margLE k hk P₀ = marg k n P₀ := margLE_add_eq_marg P₀
  rw [hm] at hKL ⊢
  rw [← klDiv_marg_map_scale ha hf hfm P₀] at hKL ⊢
  exact restore_marg_klDiv h1 hf₀ hγ0 hγ1 (hdom_map_scale ha hfm h1 P₀ _ hdom) hKL

/-- KL of the full witness law. -/
theorem kl_full_chain {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc)
    {N : ℕ} (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hKL : InformationTheory.klDiv P₀ (prodLaw fc N) ≠ ⊤) :
    InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
        (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
      ENNReal.ofReal (1 - γ) * InformationTheory.klDiv P₀ (prodLaw fc N) +
        ENNReal.ofReal (N * γ * Real.log (1 / γ)) ∧
    ENNReal.ofReal (1 - γ) * InformationTheory.klDiv P₀ (prodLaw fc N) ≤
      InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
        (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) +
        ENNReal.ofReal (Real.binEntropy γ) := by
  have h := kl_marg_chain ha hfc h1 P₀ hγ0 hγ1 hdom N 0 rfl le_rfl (by rwa [margLE_self])
  rw [margLE_self] at h
  have e : ∀ μ : Measure (Config d N), marg N 0 μ = μ := fun μ => by
    rw [← margLE_add_eq_marg]; exact margLE_self μ
  simpa only [e] using h

theorem noCollision_scaleMap {N : ℕ} {a : ℝ} (ha : a ≠ 0) {Z : Config d N} (hZ : NoCollision Z) :
    NoCollision (scaleMap a a Z) := fun i j hij h =>
  hZ i j hij (smul_right_injective (Pos d) ha h)

/-- C9 through the chain: `E_R[φ(x₁(1))] ≤ (1-γ) E_{P₀}[φ₀(x₁^λ(1))] + γ`, `φ = φ₀(a⁻¹ ·)`. -/
theorem c9_chain {s lam a : ℝ} (hs0 : 0 ≤ s) (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {f₀ : Phase d → ℝ} {N : ℕ} (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀]
    (hcoll : P₀ {Z | ¬ NoCollision Z} = 0)
    (hsurv : ∀ᵐ Z ∂P₀, SurvivesUniquelyOn (odeField s lam) 1 Z)
    (hmeas : AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) P₀)
    {φ₀ : Pos d → ℝ} (hφ₀c : Continuous φ₀) (hφ₀b : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    {γ : ℝ} (hγ1 : γ < 1)
    (hR : IsProbabilityMeasure (restoreQ h1 f₀ (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)) :
    ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z)
        ∂(restoreQ h1 f₀ (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) ≤
      ENNReal.ofReal (1 - γ) *
          ENNReal.ofReal (∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) ⟨0, h1⟩).1 ∂P₀) +
        ENNReal.ofReal γ := by
  set B := ENNReal.ofReal γ • Measure.pi (fun _ : Fin N =>
    restoreR h1 f₀ (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) with hB
  set A := ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a) with hA
  have hRe : restoreQ h1 f₀ A γ = A + B := rfl
  have hφc : Continuous fun x : Pos d => φ₀ (a⁻¹ • x) := hφ₀c.comp (continuous_const_smul _)
  have hφb : ∀ x : Pos d, 0 ≤ φ₀ (a⁻¹ • x) ∧ φ₀ (a⁻¹ • x) ≤ 1 := fun x => hφ₀b _
  have hnc : ∀ᵐ Z ∂P₀, NoCollision Z := by
    rw [ae_iff]; simpa using hcoll
  -- mass of the restoring part
  have hBuniv : B univ = ENNReal.ofReal γ := by
    have h := hR.measure_univ
    rw [hRe, Measure.add_apply] at h
    have hAu : A univ = ENNReal.ofReal (1 - γ) := by
      rw [hA, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [hAu, add_comm] at h
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - γ)]
    congr 1; ring
  have hBint : ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂B ≤
      ENNReal.ofReal γ := by
    calc _ ≤ ∫⁻ _, 1 ∂B := lintegral_mono fun Z =>
            ENNReal.ofReal_le_one.2 (c9Test_mem hφb _ Z).2
      _ = ENNReal.ofReal γ := by rw [lintegral_one, hBuniv]
  -- the sampled part
  have hc : Measurable (fun W : Config d N => φ₀ (W ⟨0, h1⟩).1) :=
    hφ₀c.measurable.comp ((measurable_pi_apply _).fst)
  have hint : Integrable (fun Z => φ₀ ((particlePath (odeField s lam) 1 Z timeOne) ⟨0, h1⟩).1) P₀ :=
    Integrable.of_bound (hc.comp_aemeasurable hmeas).aestronglyMeasurable 1
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ₀b _).1]; exact (hφ₀b _).2)
  have hAint : ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂A =
      ENNReal.ofReal (1 - γ) *
        ENNReal.ofReal (∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) ⟨0, h1⟩).1 ∂P₀) := by
    rw [hA, lintegral_smul_measure, lintegral_map (measurable_c9Test hs0 hφc _).ennreal_ofReal
      (measurable_scaleMap a a), ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun Z => (hφ₀b _).1), smul_eq_mul]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hsurv, hnc] with Z hZs hZc
    rw [c9Test_eq _ _ (noCollision_scaleMap ha.ne' hZc), (survivesUniquelyOn_scale ha hrel hZs).2 timeOne]
    simp [scaleMap, smul_smul, inv_mul_cancel₀ ha.ne']
  rw [hRe, lintegral_add_measure, hAint]
  exact add_le_add_right hBint _

end KineticRiesz.Impl.LaneG.Failure
