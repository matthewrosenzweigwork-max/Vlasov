module

public import KineticRiesz.LaneG.Scaling
public import KineticRiesz.Frozen.LaneG.DensLaw
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.Shared.marg
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.densMeas
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# th:failure, node F17: the rescaling `D = (x,v) ↦ (a x, b v)` at the level of densities and laws

Consumer: the provider (source l.6806-6809, "Rescale by eq:scale with `T = 1`, taking
`f₀(x,v) = a^{-2d} f°(x/a, v/a)`"). A density pushed forward by a linear equivalence `L` is again a
density, `|det L|⁻¹ · q ∘ L⁻¹`; this keeps the `C_c^∞` probability property. The scaling commutes
with permutations (symmetry), with the marginal projections and with products.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
open scoped ENNReal

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The push-forward density `|det L|⁻¹ · q ∘ L⁻¹`. -/
@[expose] def pushDens (L : E ≃L[ℝ] E) (q : E → ℝ) (z : E) : ℝ :=
  |(LinearMap.det ((L : E →L[ℝ] E) : E →ₗ[ℝ] E))⁻¹| * q (L.symm z)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem det_ne_zero_of_equiv (L : E ≃L[ℝ] E) :
    LinearMap.det ((L : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 :=
  (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

theorem densLaw_pushDens (L : E ≃L[ℝ] E) {q : E → ℝ} (hqm : Measurable q) :
    densLaw (pushDens L q) = (densLaw q).map L := by
  ext A hA
  have hLm : Measurable L := L.continuous.measurable
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E))
    (det_ne_zero_of_equiv L)
  rw [Measure.map_apply hLm hA, densLaw, densLaw, withDensity_apply _ hA,
    withDensity_apply _ (hA.preimage hLm)]
  have h1 : ∫⁻ z in L ⁻¹' A, ENNReal.ofReal (q z) =
      ∫⁻ z in L ⁻¹' A, ENNReal.ofReal (q (L.symm (L z))) := by simp
  have hm2 : Measurable fun y => ENNReal.ofReal (q (L.symm y)) :=
    ENNReal.measurable_ofReal.comp (hqm.comp L.symm.continuous.measurable)
  rw [h1, ← setLIntegral_map hA hm2 hLm]
  have hco : (Measure.map (⇑L) volume : Measure E) =
      Measure.map (((L : E →L[ℝ] E) : E →ₗ[ℝ] E)) volume := rfl
  rw [hco, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hm2]
  simp only [pushDens]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _)]

theorem isCcProbDensity_pushDens (L : E ≃L[ℝ] E) {q : E → ℝ} (hq : IsCcProbDensity q) :
    IsCcProbDensity (pushDens L q) := by
  obtain ⟨hs, hc, h0, h1⟩ := hq
  have hqm : Measurable q := hs.continuous.measurable
  refine ⟨contDiff_const.mul (hs.comp L.symm.contDiff), ?_, fun z => mul_nonneg (abs_nonneg _) (h0 _),
    ?_⟩
  · exact (hc.comp_homeomorph L.symm.toHomeomorph).mul_left
  · have hp0 : ∀ z, 0 ≤ pushDens L q z := fun z => mul_nonneg (abs_nonneg _) (h0 _)
    have hpm : Measurable (pushDens L q) :=
      measurable_const.mul (hqm.comp L.symm.continuous.measurable)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp0)
      hpm.aestronglyMeasurable]
    have e1 : ∫⁻ z, ENNReal.ofReal (pushDens L q z) = densLaw (pushDens L q) univ := by
      rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [e1, densLaw_pushDens L hqm, Measure.map_apply L.continuous.measurable MeasurableSet.univ,
      preimage_univ, densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
        hqm.aestronglyMeasurable, h1]

end Generic

/-- The phase-space scaling `(x,v) ↦ (a x, b v)` as a continuous linear equivalence. -/
@[expose] def phaseScale (d : ℕ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : Phase d ≃L[ℝ] Phase d :=
  ContinuousLinearEquiv.equivOfInverse
    ((a • ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod (b • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)))
    ((a⁻¹ • ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
      (b⁻¹ • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)))
    (fun z => by simp [smul_smul, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb])
    (fun z => by simp [smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb])

/-- The configuration scaling `scaleMap a b` as a continuous linear equivalence. -/
@[expose] def configScale (d N : ℕ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Config d N ≃L[ℝ] Config d N :=
  ContinuousLinearEquiv.equivOfInverse (scaleCLM d N a b) (scaleCLM d N a⁻¹ b⁻¹)
    (fun Z => by rw [scaleCLM_apply, scaleCLM_apply]; exact scaleMap_scaleMap_inv ha hb Z)
    (fun Z => by
      rw [scaleCLM_apply, scaleCLM_apply]
      simpa using scaleMap_scaleMap_inv (inv_ne_zero ha) (inv_ne_zero hb) Z)

theorem configScale_apply {d N : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (Z : Config d N) :
    configScale d N ha hb Z = scaleMap a b Z := rfl

theorem phaseScale_apply {d : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (z : Phase d) :
    phaseScale d ha hb z = (a • z.1, b • z.2) := rfl

theorem scaleMap_eq_pi {d N : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (scaleMap (d := d) (N := N) a b) = fun Z i => phaseScale d ha hb (Z i) := rfl

theorem isSymmetric_map_scaleMap {d N : ℕ} {a b : ℝ} {μ : Measure (Config d N)} (hμ : IsSymmetric μ) :
    IsSymmetric (μ.map (scaleMap a b)) := by
  intro σ
  have hm := measurable_scaleMap (d := d) (N := N) a b
  have hp : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  rw [Measure.map_map hp hm]
  have : (fun Z : Config d N => Z ∘ σ) ∘ scaleMap a b = scaleMap a b ∘ fun Z => Z ∘ σ := rfl
  rw [this, ← Measure.map_map hm hp, hμ σ]

theorem marg_map_scaleMap {d : ℕ} (k n : ℕ) {a b : ℝ} (μ : Measure (Config d (k + n))) :
    marg k n (μ.map (scaleMap a b)) = (marg k n μ).map (scaleMap a b) := by
  have hm := measurable_scaleMap (d := d) (N := k + n) a b
  have hm' := measurable_scaleMap (d := d) (N := k) a b
  have hp : Measurable fun (Z : Config d (k + n)) (i : Fin k) => Z (Fin.castAdd n i) := by
    fun_prop
  unfold marg
  rw [Measure.map_map hp hm, Measure.map_map hm' hp]
  rfl

theorem prodLaw_map_scaleMap {d : ℕ} {f : Phase d → ℝ} (hfm : Measurable f)
    (N : ℕ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (prodLaw f N).map (scaleMap a b) = prodLaw (pushDens (phaseScale d ha hb) f) N := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hd : densMeas (pushDens (phaseScale d ha hb) f) = (densMeas f).map (phaseScale d ha hb) :=
    densLaw_pushDens (phaseScale d ha hb) hfm
  have : SigmaFinite ((densMeas f).map (phaseScale d ha hb)) := by
    rw [← hd]; unfold densMeas; infer_instance
  unfold prodLaw
  rw [scaleMap_eq_pi ha hb, Measure.pi_map_pi fun _ => (phaseScale d ha hb).continuous.aemeasurable,
    hd]

end KineticRiesz.Impl.LaneG.Failure
