module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# th:failure (iii), node Fiii5 (part 5c, generic pieces): section integrals after the change of variables

Source l.6344-6356: "Thus we can change variables on the section. Rescaling the centers cancels from the
Jacobian ... On the selected compact sets `g(C,P)/g(C_*,P_*) = 1 + o(1)` by positivity."

* `map_restrict_conj_le`: a one-sided change of variables `(μ|_A).map F ≤ m μ` (Fiii3, scaled variables)
  passes to the conjugate `D ∘ F ∘ D⁻¹` on `D '' A` for any linear equivalence `D` ("rescaling the centers
  cancels from the Jacobian");
* `setLIntegral_le_of_map_le`: `∫_A f ≤ c m ∫ ψ` when `f ≤ c ψ ∘ Φ` on `A` and `(μ|_A).map Φ ≤ m ν`;
* `exists_ratio_le`: for uniformly continuous `g ≥ b > 0` on `K`, `g z ≤ (1+ε) g z'` for `z ∈ K`, `z'` near `z`.

Generic; author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- Rescaling cancels: the one-sided change of variables is invariant under linear conjugation. -/
theorem map_restrict_conj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (D : E ≃L[ℝ] E) {A : Set E} {F : E → E} {m : ℝ≥0∞} (hF : AEMeasurable F (μ.restrict A))
    (h : (μ.restrict A).map F ≤ m • μ) (hA : MeasurableSet A) :
    (μ.restrict (D '' A)).map (fun y => D (F (D.symm y))) ≤ m • μ := by
  have hDA : D '' A = D.symm ⁻¹' A := D.toEquiv.image_eq_preimage_symm A
  have hDm : Measurable D.symm := D.symm.continuous.measurable
  have hG : AEMeasurable (fun y => D (F (D.symm y))) (μ.restrict (D '' A)) := by
    have hq : Measure.QuasiMeasurePreserving D.symm (μ.restrict (D '' A)) (μ.restrict A) := by
      refine ⟨hDm, ?_⟩
      rw [hDA]
      have hmap : (μ.restrict (D.symm ⁻¹' A)).map D.symm = (μ.map D.symm).restrict A :=
        (Measure.restrict_map hDm hA).symm
      rw [hmap]
      have hdet : LinearMap.det ((D.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 :=
        (LinearEquiv.isUnit_det' D.symm.toLinearEquiv).ne_zero
      have := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
      rw [show (μ.map D.symm) = μ.map ((D.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) from rfl, this,
        Measure.restrict_smul]
      exact Measure.smul_absolutelyContinuous
    exact D.continuous.measurable.comp_aemeasurable (hF.comp_quasiMeasurePreserving hq)
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.map_apply_of_aemeasurable hG hS, Measure.restrict_apply' (hDA ▸ hDm hA),
    Measure.smul_apply, smul_eq_mul]
  have hset : (fun y => D (F (D.symm y))) ⁻¹' S ∩ D '' A = D '' (F ⁻¹' (D ⁻¹' S) ∩ A) := by
    ext y
    constructor
    · rintro ⟨hyS, x, hx, rfl⟩
      refine ⟨x, ⟨?_, hx⟩, rfl⟩
      simpa using hyS
    · rintro ⟨x, ⟨hxS, hx⟩, rfl⟩
      exact ⟨by simpa using hxS, x, hx, rfl⟩
  have hDS : MeasurableSet (D ⁻¹' S) := D.continuous.measurable hS
  have h1 := Measure.le_iff.1 h (D ⁻¹' S) hDS
  rw [Measure.map_apply_of_aemeasurable hF hDS, Measure.restrict_apply' hA, Measure.smul_apply,
    smul_eq_mul] at h1
  have himg : D ⁻¹' S = D.symm '' S := (D.symm.toEquiv.image_eq_preimage_symm S).symm
  rw [hset, Measure.addHaar_image_continuousLinearEquiv]
  calc ENNReal.ofReal |LinearMap.det (D : E →ₗ[ℝ] E)| * μ (F ⁻¹' (D ⁻¹' S) ∩ A)
      ≤ ENNReal.ofReal |LinearMap.det (D : E →ₗ[ℝ] E)| * (m * μ (D ⁻¹' S)) := by gcongr
    _ = m * (ENNReal.ofReal |LinearMap.det (D : E →ₗ[ℝ] E)| *
          ENNReal.ofReal |LinearMap.det (D.symm : E →ₗ[ℝ] E)|) * μ S := by
        rw [himg, Measure.addHaar_image_continuousLinearEquiv]; ring
    _ = m * μ S := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← LinearMap.det_comp,
          show (D : E →ₗ[ℝ] E).comp (D.symm : E →ₗ[ℝ] E) = LinearMap.id from by ext x; simp,
          LinearMap.det_id, abs_one, ENNReal.ofReal_one, mul_one]

/-- The section integral after the change of variables. -/
theorem setLIntegral_le_of_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {A : Set X} (hA : MeasurableSet A) {Φ : X → Y}
    (hΦ : AEMeasurable Φ (μ.restrict A)) {m : ℝ≥0∞} (hmap : (μ.restrict A).map Φ ≤ m • ν)
    {f : X → ℝ≥0∞} {ψ : Y → ℝ≥0∞} (hψ : Measurable ψ) {c : ℝ≥0∞}
    (hfψ : ∀ x ∈ A, f x ≤ c * ψ (Φ x)) :
    ∫⁻ x in A, f x ∂μ ≤ c * m * ∫⁻ y, ψ y ∂ν := by
  calc ∫⁻ x in A, f x ∂μ ≤ ∫⁻ x in A, c * ψ (Φ x) ∂μ := setLIntegral_mono' hA hfψ
    _ = c * ∫⁻ x, ψ (Φ x) ∂(μ.restrict A) :=
        lintegral_const_mul'' c (hψ.comp_aemeasurable hΦ)
    _ = c * ∫⁻ y, ψ y ∂((μ.restrict A).map Φ) := by
        rw [lintegral_map' hψ.aemeasurable hΦ]
    _ ≤ c * ∫⁻ y, ψ y ∂(m • ν) := by gcongr
    _ = c * m * ∫⁻ y, ψ y ∂ν := by rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]

/-- The density ratio on a set where the density is bounded below. -/
theorem exists_ratio_le {X : Type*} [PseudoMetricSpace X] {g : X → ℝ} (hgc : UniformContinuous g)
    {K : Set X} {b : ℝ} (hb : 0 < b) (hgK : ∀ z ∈ K, b ≤ g z) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, ∀ z', dist z z' < η → g z ≤ (1 + ε) * g z' := by
  have hε' : 0 < b * ε / (1 + ε) := by positivity
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1 hgc _ hε'
  refine ⟨η, hη, fun z hz z' hzz' => ?_⟩
  have h1 := hu hzz'
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := hgK z hz
  have h3 : b * ε / (1 + ε) * (1 + ε) = b * ε := by field_simp
  nlinarith [h1.1, h1.2]

end KineticRiesz.Impl.LaneC.FailIII
