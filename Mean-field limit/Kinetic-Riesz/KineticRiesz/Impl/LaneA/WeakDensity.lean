module
public import KineticRiesz.Impl.LaneA.WeakAdapter
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

theorem xdensity_bound {f : Z d → ℝ} (hm : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ x, (∫⁻ v, ENNReal.ofReal (f (x,v))) ≤ M) :
    ∃ v : E d → ℝ, Measurable v ∧ (∀ x,0 ≤ v x) ∧
      (density f).map Prod.fst = ofRho v ∧ (∀ x, v x ≤ M.toReal) := by
  let r := fun x => ∫⁻ v, ENNReal.ofReal (f (x,v))
  have mr : Measurable r := hm.ennreal_ofReal.lintegral_prod_right'
  refine ⟨fun x => (r x).toReal,mr.ennreal_toReal,fun _ => ENNReal.toReal_nonneg,?_,
    fun x => ENNReal.toReal_mono hM (hb x)⟩
  ext A hA
  unfold density ofRho
  rw [Measure.map_apply measurable_fst hA,withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA]
  have he (x) : ENNReal.ofReal (r x).toReal = r x :=
    ENNReal.ofReal_toReal ((hb x).trans_lt (lt_top_iff_ne_top.mpr hM)).ne
  simp only [he]
  rw [Measure.volume_eq_prod, show (Prod.fst ⁻¹' A : Set (Z d)) = A ×ˢ univ from by ext; simp,
    ← Measure.prod_restrict,Measure.restrict_univ]
  exact lintegral_prod _ hm.ennreal_ofReal.aemeasurable

theorem density_shear_bound (hd : 2 ≤ d) (hw : IsAdmissibleWeight w)
    {C : ℝ} (hreg : ∀ t ∈ Icc 0 T, Measurable (f t))
    (hwb : ∀ t ∈ Icc 0 T, ∀ z, f t z ≤ C * shearWeight w t z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 T,
      ∃ v : E d → ℝ, Measurable v ∧ (∀ x,0 ≤ v x) ∧
        (density (f t)).map Prod.fst = ofRho v ∧ (∀ x, v x ≤ D) := by
  obtain ⟨M,hM,hb⟩ := lintegral_shear_le hd hw
  refine ⟨(ENNReal.ofReal C * M).toReal,ENNReal.toReal_nonneg,?_⟩
  intro t ht
  apply xdensity_bound (hreg t ht) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)
  intro x
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal C)) (hb t x))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => (ENNReal.ofReal_le_ofReal (hwb t ht (x,v))).trans ?_
  exact le_of_eq (ENNReal.ofReal_mul' (hw.1 _).le)

end KineticRiesz.Impl.LaneA.WeakEnvelope
