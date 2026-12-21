module
public import KineticRiesz.Impl.LaneA.WeakIBP
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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

variable {f ψ : Z d → ℝ} {K : E d → E d} {C : ℝ}

def density (f : Z d → ℝ) := (volume : Measure (Z d)).withDensity (fun z => ENNReal.ofReal (f z))

def sourceTest (K : E d → E d) (f ψ : Z d → ℝ) (y : E d) := ∫ z, applied K f ψ y z

def dforce (ψ : Z d → ℝ) (U : E d → E d) (z : Z d) := derivV ψ z (U z.1)

theorem source_borel (h : WeightBudget K f C) (hψ : ContDiff ℝ 1 ψ) :
    Measurable (sourceTest K f ψ) :=
  (applied_meas h hψ).stronglyMeasurable.integral_prod_right'.measurable

theorem applied_product (h : WeightBudget K f C) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (ρ : Measure (E d)) [IsProbabilityMeasure ρ] :
    Integrable (Function.uncurry (applied K f ψ)) (ρ.prod volume) := by
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  have hm := (applied_meas h hψ).stronglyMeasurable
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun y => (applied_control h hψ hM y).1,
    (integrable_const (M*C)).mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (applied_control h hψ hM y).2

theorem dforce_eq {ρ : Measure (E d)} {U : E d → E d} (hU : ∀ᵐ x, represents K U ρ x) :
    (fun z => ∫ y, applied K f ψ y z ∂ρ) =ᵐ[volume] (fun z => f z * dforce ψ U z) := by
  have h : ∀ᵐ z : Z d, represents K U ρ z.1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hU
  filter_upwards [h] with z hz
  let L := (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ (E d) (E d))
  unfold applied dforce
  rw [integral_const_mul,hz.2]
  exact congrArg (fun c : ℝ => f z * c) (L.integral_comp_comm hz.1)

theorem source_pairing (h : WeightBudget K f C) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) {ρ : Measure (E d)} [IsProbabilityMeasure ρ]
    {U : E d → E d} (hU : ∀ᵐ x, represents K U ρ x) :
    Integrable (dforce ψ U) (density f) ∧
    (∫ z,dforce ψ U z ∂density f) = ∫ y,sourceTest K f ψ y ∂ρ := by
  have hi := applied_product h hψ hc ρ
  have he := dforce_eq (f := f) (ψ := ψ) hU
  have hm := h.data.continuous.measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂volume, ENNReal.ofReal (f z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  unfold density sourceTest
  rw [integrable_withDensity_iff_integrable_smul' hm ht,
    integral_withDensity_eq_integral_toReal_smul hm ht,integral_integral_swap hi]
  simp only [ENNReal.toReal_ofReal (h.nn _),smul_eq_mul]
  exact ⟨hi.integral_prod_right.congr he, integral_congr_ae he.symm⟩

theorem test_spatial {R : ℝ} (h : TestBound (ms (relativeLaw μ) t) (ms (relativeLaw ν) t) R)
    {φ : E d → ℝ} (hφ : Measurable φ) (hC : 0 ≤ C) (ha : ∀ x, |φ x| ≤ C) :
    |(∫ x,φ x ∂rho μ t) - ∫ x,φ x ∂rho ν t| ≤ 2 * C * R := by
  rw [← map_obs,← map_obs ν,integral_map (obs_cont _).measurable.aemeasurable
    hφ.aestronglyMeasurable,integral_map (obs_cont _).measurable.aemeasurable hφ.aestronglyMeasurable]
  have hm := hφ.comp (obs_cont t).measurable
  refine abs_le.mpr ⟨?_,h.borel hm hC (fun z => ha _)⟩
  have hn := h.borel hm.neg hC (fun z => by simp only [Pi.neg_apply,abs_neg];exact ha _)
  simp only [Pi.neg_apply, integral_neg,Function.comp_apply] at hn
  linarith

theorem force_difference (h : WeightBudget K f C) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hψ' : ∀ z,‖ψ z‖ ≤ 1)
    (hG : ∀ᵐ x, represents K (G t) (rho μ t) x) (hF : ∀ᵐ x, represents K (F t) (rho ν t) x)
    {R : ℝ} (hh : TestBound (ms (relativeLaw μ) t) (ms (relativeLaw ν) t) R) :
    Integrable (dforce ψ (G t)) (density f) ∧ Integrable (dforce ψ (F t)) (density f) ∧
    |(∫ z,dforce ψ (G t) z ∂density f) - ∫ z,dforce ψ (F t) z ∂density f| ≤ 2 * C * R := by
  obtain ⟨hi,he⟩ := source_pairing h hψ hc hG
  obtain ⟨hj,he'⟩ := source_pairing h hψ hc hF
  rw [he,he']
  exact ⟨hi,hj,test_spatial hh (source_borel h hψ) h.pos (applied_abs h hψ hc hψ')⟩

end KineticRiesz.Impl.LaneA.WeakEnvelope
