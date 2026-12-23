module

public import KineticRiesz.Frozen.LaneE.CenterSecond
public import KineticRiesz.Frozen.LaneE.VelPairFDeriv
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Impl.LaneC.LemPairDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
open KineticRiesz.Impl.LaneC.LemPairAux

variable {d : ℕ}

namespace CenterVel

theorem prob {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ) : IsProbabilityMeasure (densMeas ρ) := by
  constructor
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ.2.1 (Eventually.of_forall hρ.1), hρ.2.2,
      ENNReal.ofReal_one]

def slice (B : Phase d → Phase d → Pos d) (x v : Pos d × Pos d) : Pos d :=
  B (x.1,v.1) (x.2,v.2)

/-- Rademacher after regrouping the phase variables as position and velocity pairs. -/
theorem reg {B : Phase d → Phase d → Pos d} {L : ℝ≥0}
    (hB : LipschitzWith L (Function.uncurry B)) {μ : Measure (Phase d)} (hμ : μ ≪ volume) :
    Measurable (Function.uncurry (velPairFDeriv B)) ∧
    ∀ᵐ q ∂(μ.prod μ), DifferentiableAt ℝ (slice B (q.1.1, q.2.1)) (q.1.2,q.2.2) := by
  have hc : Continuous (Function.uncurry (slice B)) := by
    let R (q : (Pos d × Pos d) × (Pos d × Pos d)) := ((q.1.1,q.2.1),(q.1.2,q.2.2))
    have hr : Continuous R := by unfold R; fun_prop
    exact hB.continuous.comp hr
  have hL (x : Pos d × Pos d) : LipschitzWith L (slice B x) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    simpa only [slice, Function.uncurry, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
      hB.dist_le_mul ((x.1,v.1),(x.2,v.2)) ((x.1,w.1),(x.2,w.2))
  constructor
  · exact (measurable_fderiv_with_param ℝ hc).comp
      (measurePreserving_regroup (d := d)).measurable
  have : (volume : Measure (Pos d × Pos d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hS : MeasurableSet {p : (Pos d × Pos d) × (Pos d × Pos d) |
      DifferentiableAt ℝ (slice B p.1) p.2} := measurableSet_of_differentiableAt_with_param ℝ hc
  have h1 : ∀ᵐ p ∂((volume : Measure (Pos d × Pos d)).prod (volume : Measure (Pos d × Pos d))),
      p ∈ {p : (Pos d × Pos d) × (Pos d × Pos d) | DifferentiableAt ℝ (slice B p.1) p.2} :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 (Eventually.of_forall fun x =>
      KineticRiesz.Impl.LaneA.ForceC1.ae_differentiableAt_of_locallyLipschitz volume
        (hL x).locallyLipschitz)
  have h2 := measurePreserving_regroup.quasiMeasurePreserving.ae h1
  exact (hμ.prod hμ).ae_le h2

/-- The second velocity in the mean is integrated, so its increment is zero. -/
def P (d : ℕ) : Pos d × Pos d →L[ℝ] Pos d × Pos d :=
  (ContinuousLinearMap.fst ℝ _ _).prod 0

theorem norm_P (d : ℕ) : ‖P d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖(x.1, (0 : Pos d))‖ ≤ 1 * ‖x‖
  simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), one_mul]
  exact le_max_left _ _

abbrev D (d : ℕ) := Pos d × Pos d →L[ℝ] Pos d

theorem meas_comp_P {α : Type*} [MeasurableSpace α] {F : α → D d} (h : Measurable F) :
    Measurable (fun x => (F x).comp (P d)) := by
  have hc : Continuous (fun A : D d => A.comp (P d)) :=
    continuous_id.clm_comp continuous_const
  exact hc.measurable.comp h

def mean (μ : Measure (Phase d)) (F : Phase d × Phase d → D d) (q : Phase d × Phase d) :=
  ∫ y, (F (q.1,y)).comp (P d) ∂μ

theorem meas_mean {μ : Measure (Phase d)} [SFinite μ] {F : Phase d × Phase d → D d}
    (h : Measurable F) : Measurable (mean μ F) :=
  ((meas_comp_P h).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.comp measurable_fst

end CenterVel
end KineticRiesz.Pro.Fluct
