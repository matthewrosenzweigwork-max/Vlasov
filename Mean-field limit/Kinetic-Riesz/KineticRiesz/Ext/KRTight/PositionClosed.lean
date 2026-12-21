module
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace
public import KineticRiesz.Frozen.LaneE.StarDist
public import KineticRiesz.Frozen.LaneE.ClampT
public import KineticRiesz.LaneE.FlowCont
public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.Ext.KRTight.Permutation
public import Mathlib.MeasureTheory.Measure.Portmanteau

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d k m N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d}
  {f : ℝ → Phase d → ℝ} {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}


theorem continuous_position_primitive {T : ℝ} (t : Icc (0:ℝ) T) :
    Continuous (fun v : Lp (Pos d) 1 (volume.restrict (Icc (0:ℝ) T)) =>
      ∫ u in (0:ℝ)..t, (v : ℝ → Pos d) u) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let ν : Measure ℝ := volume.restrict (Ioc 0 t.val)
  have hν : ν ≤ μ := Measure.restrict_mono
    (show Ioc (0:ℝ) t.val ⊆ Icc 0 T from fun _ h => ⟨h.1.le,h.2.trans t.2.2⟩) le_rfl
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,intervalIntegral.integral_of_le t.2.1,
    intervalIntegral.integral_of_le t.2.1,
    ← integral_sub ((L1.integrable_coeFn x).mono_measure hν) ((L1.integrable_coeFn y).mono_measure hν)]
  have he : (∫ u, x u - y u ∂ν) = ∫ u, (x-y : Lp (Pos d) 1 μ) u ∂ν :=
    integral_congr_ae ((Lp.coeFn_sub x y).symm.filter_mono (ae_mono hν))
  change ‖∫ u, x u - y u ∂ν‖ ≤ ‖x - y‖
  rw [he,L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_measure hν (Eventually.of_forall fun _ => norm_nonneg _)
      (L1.integrable_coeFn (x-y)).norm)

theorem closed_tag_position {T : ℝ} :
    IsClosed {a : Fin k → TagSpace d T m | ∀ i (t : Icc (0:ℝ) T),
      (a i).1 t = ∫ u in (0:ℝ)..t, ((a i).2.1 : ℝ → Pos d) u} := by
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun t => isClosed_eq ?_ ?_
  · exact (continuous_eval_const _).comp (continuous_apply i).fst
  · exact (continuous_position_primitive _).comp (continuous_apply i).snd.fst

theorem ae_of_closed_limit {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {W : Type} [MeasurableSpace W]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure W} [IsProbabilityMeasure Q]
    {U : (n : ℕ) → Ω n → X} {V : W → X}
    (h : TendstoInDistribution U atTop V P Q) {S : Set X} (hc : IsClosed S)
    (hU : ∀ n z, U n z ∈ S) : ∀ᵐ w ∂Q, V w ∈ S := by
  have hO := hc.isOpen_compl
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hO
  change (Q.map V) Sᶜ ≤ liminf (fun N => ((P N).map (U N)) Sᶜ) atTop at hh
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hO.measurableSet] at hh
  refine ae_iff.mpr (nonpos_iff_eq_zero.mp (hh.trans
    (le_trans liminf_le_limsup (limsup_le_of_le (h := Eventually.of_forall fun n => ?_)))))
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hO.measurableSet]
  have he : (U n) ⁻¹' Sᶜ = ∅ := eq_empty_of_forall_notMem fun z hz => hz (hU n z)
  rw [he,measure_empty]

#print axioms closed_tag_position
#print axioms ae_of_closed_limit
end KineticRiesz.Pro.Fluct
