module
public import KineticRiesz.Impl.LaneA.WeakDensity
public import KineticRiesz.Impl.LaneA.WeakWeighted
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

theorem real_strong (hd : 2 ≤ d) (hs : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (h : IsWeightedCharSol K w f₀ T f Φ)
    (hν : ∀ t ∈ Icc 0 T, ms ν t = density (f t)) :
    StrongData ν (fun t => vlasovForce K (f t)) K T := by
  have hm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hr.continuousOn
  have hfm (t) (ht : t ∈ Icc 0 T) := (h.regular t ht).1.continuous.measurable
  obtain ⟨C,hC⟩ := h.weighted
  obtain ⟨D,hD,hv⟩ := density_shear_bound hd hw hfm (fun t ht => (hC t ht).1)
  obtain ⟨B,hB⟩ := kernel_bound_of_ae_le (T := T) hd hr hk hs hw
    (fun t z => ENNReal.ofReal (C * shearWeight w t z)) C
    (fun _ _ => ae_of_all _ (fun _ => le_rfl))
  refine ⟨max (B : ℝ) D, le_max_of_le_right hD, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hu := mem_Icc_of_Ioo ht
  have hρ : rho ν t = (density (f t)).map Prod.fst :=
    congrArg (fun m => Measure.map Prod.fst m) (hν t hu)
  rw [hρ]
  obtain ⟨v,hvm,hv0,he,hvb⟩ := hv t hu
  refine ⟨⟨f t,?_,hν _ hu⟩,ae_of_all _ (force_represents hm (hfm t hu) (h.nonneg t hu)
    (h.force_integrable t hu)), v,hvm,hv0,he,fun x => (hvb x).trans (le_max_right _ _)⟩
  have hf := shear_budget hm hw (h.regular t hu).1 (h.nonneg t hu)
    (hC t hu).1 (hC t hu).2.1 (hB t hu)
  refine ⟨hf.reg,hf.data,hf.nn,le_max_of_le_right hD,?_⟩
  intro y
  obtain ⟨A,hi,ha,hu,hu'⟩ := hf.cost y
  exact ⟨A,hi,ha.trans (le_max_left _ _),hu,hu'⟩

theorem weighted_law (hd : 2 ≤ d) (hs : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hT : 0 < T) (h : IsWeightedCharSol K w f₀ T f Φ) (hu : ms μ 0 = density f₀) :
    ∃ ν : ℝ → ProbabilityMeasure (Z d), ms μ 0 = ms ν 0 ∧
      (∀ t ∈ Icc 0 T, ms ν t = density (f t)) ∧
      Distrib ν (kinetic (fun t => vlasovForce K (f t))) T := by
  let ν : ℝ → ProbabilityMeasure (Z d) := fun t =>
    (μ 0).map (Φ t)
  have hv : ∀ t ∈ Icc 0 T, ms ν t = (ms μ 0).map (Φ t) := fun _ _ => rfl
  obtain ⟨L,B,hl,hb⟩ := weightedCharSol_force_lip_bdd hd hr hk
    (by linarith [one_add_lt_of_eqRange hs]) hw h
  refine ⟨ν,?_,?_,traj_distrib hT hv h.flow_continuous h.flow_ode
    (fun t ht => (hl t ht).continuous.measurable) hb⟩
  · rw [hv 0 (left_mem_Icc.mpr hT.le),show Φ 0 = id from funext h.flow_zero,Measure.map_id]
  · intro t ht
    rw [hv _ ht,hu]
    exact h.pushforward _ ht

end KineticRiesz.Impl.LaneA.WeakEnvelope
