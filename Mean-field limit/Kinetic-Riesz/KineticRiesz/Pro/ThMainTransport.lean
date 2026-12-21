module

public import KineticRiesz.Pro.ThMainLower
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

open KineticRiesz.LaneG KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneA.ThClassPathMeas

theorem energy_path (hs : 0 ≤ s) (hN : 0 < N) {Z : Config d N}
    (hZ : NoCollision Z) (t : Icc (0:ℝ) T) :
    NoCollision (particlePath (odeField s 1) T Z t) ∧
    particleEnergy s (particlePath (odeField s 1) T Z t) = particleEnergy s Z := by
  have hc : (0:ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨w, hw0, hw⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d N)
    (contDiffOn_pairField_riesz (1 / (N : ℝ)) s) (x₀ := Z) hZ (fun U _ => by
      obtain ⟨K, hK, hKU, hb⟩ := apriori_unif hs hc (groupEnergy s (1 / (N : ℝ)) Z)
        ‖Impl.LaneG.Failure.posPart Z‖ U
      exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol =>
        hb γ a b h1 h2 h3 h4 (by rw [h5]) (by rw [h5]) hsol⟩)
  have hw' : IsCFSolution (odeField s 1) T Z w :=
    ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
  obtain ⟨CK, -, hK⟩ := kernelBounds_rieszForce (d := d) hs
  have hp : particlePath (odeField s 1) T Z t = w t := particlePath_eq_of_isCFSolution
    (1 / (N : ℝ)) (contDiffOn_rieszForce s) hK hs hw' t
  rw [hp]
  refine ⟨(hw _).1, ?_⟩
  have he := groupEnergy_eq s (1 / (N:ℝ)) (γ := w) (a := 0) (b := T)
    (fun t ht => ⟨hw'.2.1 t ht, hw'.2.2 t ht⟩) t t.2
  rw [hw0] at he
  have henergy (X : Config d N) : particleEnergy s X =
      (N:ℝ)⁻¹ * groupEnergy s (1 / (N:ℝ)) X := by
    rw [group_pairs]
    unfold speedSum particleEnergy pairs
    field_simp
  rw [henergy, henergy, he]

omit [∀ N, IsProbabilityMeasure (P N)] in
theorem energy_tail {E : ℝ} (he : Tendsto (fun N => error s E (P N)) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun N => P N {Z | ε ≤ |particleEnergy s Z - E|}) atTop (𝓝 0) :=
  small_measure (F := fun _ Z => particleEnergy s Z - E)
    (fun _ => (measurable_particleEnergy s).sub_const _) he hε

theorem law_energy_eq (hs : 0 ≤ s) (t : Icc (0:ℝ) T)
    (hnc : ∀ N, ∀ᵐ Z ∂P N, NoCollision Z)
    (hm : ∀ N, AEMeasurable (fun Z => particlePath (odeField s 1) T Z t) (P N))
    {G : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (G N)]
    (hcont : ContiguousTo (fun N => lawAt (odeField s 1) T (P N) t) G)
    {E F : ℝ} (hE : Tendsto (fun N => error s E (P N)) atTop (𝓝 0))
    (hF : Tendsto (fun N => error s F (G N)) atTop (𝓝 0)) :
    E = F := by
  by_contra hne
  let ε := |E-F|/2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  let A := fun N => {Z : Config d N | ε ≤ |particleEnergy s Z - F|}
  have hA (N) : MeasurableSet (A N) :=
    measurableSet_le measurable_const ((measurable_particleEnergy s).sub_const _).abs
  have hsmall := (energy_tail hE hε).add (hcont A hA (energy_tail hF hε))
  rw [zero_add] at hsmall
  obtain ⟨N,hN,h⟩ := ((eventually_gt_atTop 0).and (hsmall.eventually_lt_const zero_lt_one)).exists
  change P N {Z | ε ≤ |particleEnergy s Z - E|} + lawAt (odeField s 1) T (P N) t (A N) < 1 at h
  rw [lawAt, Measure.map_apply_of_aemeasurable (hm N) (hA N)] at h
  apply h.not_ge
  refine le_trans ?_ (measure_union_le _ _)
  rw [← measure_univ (μ:=P N)]
  apply measure_mono_ae
  filter_upwards [hnc N] with Z hZ
  intro _
  by_cases h' : ε ≤ |particleEnergy s Z - E|
  · exact Or.inl h'
  refine Or.inr ?_
  change ε ≤ |particleEnergy s (particlePath (odeField s 1) T Z t) - F|
  rw [(energy_path hs hN hZ t).2]
  have hh := abs_sub_le E (particleEnergy s Z) F
  rw [abs_sub_comm E (particleEnergy s Z)] at hh
  unfold ε at *
  linarith

#print axioms law_energy_eq

