module

public import KineticRiesz.Ext.KRField.Fidi
public import KineticRiesz.Ext.KRFluct.Dirac
public import KineticRiesz.Frozen.LaneE.EmpFluct
public import KineticRiesz.Frozen.LaneE.ConfigFluct
public import KineticRiesz.Frozen.LaneE.InitFluct
public import KineticRiesz.Frozen.LaneE.RealTest
public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff

/-! The actual fixed-time and path-space variables of line 3211. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open TemperedDistribution KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {q : ℝ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

def test (q : ℝ) (φ : 𝓢(PhaseE d, ℂ)) : Hq d q →L[ℂ] ℂ where
  toFun u := (u : 𝓢'(PhaseE d, ℂ)) φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_toDistr_apply d q φ

theorem test_point (hq : (d:ℝ) < q) (φ : 𝓢(PhaseE d, ℂ)) (x : PhaseE d) :
    test q φ (point hq x) = φ x := by
  change ((point hq x : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = _
  rw [point_distr, delta_apply]

def atom (hq : (d:ℝ) < q) (x : Phase d) := point hq (toE d x)

theorem atom_cont (hq : (d:ℝ) < q) : Continuous (atom hq) :=
  (continuous_point hq).comp (toE d).continuous

theorem norm_atom (hq : (d:ℝ) < q) (x : Phase d) :
    ‖atom hq x‖ = ‖atom hq 0‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [atom, norm_point_eq]

theorem integrable_atom (hq : (d:ℝ) < q) (μ : Measure (Phase d)) [IsFiniteMeasure μ] :
    Integrable (atom hq) μ :=
  Integrable.of_bound (atom_cont hq).aestronglyMeasurable ‖atom hq 0‖
    (Eventually.of_forall fun x => (norm_atom hq x).le)

def mean (hq : (d:ℝ) < q) (g : Phase d → ℝ) := ∫ x, atom hq x ∂densMeas g

theorem test_mean (hq : (d:ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (t : Icc (0:ℝ) T)
    (φ : 𝓢(PhaseE d, ℂ)) :
    test q φ (mean hq (f t)) = ∫ y, φ (toE d y) * (f t y : ℂ) := by
  have : IsProbabilityMeasure (densMeas (f t)) :=
    KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol t.2
  rw [mean, ← (test q φ).integral_comp_comm (integrable_atom hq (densMeas (f t))), densMeas,
    integral_withDensity_eq_integral_toReal_smul (f := fun y => ENNReal.ofReal (f t y))
      (ENNReal.measurable_ofReal.comp (hsol.regular t t.2).1.continuous.measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hsol.nonneg t t.2 y), atom, test_point, Complex.real_smul, mul_comm]

theorem mean_cont (hq : (d:ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    Continuous fun t : Icc (0:ℝ) T => mean hq (f t) := by
  have : IsProbabilityMeasure (densMeas f₀) := by
    constructor
    rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.1.2.1 (Eventually.of_forall hf.1.1),
      hf.1.2.2, ENNReal.ofReal_one]
  have he (t : Icc (0:ℝ) T) :
      mean hq (f t) = ∫ x, atom hq (Φ t x) ∂densMeas f₀ := by
    rw [mean, densMeas, ← hsol.pushforward t t.2,
      integral_map (hsol.flow_continuous t t.2).measurable.aemeasurable
        (atom_cont hq).aestronglyMeasurable]
    rfl
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖atom hq 0‖)
    (Eventually.of_forall fun u =>
      ((atom_cont hq).comp (hsol.flow_continuous u u.2)).aestronglyMeasurable)
    (Eventually.of_forall fun u => Eventually.of_forall fun x => (norm_atom hq (Φ u x)).le)
    (integrable_const _) (Eventually.of_forall fun x => ?_)
  exact ((atom_cont hq).comp ((continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (fun v => Φ v x) (Icc (0:ℝ) T) from fun v hv =>
      (hsol.flow_ode x v hv).continuousWithinAt)))).tendsto t

def eta (hq : (d:ℝ) < q) (f : ℝ → Phase d → ℝ) (N : ℕ) (t : Icc (0:ℝ) T)
    (Z : Config d N) : Hq d q :=
  ((Real.sqrt N)⁻¹ : ℂ) • ∑ i, (atom hq (Z i) - mean hq (f t))

theorem eta_cont (hq : (d:ℝ) < q) (f : ℝ → Phase d → ℝ) (N : ℕ) (t : Icc (0:ℝ) T) :
    Continuous (eta hq f N t) := by
  unfold eta
  have he : Continuous fun Z : Config d N => ∑ i, (atom hq (Z i) - mean hq (f t)) :=
    continuous_finsetSum _ fun i _ => ((atom_cont hq).comp (continuous_apply i)).sub continuous_const
  exact he.const_smul ((Real.sqrt N)⁻¹ : ℂ)

theorem eta_distr (hq : (d:ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (N : ℕ) (t : Icc (0:ℝ) T) (Z : Config d N) (φ : 𝓢(PhaseE d, ℂ)) :
    ((eta hq f N t Z : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = configFluct f N t Z φ := by
  change test q φ (eta hq f N t Z) = _
  simp only [eta, configFluct, map_smul, map_sum, map_sub, test_mean hq hf hsol,
    atom, test_point, smul_eq_mul]


def zeta (hq : (d : ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (N : ℕ) (Z : Config d N) :
    C(Icc (0:ℝ) T, Hq d q) where
  toFun t := open Classical in
    if SurvivesUniquelyOn (newtonField K) T Z then
      eta hq f N t (particlePath (newtonField K) T Z t) else 0
  continuous_toFun := by
    classical
    by_cases hz : SurvivesUniquelyOn (newtonField K) T Z
    · simp only [ite_eq_left hz, particlePath, dite_eq_left hz, eta]
      have hc := continuousOn_iff_continuous_domRestrict.mp
        (IsCFSolution.continuousOn hz.choose_spec.1)
      have he : Continuous fun t : Icc (0:ℝ) T => ∑ i, (atom hq (hz.choose t i) - mean hq (f t)) :=
        continuous_finsetSum _ fun i _ => ((atom_cont hq).comp ((continuous_apply i).comp hc)).sub
          (mean_cont hq hf hsol)
      exact he.const_smul ((Real.sqrt N)⁻¹ : ℂ)
    · simp only [ite_eq_right hz]
      exact continuous_const

theorem zeta_distr (hq : (d : ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (N : ℕ) (Z : Config d N)
    (t : Icc (0:ℝ) T) (φ : 𝓢(PhaseE d, ℂ)) :
    ((zeta hq hf hsol N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ := by
  classical
  by_cases hz : SurvivesUniquelyOn (newtonField K) T Z
  · simpa only [zeta, ContinuousMap.coe_mk, empFluct, ite_eq_left hz, configFluct] using
      eta_distr hq hf hsol N t (particlePath (newtonField K) T Z t) φ
  · simp only [zeta, ContinuousMap.coe_mk, empFluct, ite_eq_right hz]
    rfl

theorem zeta_measurable (hq : (d : ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s) (N : ℕ) :
    Measurable (zeta hq hf hsol N) := by
  classical
  obtain ⟨hS,hP⟩ := measurable_particlePath (N := N) ((N:ℝ)-1)⁻¹ hK2 hKb hs T.2
  letI : MeasurableSpace (Hq d q) := borel _
  letI : BorelSpace (Hq d q) := ⟨rfl⟩
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have hu : MeasurableSet {Z : Config d N | SurvivesUniquelyOn (newtonField K) T Z} := by
    simp_rw [newtonField, survivesUniquelyOn_iff _ hK2 hKb hs]
    exact hS
  exact Measurable.ite hu ((eta_cont hq f N t).measurable.comp (hP t)) measurable_const

#print axioms eta_distr
#print axioms zeta_distr
#print axioms zeta_measurable
end KineticRiesz.Pro.Fluct
