module
public import KineticRiesz.Pro.PrManyConditionalTail
public import KineticRiesz.Pro.PrManyGoodSelected
public import KineticRiesz.Pro.PrManyLabelEntropy
public import KineticRiesz.Pro.PrManyRepeated
public import KineticRiesz.Pro.PrManyLifespan

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {μ h : Phase d → ℝ} {c s θ : ℝ}

/-- Geometric choices depend on the size and bump, never on the input law. -/
structure ProcedureRow (hq : 2*q ≤ d) (μ : Phase d → ℝ) (θ : ℝ) (N : ℕ)
    (sd : Fin n → Fin q → ℕ) where
  e : Fin N ≃ Vertex sd
  f : Config d N → ℝ
  sep : ℝ
  scale : ℝ
  positiveSide : ∀ i l, 0 < sd i l
  positiveN : 0 < N
  positiveSep : 0 < sep
  positiveScale : 0 < scale
  noise : GoodNoise e (jitScale n θ) f
  margin : ∀ z v, ‖v‖ ≤ 2*jitScale n θ → |μ z - μ (z+v)| ≤ trimScale n / 2

def ProcedureRow.raw (v : ProcedureRow hq μ θ N side) (R : Measure (Config d n)) :=
  rawExperiment v.e R v.f

def ProcedureRow.good (v : ProcedureRow hq μ θ N side) (R : Measure (Config d n)) (s η : ℝ) :=
  retainedData (hq := hq) v.e R v.f μ (trimScale n) s v.sep (vlasovEnergy s μ) v.scale
    (η+1/((N:ℝ)+1))

structure ProcedureOutput (hq : 2*q ≤ d) (μ : Phase d → ℝ) (θ : ℝ) (N : ℕ)
    (side : Fin n → Fin q → ℕ) (R : Measure (Config d n)) where
  Q : Config d N → ℝ
  P : Measure (DataSp d q n side)
  W : Phase d → ℝ
  nice : KineticRiesz.Pro.ThMain.niceQ Q
  mass : P univ < 1
  contains : arrayLaw hq N P ≤ configMeas Q
  noise : ∀ᵐ ξ ∂P, NoiseOK θ ξ.2.1 ξ.2.2
  reps : P.map Prod.fst ≤ R
  marginal : ∀ hn : 1 ≤ N, margLE 1 hn (configMeas Q) = prodLaw μ 1
  wprob : IsProbDensity W
  restore : configMeas Q = arrayLaw hq N P + (1-P univ) • prodLaw W N
  restoreDom : (1-P univ) • densMeas W ≤ densMeas μ

/-- The identity lift is the exact procedure for early sizes or inputs whose
retained mass vanishes. Empty retained data make the universal clauses literal. -/
def productOutput (hb : BumpWith q hq c h μ) (R : Measure (Config d n)) :
    ProcedureOutput hq μ θ N side R := by
  have hp : IsProbDensity μ := ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hs := bump_contDiff hb (n := (⊤ : ℕ∞))
  have hc := bump_hasCompactSupport hb
  have hpp : IsProbabilityMeasure (densMeas μ) := restore_densMeas_isProb hp
  have hscc := isCcProbDensity_prodDens hp hs hc N
  have hπ : configMeas (prodDensity (N := N) μ) = prodLaw μ N :=
    (KineticRiesz.Impl.LaneE.Criterion.prodLaw_eq_withDensity hp N).symm
  have hzero : arrayLaw hq N (0 : Measure (DataSp d q n side)) = 0 := by
    simp [arrayLaw]
  refine ⟨prodDensity μ,0,μ,⟨hscc.2.2.1,?_,?_,hscc.1,hscc.2.1⟩,
    by simp,by simp [hzero,Measure.zero_le],by simp,by simp [Measure.zero_le],fun hn => ?_,hp,by simp [hzero,hπ],by simp⟩
  · rw [hπ]; unfold prodLaw; infer_instance
  · rw [hπ]; exact KineticRiesz.Pro.ThMain.prod_symm N hp
  · rw [hπ]; exact restore_margLE_pi (densMeas μ) hn

theorem choose_row_output (v : ProcedureRow hq μ θ N side)
    (hb : BumpWith q hq c h μ)
    {R : Measure (Config d n)} [IsProbabilityMeasure R] (hR : IsSymmetric R)
    {η : ℝ} (hη : 0 ≤ η)
    (h0 : ∀ hn : 1 ≤ n, R.map (fun z => z ⟨0,hn⟩) ≤ ENNReal.ofReal (1+η) • densMeas μ)
    (ha : 0 < (v.good R s η) univ) :
    ∃ O : ProcedureOutput hq μ θ N side R, O.P = v.good R s η := by
  let u := trimScale n
  let P := v.good R s η
  let η' := η+1/((N:ℝ)+1)
  have hn0 : 0 < n := (v.e ⟨0,v.positiveN⟩).1.pos
  have hu : 0 < u := by
    unfold u trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn0)) 2
  have ht : 0 < jitScale n θ := by unfold jitScale; positivity
  have hη' : 0 < η' := add_pos_of_nonneg_of_pos hη (by positivity)
  have hnoise : 2*jitScale n θ ≤ Real.exp (-(n:ℝ)^θ) := by unfold jitScale; linarith
  have hthin : IsFiniteMeasure (thinReps μ u R) :=
    isFiniteMeasure_of_le R (thinReps_le hb hu R)
  have hνp : IsProbabilityMeasure (v.raw R) := raw_experiment_prob v.e v.noise
  have hP : P ≤ v.raw R := retainedData_le v.e R v.noise hb hu hη'.le
  have hwt : (ENNReal.ofReal (1+η'))⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one,←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hfp : IsProbabilityMeasure (configMeas v.f) := v.noise.2.2.2.1
  have hPm : P univ < 1 := by
    calc
      _ ≤ (ENNReal.ofReal (1+η'))⁻¹ * (rawExperiment v.e R v.f univ) := by
        unfold P ProcedureRow.good retainedData
        rw [Measure.smul_apply,smul_eq_mul]
        apply mul_le_mul' le_rfl
        refine le_trans ?_ (Measure.map_mono (Measure.prod_mono (thinReps_le hb hu R) le_rfl)
          (latent_meas v.e) univ)
        rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
        exact (lintegral_mono (fun ξ => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (energyWeight_bounds s v.sep (vlasovEnergy s μ) v.scale _).2)).trans_eq
            lintegral_one
      _ < _ := by change _ * v.raw R univ < _; simpa only [measure_univ,mul_one] using hwt
  obtain ⟨A,hAs,hAc,hA0,hA⟩ := retainedData_smooth (hq := hq) (R := R) (s := s) (E := vlasovEnergy s μ)
    (L := v.scale) v.e v.noise hb hu v.positiveSep hη'.le
  have hM (j : Fin N) :
      ((P.map (labelled hq v.e)).map (fun Z => Z j)) ≤ densMeas μ :=
    retainedData_vertex_le v.e v.noise v.positiveSide hb hu hη'.le ht v.margin j
      ((earlier_symm_dom hR h0 (v.e j).1).trans
        (IsOrderedSMul.smul_le_smul (ENNReal.ofReal_le_ofReal (by dsimp [η']; linarith [(by positivity :
          0 ≤ (1:ℝ)/((N:ℝ)+1))])) le_rfl))
  have hfirst : (arrayLaw hq N P).map (fun Z => Z ⟨0,v.positiveN⟩) ≤ densMeas μ := by
    rw [array_symm v.e]
    exact symmLaw_vertex_le _ _ hM
  obtain ⟨Q,W,hQ,hW,hmar,hQE,hWE⟩ := restore_of_retained v.e
    (bump_isRotationAdmissible hb s) (bump_contDiff hb) (bump_hasCompactSupport hb)
    v.positiveN ha hPm hA hAs hAc hA0 hfirst
  refine ⟨⟨Q,P,W,hQ,hPm,?_,?_,?_,hmar,hW,hQE,hWE⟩,rfl⟩
  · rw [hQE]; exact Measure.le_add_right le_rfl
  · exact retainedData_noise v.e v.noise hb hu hη'.le ht hnoise
  · exact (Measure.map_mono hP measurable_fst).trans_eq (rawExperiment_reps v.e R v.noise)

end KineticRiesz.Pro.PrMany
