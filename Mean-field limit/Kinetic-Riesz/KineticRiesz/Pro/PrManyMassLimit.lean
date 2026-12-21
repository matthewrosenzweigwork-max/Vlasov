module
public import KineticRiesz.Pro.PrManyProcedure
public import KineticRiesz.Pro.PrManyMass

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {μ h : Phase d → ℝ} {c s θ : ℝ}

/-- Actual event used by Proc. It is expressed on the latent space so that
reference-law rare-event estimates can be transferred before the smooth weight. -/
def ProcedureRow.bad (v : ProcedureRow hq μ θ N side) (s : ℝ) :
    Set (Config d n × Config d N) :=
  {w | labelled hq v.e (latent v.e w) ∈ sepBad v.sep ∨
    1 < |(particleEnergy s (labelled hq v.e (latent v.e w))-vlasovEnergy s μ)*v.scale|}

theorem ProcedureRow.bad_measurable (v : ProcedureRow hq μ θ N side) (s : ℝ) :
    MeasurableSet (v.bad s) := by
  let F := labelled hq v.e ∘ latent v.e
  have hF := (labelled_measurable hq v.e).comp (latent_meas v.e)
  have hm := KineticRiesz.Impl.LaneG.Failure.measurable_particleEnergy (d := d) (N := N) s
  have h1 : MeasurableSet {w : Config d n × Config d N |
      labelled hq v.e (latent v.e w) ∈ sepBad v.sep} :=
    (sepBad_measurable v.sep).preimage hF
  have h2 : MeasurableSet {w : Config d n × Config d N |
      1 < |(particleEnergy s (labelled hq v.e (latent v.e w))-vlasovEnergy s μ)*v.scale|} :=
    measurableSet_lt measurable_const
      ((((hm.comp hF).sub measurable_const).mul_const v.scale).abs)
  unfold ProcedureRow.bad
  rw [Set.ofPred_or]
  exact h1.union h2

theorem retained_at_least (v : ProcedureRow hq μ θ N side)
    (hb : BumpWith q hq c h μ) {R : Measure (Config d n)}
    [IsProbabilityMeasure R] (η : ℝ) (hη : 0 ≤ η) :
    let a := (ENNReal.ofReal (1+(η+1/((N:ℝ)+1))))⁻¹
    let V := R.prod (configMeas v.f)
    a * (thinReps μ (trimScale n) R univ - V (v.bad s)) ≤ (v.good R s η) univ := by
  let a := (ENNReal.ofReal (1+(η+1/((N:ℝ)+1))))⁻¹
  let ν := configMeas v.f
  let V := R.prod ν
  let H := (thinReps μ (trimScale n) R).prod ν
  let X := latent (d := d) v.e
  let F := labelled hq v.e ∘ X
  let w := fun z => ENNReal.ofReal (energyWeight s v.sep (vlasovEnergy s μ) v.scale (F z))
  have hν : IsProbabilityMeasure ν := v.noise.2.2.2.1
  have hn0 : 0 < n := (v.e ⟨0,v.positiveN⟩).1.pos
  have hu : 0 < trimScale n := by
    unfold trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn0)) 2
  have hH : H ≤ V := Measure.prod_mono (thinReps_le hb hu R) le_rfl
  have hm : Measurable w :=
    ((energyWeight_smooth s (vlasovEnergy s μ) v.scale v.positiveSep).continuous.measurable.comp
      ((labelled_measurable hq v.e).comp (latent_meas v.e))).ennreal_ofReal
  have hw (z) : w z ≤ 1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (energyWeight_bounds s v.sep (vlasovEnergy s μ) v.scale _).2
  have he (z : Config d n × Config d N) (hz : z ∉ v.bad s) : w z = 1 := by
    unfold ProcedureRow.bad at hz
    simp only [Set.mem_setOf_eq,not_or,not_lt] at hz
    have hz' : ∀ b ∈ unorderedPairs N, 2*v.sep ≤ gapSquare (F z) b := by
      intro b hb
      exact le_of_not_gt (fun h => hz.1 ⟨b,hb,h⟩)
    dsimp only [w]
    rw [energyWeight_one v.positiveSep _ hz' hz.2,ENNReal.ofReal_one]
  have hHmass : H univ = thinReps μ (trimScale n) R univ := by
    dsimp only [H]
    rw [←univ_prod_univ,Measure.prod_prod,measure_univ (μ := ν),mul_one]
  have hgood : (v.good R s η) univ = a * H.withDensity w univ := by
    unfold ProcedureRow.good retainedData rawExperiment
    rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,lintegral_map _ (latent_meas v.e),withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    · rfl
    · exact (energyWeight_smooth s (vlasovEnergy s μ) v.scale v.positiveSep).continuous.measurable.ennreal_ofReal.comp
        (labelled_measurable hq v.e)
  have hcompl : H (v.bad s)ᶜ ≤ H.withDensity w univ := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    calc H (v.bad s)ᶜ = ∫⁻ z in (v.bad s)ᶜ, w z ∂H := by
           calc _ = ∫⁻ _z in (v.bad s)ᶜ, (1:ℝ≥0∞) ∂H := by simp [Measure.restrict_apply MeasurableSet.univ]
                _ = _ := setLIntegral_congr_fun (v.bad_measurable s).compl (fun z hz => (he z hz).symm)
         _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  rw [hgood,←hHmass]
  apply mul_le_mul' le_rfl
  refine le_trans ?_ hcompl
  rw [tsub_le_iff_right,←measure_add_measure_compl (μ := H) (v.bad_measurable s),add_comm (H (v.bad s))]
  exact add_le_add le_rfl (hH _)

theorem retained_mass_limit {nG : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    (v : (N : ℕ) → Option (ProcedureRow hq μ θ N (sd N)))
    (R : (N : ℕ) → Measure (Config d (nG N))) [∀ j, IsProbabilityMeasure (R j)]
    (η : ℕ → ℝ) (hη0 : ∀ j, 0 ≤ η j) (hη : Tendsto η atTop (𝓝 0))
    (A : (N : ℕ) → Measure (DataSp d q (nG N) (sd N)))
    (hA : ∀ j, A j univ ≤ 1)
    (hgood : ∀ᶠ j in atTop, ∃ V, v j = some V ∧ A j = V.good (R j) s (η j))
    (hb : BumpWith q hq c h μ)
    (hthin : Tendsto (fun j => thinReps μ (trimScale (nG j)) (R j) univ) atTop (𝓝 1))
    (hbad : Tendsto (fun j => match v j with
      | none => 0
      | some V => ((R j).prod (configMeas V.f)) (V.bad s)) atTop (𝓝 0)) :
    Tendsto (fun j => A j univ) atTop (𝓝 1) := by
  have ht : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop)))
  have ha := ((hη.add ht).const_add 1)
  rw [add_zero,add_zero] at ha
  have ha' := (ENNReal.continuous_ofReal.tendsto 1).comp ha
  rw [ENNReal.ofReal_one] at ha'
  have ha'' := ha'.inv
  simp only [inv_one] at ha''
  have hdiff := ENNReal.Tendsto.sub hthin hbad (Or.inl ENNReal.one_ne_top)
  simp only [tsub_zero] at hdiff
  have hl := ENNReal.Tendsto.mul ha'' (Or.inr ENNReal.one_ne_top) hdiff (Or.inl (by norm_num))
  simp only [one_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall hA)
  filter_upwards [hgood] with j hj
  obtain ⟨V,hV,hj⟩ := hj
  rw [hV,hj]
  exact retained_at_least V hb _ (hη0 j)

end KineticRiesz.Pro.PrMany
