module
public import KineticRiesz.Pro.PrManyEntropyLimit

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.LaneG KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneG.Failure (symmLaw)
open scoped ENNReal NNReal

variable {d q N : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c s θ : ℝ}
  {nG : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem symmLaw_energy_error (P : Measure (Config d N)) (s E : ℝ) :
    KineticRiesz.Pro.ThMain.error s E (symmLaw P) =
      KineticRiesz.Pro.ThMain.error s E P := by
  unfold KineticRiesz.Pro.ThMain.error symmLaw
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_finsetSum_measure]
  have hF : Measurable (fun Z : Config d N => ENNReal.ofReal (|particleEnergy s Z-E|)) :=
    ((KineticRiesz.Impl.LaneG.Failure.measurable_particleEnergy s).sub measurable_const).abs.ennreal_ofReal
  simp_rw [lintegral_map hF (KineticRiesz.Impl.LaneG.Failure.measurable_comp_perm _),particleEnergy_relabel]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),one_mul]

theorem retained_physical_error {v : ProcedureRow hq μ θ N (sd N)}
    (hb : BumpWith q hq c h μ) {R : Measure (Config d (nG N))} [IsProbabilityMeasure R]
    {η : ℝ} (hη : 0 ≤ η) :
    KineticRiesz.Pro.ThMain.error s (vlasovEnergy s μ) (arrayLaw hq N (v.good R s η)) ≤
      ENNReal.ofReal (2/v.scale) := by
  let P := v.good R s η
  have hn0 : 0 < nG N := (v.e ⟨0,v.positiveN⟩).1.pos
  have hu : 0 < trimScale (nG N) := by
    unfold trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn0)) 2
  have hraw : IsProbabilityMeasure (v.raw R) := raw_experiment_prob v.e v.noise
  have hη' : 0 ≤ η+1/((N:ℝ)+1) := by positivity
  have hp : P ≤ v.raw R := retainedData_le v.e R v.noise hb hu hη'
  have hm : (P.map (labelled hq v.e)) univ ≤ 1 := by
    rw [Measure.map_apply (f := labelled hq v.e) (labelled_measurable hq v.e) MeasurableSet.univ,
      preimage_univ]
    exact (hp univ).trans_eq measure_univ
  rw [array_symm v.e,symmLaw_energy_error]
  apply cutoff_energy_error hm (div_nonneg zero_le_two v.positiveScale.le)
  let W := (rawExperiment v.e (thinReps μ (trimScale (nG N)) R) v.f).withDensity
    (fun ξ => ENNReal.ofReal (energyWeight s v.sep (vlasovEnergy s μ) v.scale (labelled hq v.e ξ)))
  have hv :
      ∀ᵐ Z ∂W.map (labelled hq v.e), |particleEnergy s Z-vlasovEnergy s μ| ≤ 2/v.scale :=
    (energy_retained_push v.e _ v.positiveSep v.positiveScale).mono (fun _ hz => hz.2.le)
  have hd : P.map (labelled hq v.e) ≤ W.map (labelled hq v.e) := by
    apply Measure.map_mono _ (labelled_measurable hq v.e)
    change (ENNReal.ofReal (1+(η+1/((N:ℝ)+1))))⁻¹ • W ≤ W
    refine Measure.le_iff'.2 fun A => ?_
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (ENNReal.inv_le_one.mpr
      (by rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal; linarith [hη']))
  exact ae_mono hd hv

theorem outputs_energy (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (hb : BumpWith q hq c h μ)
    (v : (N : ℕ) → Option (ProcedureRow hq μ θ N (sd N)))
    (R : (N : ℕ) → Measure (Config d (nG N))) [∀ N, IsProbabilityMeasure (R N)]
    (O : (N : ℕ) → ProcedureOutput hq μ θ N (sd N) (R N))
    (η : ℕ → ℝ) (hη : ∀ N, 0 ≤ η N)
    (hO : ∀ᶠ N in atTop, ∃ V, v N = some V ∧ (O N).P = V.good (R N) s (η N))
    (hL : Tendsto (fun N => match v N with | none => 1 | some V => V.scale) atTop atTop)
    (hmass : Tendsto (fun N => (O N).P univ) atTop (𝓝 1)) :
    EnergyCond s μ (fun N => configMeas (O N).Q) := by
  let a (N : ℕ) := ((O N).P univ).toReal
  let b (N : ℕ) := 1-a N
  let W (N : ℕ) := densMeas (O N).W
  let U (N : ℕ) := arrayLaw hq N (O N).P
  have ha (N) : ENNReal.ofReal (a N) = (O N).P univ :=
    ENNReal.ofReal_toReal (ne_top_of_lt (O N).mass)
  have hba (N) : ENNReal.ofReal (b N) = 1-(O N).P univ := by
    show ENNReal.ofReal (1-a N) = _
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,ENNReal.ofReal_one,ha]
  have hbp (N) : 0 < b N := by
    apply sub_pos.2
    exact ((ENNReal.toReal_lt_toReal (ne_top_of_lt (O N).mass) ENNReal.one_ne_top).2 (O N).mass).trans_eq
      ENNReal.toReal_one
  have ht := ((ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hmass).const_sub 1
  simp only [ENNReal.toReal_one,sub_self] at ht
  have hW (N) : IsProbabilityMeasure (W N) := restore_densMeas_isProb (O N).wprob
  have hfin := (KineticRiesz.Pro.ThMain.iid_energy hd hs0 hsd
    ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
    (bump_contDiff hb (n := 0)).continuous (bump_hasCompactSupport hb)).1
  have hdec := ((tendsto_inv_atTop_zero.comp hL).const_mul (2:ℝ))
  simp only [mul_zero] at hdec
  have hdec' := ENNReal.tendsto_ofReal hdec
  rw [ENNReal.ofReal_zero] at hdec'
  have hU : Tendsto (fun N => KineticRiesz.Pro.ThMain.error s (vlasovEnergy s μ) (U N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec'
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hO] with N hN
    obtain ⟨V,hV,hP⟩ := hN
    dsimp only [U]
    rw [hP]
    simp only [Function.comp_apply, hV]
    simpa only [div_eq_mul_inv] using retained_physical_error (v := V) hb (hη N)
  exact energy_of_retained_family hd hs0 hsd (bump_isRotationAdmissible hb s) hfin W hbp ht
    (fun N => by rw [hba]; exact (O N).restoreDom)
    (Eventually.of_forall fun N => by rw [hba]; exact (O N).restore) hU

theorem outputs_init (R : (N : ℕ) → Measure (Config d (nG N)))
    (O : (N : ℕ) → ProcedureOutput hq μ θ N (sd N) (R N))
    (hkl : ∀ k, 1 ≤ k →
      Tendsto (fun n => klDiv (marg k n (configMeas (O (k+n)).Q)) (prodLaw μ k)) atTop (𝓝 0)) :
    InitCond μ (fun N => configMeas (O N).Q) :=
  ⟨fun n => (O (1+n)).marginal (Nat.le_add_right 1 n),hkl⟩

end KineticRiesz.Pro.PrMany
