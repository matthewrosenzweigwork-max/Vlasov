module
public import KineticRiesz.Ext.KRLaw.Sep
public import KineticRiesz.Impl.LaneC.FailIII.Lift
public import KineticRiesz.Ext.KRFinal.Active
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneC.FailIII

@[expose] def centerCut (δ : FailData d) (j : ℕ) : Set (Pos d × Pos d) :=
  {x | ‖x.1‖ ≤ radIn j δ.ρC ∧ ‖x.2‖ ≤ radIn j δ.ρP}

@[expose] def pairCut (δ : FailData d) (j : ℕ) : Set (ℝ × Pos d × Pos d × ℝ) :=
  {q | 0 < q.1 ∧ 1/((j:ℝ)+2) ≤ δ.π q.1 ∧
     ‖q.2.1‖ = 1 ∧ 1/((j:ℝ)+2) ≤ δ.g q.2.1 ∧
     ‖srcS d q.2.2.1‖ = 1 ∧ 1/((j:ℝ)+2) ≤ δ.g (srcS d q.2.2.1) ∧
     1/((j:ℝ)+2) ≤ δ.ϑ q.2.2.2}

@[expose] def shiftCut (j : ℕ) : Set ℝ :=
  {x | |x| ≤ 1/4 - 1/((j:ℝ)+8)}

@[expose] def core (δ : FailData d) (j : ℕ) : Set (Param d) :=
  centerCut δ (j-1) ×ˢ (pairCut δ j ×ˢ shiftCut j)

theorem centerCut_meas (δ : FailData d) (j : ℕ) :
    MeasurableSet (centerCut δ j) :=
  (measurableSet_le measurable_fst.norm measurable_const).inter
    (measurableSet_le measurable_snd.norm measurable_const)

theorem pairCut_meas (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    MeasurableSet (pairCut δ j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpair,_⟩ := hδ
  obtain ⟨hπ,_,_,_,_,hϑ,_,_,_,ε,hcap⟩ := hpair hd
  obtain ⟨_,_,_,hg,_⟩ := hcap
  have hm := hπ.continuous.measurable
  have hn := hϑ.continuous.measurable
  have hl := hg.continuous.measurable
  unfold pairCut
  simp only [Set.ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals first | apply measurableSet_le | apply measurableSet_lt | apply measurableSet_eq_fun
  all_goals fun_prop

theorem shiftCut_meas (j : ℕ) : MeasurableSet (shiftCut j) :=
  measurableSet_le measurable_id.abs measurable_const

theorem core_meas (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    MeasurableSet (core δ j) := (centerCut_meas _ _).prod ((pairCut_meas hd hδ _).prod (shiftCut_meas _))

theorem mass_full {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {S : ℕ → Set E} (hm : ∀ j, MeasurableSet (S j))
    (ha : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ S j) :
    Tendsto (fun j => μ (S j)) atTop (𝓝 1) := by
  rw [← measure_univ (μ := μ)]
  refine tendsto_measure_of_ae_tendsto_indicator atTop MeasurableSet.univ hm
    MeasurableSet.univ (measure_ne_top μ _) (Eventually.of_forall fun _ => subset_univ _) ?_
  filter_upwards [ha] with x hx
  simpa only [mem_univ,iff_true] using hx

theorem gap_zero (a : ℝ) :
    Tendsto (fun j : ℕ => 1/((j:ℝ)+a)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)

theorem pairCut_mass (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    Tendsto (fun j => pairParamLaw δ.π δ.ϑ δ.g (pairCut δ j)) atTop (𝓝 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpair,_⟩ := id hδ
  obtain ⟨_,e,f,_,_,hϑ,i,t,_,ε,hcap⟩ := hpair hd
  obtain ⟨_,_,_,_,k,_,l,_⟩ := hcap
  have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g e f i t k l
  have hm : ∀ᵐ x ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.ϑ x)),
      0 < δ.ϑ x := by
    apply (ae_withDensity_iff hϑ.continuous.measurable.ennreal_ofReal).2
    exact Eventually.of_forall fun x hx => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  have hn : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), 0 < δ.ϑ q.2.2.2 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae hm))
  apply mass_full (pairCut_meas hd hδ)
  filter_upwards [ae_pairParamLaw_good hd hδ, hn] with q hq hu
  obtain ⟨hp,hπ,hm1,hm2,hp1,hp2⟩ := hq
  filter_upwards [(gap_zero 2).eventually (ge_mem_nhds hπ),(gap_zero 2).eventually (ge_mem_nhds hm2),
    (gap_zero 2).eventually (ge_mem_nhds hp2),(gap_zero 2).eventually (ge_mem_nhds hu)]
    with j h1 h2 h3 h4 using ⟨hp,h1,hm1,h2,hp1,h3,h4⟩

theorem shiftCut_mass :
    Tendsto (fun j => shiftLaw (shiftCut j)) atTop (𝓝 1) := by
  have ha : ∀ᵐ x ∂shiftLaw, |x| < 1/4 := by
    unfold shiftLaw
    rw [ae_iff,Measure.smul_apply,smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← ae_iff]
    apply (ae_restrict_iff' measurableSet_Icc).2
    have ae_neq (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
      rw [ae_iff]
      simpa using (Real.volume_singleton (a := a))
    filter_upwards [ae_neq (-(1/4) : ℝ),ae_neq (1/4 : ℝ)] with x h1 h2 hx
    exact abs_lt.mpr ⟨lt_of_le_of_ne hx.1 h1.symm,lt_of_le_of_ne hx.2 h2⟩
  apply mass_full shiftCut_meas
  filter_upwards [ha] with x hx
  filter_upwards [(gap_zero 8).eventually (ge_mem_nhds (sub_pos.mpr hx))] with j hj
  exact le_sub_comm.mpr hj

end KineticRiesz.Pro.Round
