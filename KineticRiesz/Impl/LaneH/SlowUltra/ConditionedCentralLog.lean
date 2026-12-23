module
public import KineticRiesz.Impl.LaneH.SlowUltra.IntegralDominated
public import KineticRiesz.Impl.LaneH.SlowUltra.ContinuumEntropy
public import KineticRiesz.Impl.LaneH.SlowUltra.StageJointLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ENNReal
variable {d N : ℕ}

theorem prob_cond_smul_eq_restrict {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {A : Set X} (hA : P A ≠ 0) : P A • ProbabilityTheory.cond P A = P.restrict A := by
  rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel hA (measure_ne_top _ _),one_smul]

theorem projected_cond_domination {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {A : Set X} (hA : P A ≠ 0)
    {F : X → Y} (hF : Measurable F) :
    P A • (ProbabilityTheory.cond P A).map F ≤ P.map F := by
  rw [← Measure.map_smul _ hF.aemeasurable,prob_cond_smul_eq_restrict P hA]
  exact Measure.map_mono Measure.restrict_le_self hF

theorem projected_cond_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {A : Set X} (hA : P A ≠ 0)
    {F : X → Y} (hF : Measurable F) {ψ : Y → ℝ} (hψm : Measurable ψ)
    (hI : Integrable ψ (P.map F)) :
    Integrable (fun x => ψ (F x)) (ProbabilityTheory.cond P A) := by
  have hII : Integrable (fun x => ψ (F x)) P := (integrable_map_measure (hψm.aestronglyMeasurable) hF.aemeasurable).1 hI
  unfold ProbabilityTheory.cond
  exact (hII.mono_measure Measure.restrict_le_self).smul_measure (ENNReal.inv_ne_top.2 hA)

theorem conditioned_central_log_tendsto {g : Phase d → ℝ} (hg : IsProbDensity g)
    (hgc : Continuous g) (hK : HasCompactSupport g)
    {G : (N : ℕ) → Set (Config d N)}
    (hCond : Tendsto (fun N => prodLaw g N (G N)) atTop (𝓝 1)) :
    Tendsto (fun N => if hn : 0 < N then
        ∫ Z, Real.log (g (Z ⟨0,hn⟩)) ∂ProbabilityTheory.cond (prodLaw g N) (G N) else 0)
      atTop (𝓝 (∫ z, Real.log (g z) ∂densMeas g)) := by
  have hP (N : ℕ) : IsProbabilityMeasure (prodLaw g N) := LaneE.prodLaw_isProbabilityMeasure hg N
  have hQ : IsProbabilityMeasure (densMeas g) := LaneE.densMeas_isProbabilityMeasure hg
  let U := fun N => if hn : 0 < N ∧ prodLaw g N (G N) ≠ 0 then
      (ProbabilityTheory.cond (prodLaw g N) (G N)).map (fun Z => Z ⟨0,hn.1⟩)
      else densMeas g
  have hU (N : ℕ) : IsProbabilityMeasure (U N) := by
    by_cases hn : 0 < N ∧ prodLaw g N (G N) ≠ 0
    · dsimp only [U]
      rw [dite_eq_left hn]
      have := ProbabilityTheory.cond_isProbabilityMeasure hn.2
      infer_instance
    · simpa only [U,dite_eq_right hn] using hQ
  let a := fun N => (prodLaw g N).real (G N)
  have ha : Tendsto a atTop (𝓝 1) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hCond
    change Tendsto a atTop (𝓝 ((1 : ℝ≥0∞).toReal)) at ht
    simpa only [ENNReal.toReal_one] using ht
  have hA : ∀ᶠ N in atTop, 0 < a N ∧ a N ≤ 1 ∧ ENNReal.ofReal (a N) • U N ≤ densMeas g := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hCond.eventually (eventually_gt_nhds (show (0:ℝ≥0∞) < 1 by simp))]
      with N hn hp
    have hnp : 0 < N ∧ prodLaw g N (G N) ≠ 0 := ⟨hn,hp.ne'⟩
    refine ⟨ENNReal.toReal_pos hp.ne' (measure_ne_top _ _),?_,?_⟩
    · rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans_eq measure_univ)
    · dsimp only [U,a]
      rw [dite_eq_left hnp,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← prodLaw_eval N ⟨0,hn⟩ hg]
      exact projected_cond_domination hp.ne' (measurable_pi_apply (⟨0,hn⟩:Fin N))
  have hE := integral_tendsto_of_domination hgc.measurable.log
    (compact_densMeas_log_integrable hgc hK hg.1) ha hA
  refine hE.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hCond.eventually (eventually_gt_nhds (show (0:ℝ≥0∞) < 1 by simp))]
    with N hn hp
  have hnp : 0 < N ∧ prodLaw g N (G N) ≠ 0 := ⟨hn,hp.ne'⟩
  simp only [U,dite_eq_left hn,dite_eq_left hnp]
  exact integral_map (measurable_pi_apply (⟨0,hn⟩:Fin N)).aemeasurable hgc.measurable.log.aestronglyMeasurable

end KineticRiesz.Impl.LaneH.SlowUltra
