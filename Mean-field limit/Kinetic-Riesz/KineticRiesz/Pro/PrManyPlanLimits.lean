module
public import KineticRiesz.Pro.PrManyPlannedFamily

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

variable {d q : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c s θ : ℝ}
  {nG : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem actual_trim_limit (R : (N : ℕ) → Measure (Config d (nG N))) [∀ N, IsProbabilityMeasure (R N)]
    (hb : BumpWith q hq c h μ) (η b : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j)
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hηl : Tendsto η atTop (𝓝 0))
    (hA : ∀ N, AdmissibleInput μ (nG N) (η (nG N)) (b (nG N)) (R N)) :
    Tendsto (fun N => thinReps μ (trimScale (nG N)) (R N) univ) atTop (𝓝 1) := by
  let T := fun N => thinReps μ (trimScale (nG N)) (R N) univ
  let K := 2*volume.real (tsupport μ)
  have hN : Tendsto nG atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [hn.eventually_ge_atTop (j:ℝ)] with N hN
    exact_mod_cast hN
  have hT : ∀ᶠ N in atTop, T N ≤ 1 := by
    filter_upwards [hn.eventually_gt_atTop 0] with N hN
    have h0 : 0 < trimScale (nG N) := by unfold trimScale; positivity
    exact (thinReps_le hb h0 (R N) univ).trans_eq measure_univ
  have ht := ((tendsto_inv_atTop_zero.comp hn).const_mul K).mul
    ((hηl.comp hN).const_add 1)
  simp only [Function.comp_apply,mul_zero,add_zero,zero_mul] at ht
  have hTb : Tendsto (fun N => 1 - (T N).toReal) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [hT] with N hle
      exact sub_nonneg.2 (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle)
    · filter_upwards [hn.eventually_gt_atTop 0] with N hN
      have hn0 : 0 < nG N := by exact_mod_cast hN
      have h0 : 0 < trimScale (nG N) := by unfold trimScale; positivity
      have hl := thinReps_loss hb h0 (hη (nG N))
        (fun i => earlier_symm_dom (hA N).2.1 (hA N).2.2.2 i)
      have h := (phase_trim_nonneg_bounds _ hn0 hb).2.2
      rw [←Real.rpow_neg_one]
      refine hl.trans ?_
      have hz :
          (nG N:ℝ)*((1+η (nG N))*(K*(nG N:ℝ)^(-2:ℝ))) =
            (K*(nG N:ℝ)^(-1:ℝ))*(1+η (nG N)) := by
        have hn1 : (nG N:ℝ)*(nG N:ℝ)^(-2:ℝ) = (nG N:ℝ)^(-1:ℝ) := by
          rw [show (-1:ℝ) = 1 + -2 by norm_num, Real.rpow_add hN, Real.rpow_one]
        rw [← hn1]; ring
      rw [← hz]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
        (by have := hη (nG N); positivity)) (by positivity)
  have h1 := hTb.const_sub 1
  rw [sub_zero] at h1
  have ht' := (ENNReal.continuous_ofReal.tendsto 1).comp h1
  rw [ENNReal.ofReal_one] at ht'
  refine ht'.congr' ?_
  filter_upwards [hT] with N hN
  simp only [Function.comp_apply,sub_sub_cancel,ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hN)]
  rfl

theorem actual_bad_limit (plan : FamilyPlan hq μ θ s nG sd)
    (hb : BumpWith q hq c h μ) (R : (N : ℕ) → Measure (Config d (nG N))) [∀ N, IsProbabilityMeasure (R N)]
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hk : Tendsto (fun N => klDiv (R N) (prodLaw μ (nG N)) /
      ENNReal.ofReal (Real.log (nG N))) atTop (𝓝 0)) :
    Tendsto (fun N => match plan.row N with
      | none => 0
      | some V => ((R N).prod (configMeas V.f)) (V.bad s)) atTop (𝓝 0) := by
  let Q := fun N => prodLaw μ (nG N)
  let ν := fun N => match plan.row N with
    | none => prodLaw μ N
    | some V => configMeas V.f
  let B := fun N => match plan.row N with
    | none => ∅
    | some V => V.bad s
  have hμ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hQ (N) : IsProbabilityMeasure (Q N) := by unfold Q prodLaw; infer_instance
  have hν (N) : IsProbabilityMeasure (ν N) := by
    unfold ν
    cases h : plan.row N with
    | none => unfold prodLaw; infer_instance
    | some V => exact V.noise.2.2.2.1
  have hB (N) : MeasurableSet (B N) := by
    unfold B
    cases h : plan.row N with
    | none => exact MeasurableSet.empty
    | some V => exact V.bad_measurable s
  have hn' : Tendsto nG atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [hn.eventually_ge_atTop (j:ℝ)] with N hN
    exact_mod_cast hN
  have hl : Tendsto (fun N => ((R N).prod (ν N)) (B N)) atTop (𝓝 0) :=
    physical_rare_transfer R Q ν hn' hk hB plan.C_nonneg plan.γ_pos (by
      filter_upwards [plan.rare] with N hN
      unfold Q ν B
      cases h : plan.row N with
      | none => simp
      | some V => exact hN V h)
  refine hl.congr (fun N => ?_)
  unfold ν B
  cases h : plan.row N <;> simp

theorem actual_raw_has_class_data (hd : 2 ≤ d) (hq0 : 0 < q)
    (hb : BumpWith q hq c h μ) (plan : FamilyPlan hq μ θ s nG sd)
    (η b : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j)
    (R : (N : ℕ) → Measure (Config d (nG N))) [∀ N, IsProbabilityMeasure (R N)]
    (hA : ∀ N, AdmissibleInput μ (nG N) (η (nG N)) (b (nG N)) (R N))
    (hrow : ∀ᶠ N in atTop, ∃ V : ProcedureRow hq μ θ N (sd N), plan.row N = some V ∧
      (actualProc plan.row hb s η b hη N (R N)).P = V.good (R N) s (η (nG N))) :
    ∃ Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (sd N)),
      AdmData hq θ nG sd Ξ ∧
      (∀ᶠ N in atTop, (Ξ N).map Prod.fst = R N ∧
        (actualProc plan.row hb s η b hη N (R N)).P ≤ Ξ N ∧
        Nonempty (Fin N ≃ Vertex (sd N))) := by
  let A := fun N => match plan.row N with
    | none => 0
    | some V => V.raw (R N)
  have hA' : ∀ᶠ N in atTop, IsProbabilityMeasure (A N) ∧
      (∀ᵐ ξ ∂A N, Function.Injective (fun a => (arrayMap hq ξ a).1)) ∧
      ∀ᵐ ξ ∂A N, NoiseOK θ ξ.2.1 ξ.2.2 := by
    filter_upwards [hrow] with N hN
    obtain ⟨V,hV,_⟩ := hN
    obtain ⟨B,hB⟩ := raw_support_from_dom hb (fun i =>
      earlier_symm_dom (hA N).2.1 (hA N).2.2.2 i)
    dsimp only [A]
    rw [hV]
    have ht : 0 < jitScale (nG N) θ := by unfold jitScale; positivity
    exact ⟨raw_experiment_prob V.e V.noise,experiment_injective (by omega) V.e V.noise hB,
      arbitrary_experiment_noise V.e V.noise ht (by unfold jitScale; linarith)⟩
  obtain ⟨Ξ,hΞ,hΞ'⟩ := admissible_raw_extend (by omega : 1 ≤ d) hq0 hA'
  refine ⟨Ξ,hΞ,?_⟩
  filter_upwards [hΞ',hrow] with N h hN
  obtain ⟨V,hV,hO⟩ := hN
  rw [h]
  dsimp only [A]
  rw [hV,hO]
  have hn : 0 < nG N := (V.e ⟨0,V.positiveN⟩).1.pos
  have hu : 0 < trimScale (nG N) := by
    unfold trimScale; exact pow_pos (inv_pos.2 (by exact_mod_cast hn)) 2
  exact ⟨rawExperiment_reps V.e _ V.noise,retainedData_le V.e _ V.noise hb hu
    (by have := hη (nG N); positivity),⟨V.e⟩⟩

end KineticRiesz.Pro.PrMany
