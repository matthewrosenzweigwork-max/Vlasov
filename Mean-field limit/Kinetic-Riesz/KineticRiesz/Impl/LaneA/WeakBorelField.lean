module
public import KineticRiesz.Impl.LaneA.WeakBudget
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.ProjIcc
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

theorem measure_meas {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℝ → ProbabilityMeasure X} (hμ : Continuous μ) :
    Measurable (fun t => (μ t : Measure X)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen ?_
  intro S hS
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_le_liminf]
  exact fun t => ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (hμ.tendsto t) hS

theorem time_integral {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : X → Measure Y} [∀ x, IsProbabilityMeasure (μ x)] (hμ : Measurable μ)
    {F : X → Y → W} (hF : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable (fun x => ∫ y, F x y ∂μ x) := by
  let κ : Kernel X Y := ⟨μ,hμ⟩
  have : IsMarkovKernel κ := ⟨fun x => (inferInstance : IsProbabilityMeasure (μ x))⟩
  exact StronglyMeasurable.integral_kernel_prod_right (κ := κ) (f := F) hF

def borelForce (K : E d → E d) (μ : ℝ → ProbabilityMeasure (Z d)) (t : ℝ) (x : E d) :=
  ∫ y,K (x-y) ∂((μ t : Measure (Z d)).map Prod.fst)

theorem borelForce_meas {K : E d → E d} {μ : ℝ → ProbabilityMeasure (Z d)}
    (hk : Measurable K) (hm : Continuous μ) :
    Measurable (Function.uncurry (borelForce K μ)) := by
  let m := fun z : ℝ × E d => (μ z.1 : Measure (Z d)).map Prod.fst
  have h : Measurable m := (Measure.measurable_map _ measurable_fst).comp
    ((measure_meas hm).comp measurable_fst)
  have : ∀ z, IsProbabilityMeasure (m z) := fun _ => by unfold m; infer_instance
  exact (time_integral h (F := fun z y => K (z.2-y))
    (hk.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).stronglyMeasurable).measurable


def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def ballLaw (d n : ℕ) : Measure (E d) :=
  let S := ball (0 : E d) (step n)
  (volume S)⁻¹ • volume.restrict S

instance ballLaw_prob (d n : ℕ) : IsProbabilityMeasure (ballLaw d n) where
  measure_univ := by
    have hp : 0 < step n := by unfold step; positivity
    simp only [ballLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ hp).ne' measure_ball_lt_top.ne

def mean (F : ℝ → E d → E d) (t : ℝ) (x : E d) :=
  limUnder atTop (fun n : ℕ => ∫ y, F t (x-y) ∂ballLaw d n)

theorem mean_meas {F : ℝ → E d → E d} (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (mean F)) := by
  let f := fun n : ℕ => fun z : ℝ × E d => ∫ y,F z.1 (z.2-y) ∂ballLaw d n
  have hf (n : ℕ) : StronglyMeasurable (f n) := by
    have hr : Measurable (fun z : (ℝ × E d) × E d => F z.1.1 (z.1.2-z.2)) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact hr.stronglyMeasurable.integral_prod_right' (ν := ballLaw d n)
  exact (StronglyMeasurable.limUnder (l := atTop) hf).measurable

theorem mean_computes {F : ℝ → E d → E d} {G : E d → E d} {t : ℝ} {a : ℝ}
    (hg : ∀ x, ‖G x‖ ≤ a) (hL : LipschitzWith a.toNNReal G) (he : F t =ᵐ[volume] G) :
    mean F t = G := by
  funext x
  have ha := (norm_nonneg (G x)).trans (hg x)
  have hh (n : ℕ) : dist (∫ y, F t (x-y) ∂ballLaw d n) (G x) ≤ a * step n := by
    have hh' : (fun y => F t (x-y)) =ᵐ[ballLaw d n] (fun y => G (x-y)) :=
      Measure.ae_smul_measure (ae_restrict_of_ae ((Measure.measurePreserving_sub_left
        (volume : Measure (E d)) x).quasiMeasurePreserving.ae he)) _
    have hi : Integrable (fun y => G (x-y)) (ballLaw d n) := (integrable_const a).mono'
      ((hL.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun _ => hg _)
    have hc : (∫ _ : E d, G x ∂ballLaw d n) = G x := by simp
    rw [integral_congr_ae hh',dist_eq_norm_sub,← hc,← integral_sub hi (integrable_const _)]
    have hsmall : ∀ᵐ y ∂ballLaw d n, ‖G (x-y)-G x‖ ≤ a * step n := by
      apply Measure.ae_smul_measure _ _
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have h := hL.dist_le_mul (x-y) x
      rw [Real.coe_toNNReal a ha,dist_eq_norm_sub,dist_eq_norm_sub,sub_right_comm,sub_self,
        zero_sub,norm_neg] at h
      have hy' : ‖y‖ ≤ step n := by simpa using (show dist y 0 < step n from hy).le
      exact h.trans (mul_le_mul_of_nonneg_left hy' ha)
    simpa using norm_integral_le_of_norm_le_const hsmall
  have hlim : Tendsto (fun n => a * step n) atTop (𝓝 0) := by
    simpa [step] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
  exact (tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hh hlim)).limUnder_eq

def rho (μ : ℝ → ProbabilityMeasure (Z d)) (t : ℝ) :=
  (μ t : Measure (Z d)).map Prod.fst

instance rho_prob (μ : ℝ → ProbabilityMeasure (Z d)) (t : ℝ) : IsProbabilityMeasure (rho μ t) := by
  unfold rho; infer_instance

theorem force_version {μ ν : ℝ → ProbabilityMeasure (Z d)} {K : E d → E d}
    {G : ℝ → E d → E d} (hT : 0 ≤ T) (hm : ContinuousOn μ (Icc 0 T)) (hk : Measurable K)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x, represents K (G t) (rho μ t) x)
    (hcase : (∀ᵐ t ∂volume.restrict (Ioo 0 T), rho μ t ≪ volume ∧ rho ν t ≪ volume) ∨
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ a : ℝ, (∀ x, ‖G t x‖ ≤ a) ∧ LipschitzWith a.toNNReal (G t))) :
    ∃ F : ℝ → E d → E d, Measurable (Function.uncurry F) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[rho μ t] G t ∧ F t =ᵐ[rho ν t] G t := by
  let μ' := IccExtend hT (fun t => μ t)
  have hc : Continuous μ' := (continuousOn_iff_continuous_domRestrict.mp hm).Icc_extend'
  have hh := borelForce_meas hk hc
  have he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), borelForce K μ' t =ᵐ[volume] G t := by
    filter_upwards [hG,ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have hμ : μ' t = μ t := by simp [μ',IccExtend,projIcc_of_mem hT (Ioo_subset_Icc_self ht')]
    filter_upwards [ht] with x hx
    unfold borelForce
    rw [hμ]
    exact hx.2.symm
  rcases hcase with hl|hl
  · refine ⟨_,hh,?_⟩
    filter_upwards [he,hl] with t het ht using ⟨ht.1.ae_le het,ht.2.ae_le het⟩
  · refine ⟨_,mean_meas hh,?_⟩
    filter_upwards [he,hl] with t het ht
    obtain ⟨a,ha,hL⟩ := ht
    rw [mean_computes ha hL het]
    exact ⟨.rfl,.rfl⟩

end KineticRiesz.Impl.LaneA.WeakEnvelope
