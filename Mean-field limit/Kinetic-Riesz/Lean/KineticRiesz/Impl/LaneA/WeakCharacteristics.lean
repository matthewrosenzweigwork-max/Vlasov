module
public import KineticRiesz.Impl.LaneA.WeakIdentification
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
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


variable {σ : Measure (Z d)} [IsProbabilityMeasure σ] {Φ : ℝ → Z d → Z d}

theorem traj_integral {φ : ℝ × Z d → ℝ} (hc : Continuous φ)
    {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C)
    (hp : ∀ t ∈ Icc 0 T, Continuous (Φ t)) (hq : ∀ z, ContinuousOn (Φ · z) (Icc 0 T)) :
    ContinuousOn (fun t => ∫ z, φ (t,Φ t z) ∂σ) (Icc 0 T) := by
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hc.comp (continuous_const.prodMk (hp u hu))).aestronglyMeasurable
  · exact Eventually.of_forall (fun u => ae_of_all _ (fun z => hC (u,Φ u z)))
  · exact integrable_const _
  · exact ae_of_all _ fun z => (hc.tendsto _).comp
      ((continuousWithinAt_id : ContinuousWithinAt (id : ℝ → ℝ) (Icc 0 T) t).tendsto |>.prodMk_nhds (hq z t ht))

theorem traj_law (hm : ∀ t ∈ Icc 0 T, ms μ t = σ.map (Φ t))
    (hp : ∀ t ∈ Icc 0 T, Continuous (Φ t)) (hq : ∀ z, ContinuousOn (Φ · z) (Icc 0 T)) :
    ContinuousOn μ (Icc 0 T) := by
  intro t ht
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (u) (hu : u ∈ Icc 0 T) :
      (∫ z, f z ∂(μ u : Measure (Z d))) = ∫ z, f (Φ u z) ∂σ := by
    change (∫ z, f z ∂ms μ u) = _
    rw [hm u hu, integral_map (hp u hu).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  rw [he t ht]
  exact (traj_integral (σ := σ) (φ := fun p : ℝ × Z d => f p.2)
    (f.continuous.comp continuous_snd) (fun p => f.norm_coe_le_norm p.2) hp hq t ht).congr'
      (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (he u hu).symm)

theorem kinetic_bound {φ : ℝ × Z d → ℝ} (hr : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {B : ℝ} (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖F t x‖ ≤ B) :
    ∃ C, ∀ t ∈ Icc 0 T, ∀ z, ‖adv (kinetic F) φ t z‖ ≤ C := by
  obtain ⟨A,hA⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hr.continuous_fderiv (by simp))
  obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn
    (continuous_snd.comp continuous_snd).continuousOn
  refine ⟨A * max 1 (max R B), ?_⟩
  have ha := (norm_nonneg _).trans (hA 0)
  intro t ht z
  unfold adv
  by_cases hz : (t,z) ∈ tsupport φ
  · apply le_trans (ContinuousLinearMap.le_opNorm ..)
    apply mul_le_mul (hA _) _ (norm_nonneg _) ha
    rw [Prod.norm_def,norm_one]
    change max 1 (max ‖z.2‖ ‖F t z.1‖) ≤ max 1 (max R B)
    exact max_le_max le_rfl (max_le_max (hR (t,z) hz) (hb t ht z.1))
  · rw [fderiv_of_notMem_tsupport ℝ hz,zero_apply,norm_zero]
    positivity

theorem adv_meas {φ : ℝ × Z d → ℝ} (hr : ContDiff ℝ ∞ φ)
    (hm : Measurable (F t)) : Measurable (adv (kinetic F) φ t) := by
  have he : Continuous (fun z : (ℝ × Z d →L[ℝ] ℝ) × (ℝ × Z d) => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  apply he.measurable.comp
    (f := fun z : Z d => (fderiv ℝ φ (t,z), (1,kinetic F t z)))
  exact ((hr.continuous_fderiv (by simp)).measurable.comp measurable_prodMk_left).prodMk
    (measurable_const.prodMk (measurable_snd.prodMk (hm.comp measurable_fst)))

theorem traj_deriv {φ : ℝ × Z d → ℝ} (hr : ContDiff ℝ ∞ φ)
    (hode : ∀ z, ∀ t ∈ Icc 0 T, HasDerivWithinAt (Φ · z) (kinetic F t (Φ t z)) (Icc 0 T) t)
    (z : Z d) (u : ℝ) (hu : u ∈ Ioo 0 T) :
    HasDerivAt (fun t => φ (t,Φ t z)) (adv (kinetic F) φ u (Φ u z)) u := by
  have h := (hode z u (mem_Icc_of_Ioo hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hp := (hasDerivAt_id' u).prodMk h
  exact ((hr.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u hp

theorem traj_distrib (hT : 0 < T)
    (hm : ∀ t ∈ Icc 0 T, ms μ t = σ.map (Φ t))
    (hp : ∀ t ∈ Icc 0 T, Continuous (Φ t))
    (hode : ∀ z, ∀ t ∈ Icc 0 T, HasDerivWithinAt (Φ · z) (kinetic F t (Φ t z)) (Icc 0 T) t)
    (hF : ∀ t ∈ Icc 0 T, Measurable (F t))
    {B : ℝ} (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖F t x‖ ≤ B) :
    Distrib μ (kinetic F) T := by
  have hq : ∀ z, ContinuousOn (Φ · z) (Icc 0 T) :=
    fun z t ht => (hode z t ht).continuousWithinAt
  refine ⟨traj_law hm hp hq,?_⟩
  intro φ hr hc hs
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hr.continuous
  obtain ⟨D,hD⟩ := kinetic_bound hr hc hb
  let a := fun t z => φ (t,Φ t z)
  let b := fun t z => adv (kinetic F) φ t (Φ t z)
  let A := fun t => ∫ z, a t z ∂σ
  have ha (t) (ht : t ∈ Icc 0 T) : Continuous (a t) :=
    hr.continuous.comp (continuous_const.prodMk (hp t ht))
  have hA : ContinuousOn A (Icc 0 T) := traj_integral hr.continuous hC hp hq
  have hr' (t) (ht : t ∈ Ioo 0 T) :
      HasDerivAt A (rate μ (kinetic F) φ t) t := by
    have ht' := mem_Icc_of_Ioo ht
    have he : rate μ (kinetic F) φ t = ∫ z, b t z ∂σ := by
      change (∫ z, adv (kinetic F) φ t z ∂ms μ t) = _
      rw [hm t ht', integral_map (hp t ht').measurable.aemeasurable
        (adv_meas hr (hF t ht')).aestronglyMeasurable]
    rw [he]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := a) (F' := b) (bound := fun _ => D) (isOpen_Ioo.mem_nhds ht)
      ?_ ?_ ?_ ?_ (integrable_const D) ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (ha u (mem_Icc_of_Ioo hu)).aestronglyMeasurable
    · exact Integrable.of_bound (ha t ht').aestronglyMeasurable C (ae_of_all _ fun z => hC _)
    · exact ((adv_meas hr (hF t ht')).comp (hp t ht').measurable).aestronglyMeasurable
    · exact ae_of_all _ fun z u hu => hD u (mem_Icc_of_Ioo hu) _
    · exact ae_of_all _ fun z => traj_deriv hr hode z
  have hi : IntegrableOn (rate μ (kinetic F) φ) (Ioo 0 T) := by
    have hm' : deriv A =ᵐ[volume.restrict (Ioo 0 T)] rate μ (kinetic F) φ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using (hr' u hu).deriv
    apply Integrable.of_bound ((measurable_deriv A).aestronglyMeasurable.congr hm') D
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hd := norm_integral_le_of_norm_le_const (μ := (μ u : Measure (Z d)))
      (f := adv (kinetic F) φ u) (ae_of_all _ (hD u (mem_Icc_of_Ioo hu)))
    simpa [rate] using hd
  refine ⟨hi,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' := mem_Icc_of_Ioo hu
    exact Integrable.of_bound (adv_meas hr (hF u hu')).aestronglyMeasurable D (ae_of_all _ (hD u hu'))
  have hi' : IntervalIntegrable (rate μ (kinetic F) φ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hi
  have hz (t) (ht : t ∉ Ioo 0 T) : A t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    exact Classical.byContradiction fun h => ht (hs (subset_tsupport φ (show φ (t,Φ t z) ≠ 0 from h))).1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hA hr' hi',
    hz T (by simp),hz 0 (by simp), sub_self]

end KineticRiesz.Impl.LaneA.WeakEnvelope
