module
public import KineticRiesz.Impl.LaneA.WeakLift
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

theorem one_gap_meas (hT : 0 ≤ T) (hμ : ContinuousOn μ (Icc 0 T)) (hm : Measurable (Function.uncurry F))
    (hfg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[rho μ t] G t)
    {U : Z d → Z d} (hU : Continuous U) :
    AEStronglyMeasurable (fun t => ∫ z, dist (U z) (relvel G t z) ∂ms (relativeLaw μ) t)
      (volume.restrict (Ioo 0 T)) := by
  let m := IccExtend hT (fun t => relativeLaw μ t)
  have hc : Continuous m :=
    (continuousOn_iff_continuous_domRestrict.mp (relativeLaw_continuous hμ)).Icc_extend'
  have hφ : Measurable (fun z : ℝ × Z d => dist (U z.2) (relvel F z.1 z.2)) :=
    (hU.measurable.comp measurable_snd).dist (relvel_reg hm)
  apply (time_integral (measure_meas hc) (F := fun t z => dist (U z) (relvel F t z))
    hφ.stronglyMeasurable).aestronglyMeasurable.congr
  filter_upwards [hfg,ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have he : m t = relativeLaw μ t := by simp [m,IccExtend,projIcc_of_mem hT (Ioo_subset_Icc_self ht')]
  rw [he]
  exact integral_congr_ae ((relvel_eq ht).mono fun z hz => congrArg (dist (U z)) hz)

theorem gap_cost {ρ : Measure (Z d)} [IsProbabilityMeasure ρ] {V U : Z d → Z d}
    (hv : Integrable V ρ) (hU : Continuous U) (hc : HasCompactSupport U)
    {A : ℝ} (ha : ∀ z, ‖U z‖ ≤ A) :
    (∫ z,dist (U z) (V z) ∂ρ) ≤ A + ∫ z,‖V z‖ ∂ρ := by
  have h := integral_mono (gap_int hv hU hc) ((integrable_const A).add hv.norm)
    (fun z => (dist_le_norm_add_norm _ _).trans (add_le_add_left (ha z) _))
  rw [integral_add' (integrable_const _) hv.norm] at h
  simpa using h

theorem gap_cost_time (hT : 0 ≤ T) (hμ : ContinuousOn μ (Icc 0 T)) (hν : ContinuousOn ν (Icc 0 T))
    (hm : Measurable (Function.uncurry F))
    (hfg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[rho μ t] G t ∧ F t =ᵐ[rho ν t] G t)
    {Q : ℝ → ℝ} (hq : IntegrableOn Q (Ioo 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (relvel G t) (ms (relativeLaw μ) t) ∧
      Integrable (relvel G t) (ms (relativeLaw ν) t) ∧
      speed (relativeLaw μ) (relativeLaw ν) (relvel G) t ≤ Q t) {U : Z d → Z d}
    (hU : Continuous U) (hc : HasCompactSupport U) :
    IntegrableOn (gap (relativeLaw μ) (relativeLaw ν) (relvel G) U) (Ioo 0 T) := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hU
  have hconst : Integrable (fun _ : ℝ => (2:ℝ)*A) (volume.restrict (Ioo 0 T)) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h1 := one_gap_meas hT hμ hm (hfg.mono fun _ ht => ht.1) hU
  have h2 := one_gap_meas hT hν hm (hfg.mono fun _ ht => ht.2) hU
  apply (hconst.add hq).mono' (h1.add h2)
  filter_upwards [h] with t ht
  obtain ⟨hi,hj,he⟩ := ht
  have h3 := gap_cost hi hU hc hA
  have h4 := gap_cost hj hU hc hA
  have hnn : 0 ≤ gap (relativeLaw μ) (relativeLaw ν) (relvel G) U t :=
    add_nonneg (integral_nonneg fun _ => dist_nonneg) (integral_nonneg fun _ => dist_nonneg)
  change ‖gap (relativeLaw μ) (relativeLaw ν) (relvel G) U t‖ ≤ 2*A + Q t
  rw [Real.norm_of_nonneg hnn]
  unfold gap sumInt
  unfold speed sumInt at he
  linarith

theorem shear_unique {W : ℝ → E d → E d}
    (hT : 0 < T) (h0 : ms μ 0 = ms ν 0)
    (hg : Distrib μ (kinetic G) T) (hf : Distrib ν (kinetic W) T)
    (hm : Measurable (Function.uncurry F))
    (hfg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[rho μ t] G t ∧ F t =ᵐ[rho ν t] G t)
    {Q : ℝ → ℝ} (hq : IntegrableOn Q (Ioo 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ForceBudget (rho μ t) (rho ν t) (G t) (Q t))
    {C : ℝ} (hC : 0 ≤ C)
    (hsrc : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ R : ℝ,
      TestBound (ms (relativeLaw μ) t) (ms (relativeLaw ν) t) R →
        Source (relativeLaw ν) (relvel G) (relvel W) t (C * R)) :
    ∀ t ∈ Icc (0 : ℝ) T, ms μ t = ms ν t := by
  have hl := ((h.and hfg).and (ae_restrict_mem measurableSet_Ioo)).mono (fun t ht => ht.1.1.lifted (Ioo_subset_Icc_self ht.2)
      hm ht.1.2.1 ht.1.2.2)
  have hi := hq.const_mul ((1+T)^2)
  have ha := fun U : Z d → Z d => gap_cost_time hT.le hg.1 hf.1 hm hfg hi
    (hl.mono fun _ ht => ht.2) (U := U)
  have he : IntegrableOn (speed (relativeLaw μ) (relativeLaw ν) (relvel G)) (Ioo 0 T) := by
    have heq : speed (relativeLaw μ) (relativeLaw ν) (relvel G) =
        gap (relativeLaw μ) (relativeLaw ν) (relvel G) (fun _ => 0) := by
      funext t; simp [gap,speed]
    rw [heq]
    exact ha (fun _ => 0) continuous_const HasCompactSupport.zero
  have h0' : ms (relativeLaw μ) 0 = ms (relativeLaw ν) 0 :=
    congrArg (Measure.map (shear 0)) h0
  have : (volume : Measure (Z d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hh := weak_identification hT h0' hg.relativeLaw hf.relativeLaw
    (hl.mono fun _ ht => ⟨ht.2.1,ht.2.2.1⟩) he (fun U hu hc => ha U hu.continuous hc) hi
    (hl.mono fun _ ht => ht.1) hC hsrc
  exact fun t ht => relative_inj t (hh t ht)

end KineticRiesz.Impl.LaneA.WeakEnvelope
