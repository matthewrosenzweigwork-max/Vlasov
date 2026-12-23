module
public import KineticRiesz.Impl.LaneA.WeakTransport
public import KineticRiesz.Impl.LaneA.WeakStep
public import KineticRiesz.Impl.LaneA.WeakBorel
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff NNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {U : X → X} {φ : X → ℝ} {a b : ℝ}
variable {μ ν : ℝ → ProbabilityMeasure X} {V W : ℝ → X → X} {T : ℝ}

def ms (μ : ℝ → ProbabilityMeasure X) (t : ℝ) : Measure X := μ t

instance prob_ms (μ : ℝ → ProbabilityMeasure X) (t : ℝ) : IsProbabilityMeasure (ms μ t) :=
  (μ t).property

def speed (μ ν : ℝ → ProbabilityMeasure X) (V : ℝ → X → X) (t : ℝ) :=
  sumInt (ms μ t) (ms ν t) (fun z => ‖V t z‖)

def gap (μ ν : ℝ → ProbabilityMeasure X) (V : ℝ → X → X) (U : X → X) (t : ℝ) :=
  sumInt (ms μ t) (ms ν t) (fun z => dist (U z) (V t z))

def primitive (s : ℝ → ℝ) (t : ℝ) := ∫ r in (0 : ℝ)..t, s r

def Source (ν : ℝ → ProbabilityMeasure X) (V W : ℝ → X → X) (t R : ℝ) : Prop :=
  ∀ ψ : ℝ × X → ℝ, ContDiff ℝ ∞ ψ → (∀ u z, ‖ψ (u,z)‖ ≤ 1) →
    (∃ A : Set X, IsCompact A ∧ ∀ u z, z ∉ A → ψ (u,z) = 0) →
    |rate ν V ψ t - rate ν W ψ t| ≤ R

structure Transport (μ ν : ℝ → ProbabilityMeasure X) (V W : ℝ → X → X)
    (S : ℝ → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  g : Distrib μ V T
  f : Distrib ν W T
  src : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Source ν V W t (S t)
  source : IntegrableOn S (Ioo 0 T)
  vel : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (V t) (ms μ t) ∧ Integrable (V t) (ms ν t)
  cost : IntegrableOn (speed μ ν V) (Ioo 0 T)
  err : ∀ U : X → X, ContDiff ℝ ∞ U → HasCompactSupport U → IntegrableOn (gap μ ν V U) (Ioo 0 T)

variable {S : ℝ → ℝ}

variable [FiniteDimensional ℝ X]
theorem gap_int {ρ : Measure X} [IsProbabilityMeasure ρ] {V₀ : X → X}
    (hv : Integrable V₀ ρ) (hU : Continuous U) (hc : HasCompactSupport U) :
    Integrable (fun z => dist (U z) (V₀ z)) ρ := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hU
  have hi : Integrable U ρ := Integrable.of_bound hU.aestronglyMeasurable M (ae_of_all _ hM)
  simpa only [dist_eq_norm_sub,Pi.sub_apply] using (hi.sub hv).norm

theorem Transport.control (h : Transport μ ν V W S T)
    (hU : ContDiff ℝ ∞ U) (hcU : HasCompactSupport U)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htest : Test (lc a b) φ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ U z‖ ≤ M) (v : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      |rate μ V (pull U v φ) t - rate ν W (pull U v φ) t| ≤
        S t + a*b * gap μ ν V U t + |v-t| * (a*b*M) * speed μ ν V t := by
  filter_upwards [h.src,h.vel] with t ht hv
  have h1 := adv_rate_bound hU hφ ha hb htest hM v t μ V
    (gap_int hv.1 hU.continuous hcU) hv.1.norm
  have h2 := adv_rate_bound hU hφ ha hb htest hM v t ν V
    (gap_int hv.2 hU.continuous hcU) hv.2.norm
  have h3 := ht (pull U v φ) (pull_smooth hU hφ v)
    (fun u z => by unfold pull;rw [Real.norm_of_nonneg (htest.pos _)];exact htest.ub _)
    ⟨_,hcU.isCompact.union hcφ.isCompact,fun u z hz => by
      have h0 : U z = 0 := Classical.byContradiction fun h => hz (Or.inl (subset_tsupport U h))
      have h1 : φ z = 0 := Classical.byContradiction fun h => hz (Or.inr (subset_tsupport φ h))
      simp [pull,sh,h0,h1]⟩
  apply (abs_sub_le _ (rate ν V (pull U v φ) t) _).trans
  apply (add_le_add (abs_sub _ _) h3).trans
  apply (add_le_add (add_le_add h1 h2) le_rfl).trans_eq
  unfold gap speed sumInt ms
  ring

theorem primitive_sub {X : ℝ → ℝ} (h : IntegrableOn X (Ioo 0 T))
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    primitive X y - primitive X x = ∫ t in x..y, X t := by
  have hT := hx.1.trans hx.2
  have hf : IntervalIntegrable X volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo (f := X) (b := T) (by finiteness)).mpr h)
  have h1 := hf.mono_set (show [[(0 : ℝ),x]] ⊆ [[(0 : ℝ),T]] from
    uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  have h2 := hf.mono_set (show [[x,y]] ⊆ [[(0 : ℝ),T]] from
    uIcc_subset_uIcc (by rwa [uIcc_of_le hT]) (by rwa [uIcc_of_le hT]))
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

theorem Transport.smooth_bound (h : Transport μ ν V W S T)
    (hU : ContDiff ℝ ∞ U) (hcU : HasCompactSupport U)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htest : Test (lc a b) φ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ U z‖ ≤ M)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
    diff (ms μ) (ms ν) φ y - diff (ms μ) (ms ν) (fun z => φ (z + (y-x) • U z)) x ≤
      primitive S y - primitive S x + (primitive (fun t => a*b * gap μ ν V U t) y -
        primitive (fun t => a*b * gap μ ν V U t) x) +
      (y-x)*(a*b*M) * (primitive (speed μ ν V) y - primitive (speed μ ν V) x) := by
  let ψ := pull U y φ
  let F := fun t => rate μ V ψ t - rate ν W ψ t
  let E := fun t => a*b * gap μ ν V U t
  let P := speed μ ν V
  let K := fun L t => S t + E t + L*(a*b*M)*P t
  have hE : IntegrableOn E (Ioo 0 T) := (h.err U hU hcU).const_mul _
  have hi (L : ℝ) : IntegrableOn (K L) (Ioo 0 T) :=
    (h.source.add hE).add (h.cost.const_mul _)
  have h1 := (h.g.pull_window hU hcU hφ hcφ ha hb htest y).sub
    (h.f.pull_window hU hcU hφ hcφ ha hb htest y)
  have hM0 := (norm_nonneg _).trans (hM 0)
  have h2 (L : ℝ) : ∀ᵐ t ∂volume.restrict (Ioo 0 T), |y-t| ≤ L → |F t| ≤ K L t := by
    filter_upwards [h.control hU hcU hφ hcφ ha hb htest hM y] with t ht hl
    have hp : 0 ≤ P t := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)
    exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (by positivity)) hp))
  have h3 : IntegrableOn F (Ioo 0 T) := by
    apply h1.rate_integrable h.pos (hi T)
    filter_upwards [h2 T,ae_restrict_mem measurableSet_Ioo] with t ht hr
    exact ht (abs_le.mpr ⟨by linarith [hr.2,hy.1],by linarith [hr.1,hy.2]⟩)
  have h4 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ Icc x y → F t ≤ K (y-x) t := by
    filter_upwards [h2 (y-x)] with t ht hr
    exact (le_abs_self _).trans (ht (by rw [abs_of_nonneg (sub_nonneg.mpr hr.2)];linarith [hr.1]))
  have h5 := h1.bound h.pos.le h3 hx hy hxy (hi (y-x)) h4
  have h6 (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo 0 T)) : IntervalIntegrable f volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hf.mono_set (Ioo_subset_Ioo hx.1 hy.2)
  have hS := h6 _ h.source
  have he := h6 _ hE
  have hp := h6 _ h.cost
  unfold K at h5
  have hSE : IntervalIntegrable (fun t => S t + E t) volume x y := hS.add he
  rw [intervalIntegral.integral_add hSE (hp.const_mul _),
      intervalIntegral.integral_add hS he,intervalIntegral.integral_const_mul] at h5
  rw [primitive_sub h.source hx hy,primitive_sub hE hx hy,primitive_sub h.cost hx hy]
  simpa [diff,avg,ms,pull,sh,E,P] using h5

end
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]

variable {U : X → X} {φ : X → ℝ} {a b : ℝ}
variable {μ ν : ℝ → ProbabilityMeasure X} {V W : ℝ → X → X} {T : ℝ} {S : ℝ → ℝ}
theorem Transport.test_bound (h : Transport μ ν V W S T)
    (hU : ContDiff ℝ ∞ U) (hcU : HasCompactSupport U)
    (ha : 0 < a) (hb : 0 ≤ b) (htest : Test (lc a b) φ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ U z‖ ≤ M)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
    diff (ms μ) (ms ν) φ y - diff (ms μ) (ms ν) (fun z => φ (z + (y-x) • U z)) x ≤
      primitive S y - primitive S x + (primitive (fun t => a*b * gap μ ν V U t) y -
        primitive (fun t => a*b * gap μ ν V U t) x) +
      (y-x)*(a*b*M) * (primitive (speed μ ν V) y - primitive (speed μ ν V) x) := by
  exact extend_comparison ha hb (ms μ y) (ms ν y) (ms μ x) (ms ν x)
    (fun z => z + (y-x) • U z) (continuous_id.add (continuous_const.smul hU.continuous))
    (fun ψ hp hc hd => h.smooth_bound hU hcU hd hc ha.le hb hp hM hx hy hxy) htest

end KineticRiesz.Impl.LaneA.WeakEnvelope
