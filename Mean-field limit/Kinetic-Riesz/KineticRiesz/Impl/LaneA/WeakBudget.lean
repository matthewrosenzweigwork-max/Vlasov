module
public import KineticRiesz.Impl.LaneA.WeakRho
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {s p q M : ℝ} {d : ℕ}
variable {u v : E d → ℝ} {μ ν : Measure (E d)}


variable {K G : E d → E d} {D : ℝ}
def ForceBudget (μ ν : Measure (E d)) (G : E d → E d) (L : ℝ) : Prop :=
  ∃ B : E d → ℝ, Integrable B μ ∧ Integrable B ν ∧
    ∃ A : Set (E d), (∀ᵐ x ∂μ,x ∈ A) ∧ (∀ᵐ x ∂ν,x ∈ A) ∧
      (∀ x ∈ A, ‖G x‖ ≤ B x) ∧
      (∀ x ∈ A,∀ y ∈ A,dist (G x) (G y) ≤ (B x + B y) * dist x y) ∧
      (∫ x,B x ∂μ) + (∫ x,B x ∂ν) ≤ L

theorem common_budget [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NeZero d]
    (hs : 0 ≤ s) (hq : 1 ≤ q)
    (he : (p-1)*(q-1) = 1-p/2) (hd : (s+2)*q < d) (hM : 0 < M)
    (hu : Normalized p M u) (hv : Normalized p M v) (hm : μ = ofRho u) (hn : ν = ofRho v)
    (hK : boundedKernel s D K) (hG : ∀ᵐ x, represents K G μ x) :
    ForceBudget μ ν G (2 * D * (2 + M^2 * loss d s q)) := by
  have : NullSingletonClass μ := by rw [hm]; unfold ofRho; infer_instance
  have hcu : μ ≪ volume := by rw [hm]; exact withDensity_absolutelyContinuous _ _
  have hcv : ν ≪ volume := by rw [hn]; exact withDensity_absolutelyContinuous _ _
  obtain ⟨h1,h2,h3⟩ := hazard_cost hs hq he hd hM hu hu hm hm
  obtain ⟨h4,h5,h6⟩ := hazard_cost hs hq he hd hM hv hu hn hm
  refine ⟨fun x => D * bump s μ x,h2.const_mul D,h5.const_mul D,safe s K G μ,
    h1.and (hcu.ae_le hG),h4.and (hcv.ae_le hG),fun _ hx => safe_size hK hx,
    fun _ hx _ hy => safe_pair hK hx hy,?_⟩
  rw [integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left h3 hK.1) (mul_le_mul_of_nonneg_left h6 hK.1)).trans_eq
  ring

theorem force_uniform [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : ℝ)
    (hg : ∀ x, ‖G x‖ ≤ a) (hL : LipschitzWith (Real.toNNReal a) G) :
    ForceBudget μ ν G (2*a) := by
  have ha := (norm_nonneg _).trans (hg 0)
  refine ⟨fun _ => a,integrable_const a,integrable_const a,univ,
    ae_of_all _ (fun _ => mem_univ _),ae_of_all _ (fun _ => mem_univ _),fun x _ => hg x,?_,?_⟩
  · intro x _ y _
    have h := hL.dist_le_mul x y
    rw [Real.coe_toNNReal a ha] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) dist_nonneg)
  · simp [two_mul]

theorem norm_time (T : ℝ) (hp : 0 < p) {r : ℝ → E d → ℝ}
    (hr : Measurable (Function.uncurry r))
    (hL : (∫⁻ t in Ioo 0 T,eLpNorm (r t) (ENNReal.ofReal p) volume ^ 2) < ⊤) (B : ℝ) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (r t) (ENNReal.ofReal p) volume) ∧
    IntegrableOn (fun t => (1+B+rnorm p (r t))^2) (Ioo 0 T) := by
  let P := ENNReal.ofReal p
  have h0 : P ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hm (t : ℝ) : Measurable (r t) := hr.comp (measurable_const.prodMk measurable_id)
  have hm' : Measurable (fun t => eLpNorm (r t) P volume) := by
    have hh := fun t => eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := volume) h0 ENNReal.ofReal_ne_top
      ((hm t).aestronglyMeasurable)
    have he : (fun t => eLpNorm (r t) P volume) =
        fun t => (∫⁻ x, ‖r t x‖ₑ ^ P.toReal) ^ (1 / P.toReal) := funext hh
    rw [he]
    exact ((hr.enorm.pow_const P.toReal).lintegral_prod_right').pow_const (1 / P.toReal)
  have hsq := hm'.pow_const (2:ℕ)
  constructor
  · filter_upwards [ae_lt_top hsq hL.ne] with t ht
    rw [memLp_iff]
    by_contra! h
    have e := top_le_iff.mp h
    change eLpNorm (r t) P volume ^ 2 < ⊤ at ht
    simp [P,e] at ht
  · have hi := integrable_toReal_of_lintegral_ne_top hsq.aemeasurable hL.ne
    simp only [ENNReal.toReal_pow] at hi
    have hconst : Integrable (fun _ : ℝ => 2*(1+B)^2) (volume.restrict (Ioo 0 T)) :=
      integrableOn_const (measure_Ioo_lt_top.ne)
    apply (hconst.add (hi.const_mul (2:ℝ))).mono'
      ((measurable_const.add hm'.ennreal_toReal).pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (1+B+rnorm p (r t))^2 ≤ 2*(1+B)^2+2*(rnorm p (r t))^2
    nlinarith [sq_nonneg (1+B-rnorm p (r t))]

theorem common_budget_time {T B : ℝ} {r : ℝ → E d → ℝ}
    {μ ν : ℝ → Measure (E d)} [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)]
    [NeZero d] {G : ℝ → E d → E d} (hs : 0 ≤ s) (hd : s+2 < d)
    (hp : 1 < p) (hp2 : p ≤ 2) (hp0 : 2 * (d : ℝ) / (2 * d - s - 2) < p)
    (hr : Measurable (Function.uncurry r)) (hu : ∀ t x, 0 ≤ r t x)
    (hm : ∀ᵐ t ∂volume.restrict (Ioo 0 T), μ t = ofRho (r t))
    (hL : (∫⁻ t in Ioo 0 T,eLpNorm (r t) (ENNReal.ofReal p) volume ^ 2) < ⊤)
    (hB : 0 ≤ B)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ v, Measurable v ∧ (∀ x,0 ≤ v x) ∧ ν t = ofRho v ∧
      (∀ x,v x ≤ B))
    (hK : boundedKernel s D K)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x, represents K (G t) (μ t) x) :
    ∃ L : ℝ → ℝ, IntegrableOn L (Ioo 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ForceBudget (μ t) (ν t) (G t) (L t) := by
  obtain ⟨q,hq,he,hqd⟩ := exponents hs hd hp hp2 hp0
  have hpp := zero_lt_one.trans hp
  obtain ⟨hN,hS⟩ := norm_time T hpp hr hL B
  let M := fun t => 1+B+rnorm p (r t)
  refine ⟨fun t => 2 * D * (2 + M t ^ 2 * loss d s q),?_,?_⟩
  · have hconst : Integrable (fun _ : ℝ => (2:ℝ)) (volume.restrict (Ioo 0 T)) :=
      integrableOn_const measure_Ioo_lt_top.ne
    exact (hconst.add (hS.mul_const _)).const_mul _
  filter_upwards [hN,hm,hf,hG] with t ht hm' hf' hG'
  obtain ⟨v,hmv,hv,hn,hvB⟩ := hf'
  have hn0 : 0 ≤ rnorm p (r t) := ENNReal.toReal_nonneg
  have hM : 1 ≤ M t := by unfold M; linarith
  have hP := zero_lt_one.trans_le hM
  have hmt : Measurable (r t) := hr.comp (measurable_const.prodMk measurable_id)
  exact common_budget hs hq he hqd hP
    (normalized hpp hP hmt (hu t) hm' ht (by unfold M; linarith))
    (normalized_bound hp.le hM hmv hv hn (fun x => (hvB x).trans (by unfold M; linarith)))
    hm' hn hK hG'

end KineticRiesz.Impl.LaneA.WeakEnvelope
