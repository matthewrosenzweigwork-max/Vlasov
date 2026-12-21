module
public import KineticRiesz.Impl.LaneA.WeakSource
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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

variable {f ψ : Z d → ℝ} {K : E d → E d} {C : ℝ}



def StrongData (ν : ℝ → ProbabilityMeasure (Z d)) (F : ℝ → E d → E d)
    (K : E d → E d) (T : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    (∃ f, WeightBudget K f B ∧ ms ν t = density f) ∧
    (∀ᵐ x, represents K (F t) (rho ν t) x) ∧
    (∃ v, Measurable v ∧ (∀ x,0 ≤ v x) ∧ rho ν t = ofRho v ∧ (∀ x,v x ≤ B))

def LpRange (s : ℝ) (μ : ℝ → ProbabilityMeasure (Z d)) (T : ℝ) : Prop :=
  s+2 < d ∧ ∃ p : ℝ, 1 < p ∧ p ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < p ∧
    ∃ r : ℝ → E d → ℝ, Measurable (Function.uncurry r) ∧ (∀ t x, 0 ≤ r t x) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), rho μ t = ofRho (r t)) ∧
    (∫⁻ t in Ioo 0 T, eLpNorm (r t) (ENNReal.ofReal p) volume ^ 2) < ⊤

def LipRange (G : ℝ → E d → E d) (T : ℝ) : Prop :=
  ∃ a : ℝ → ℝ, IntegrableOn a (Ioo 0 T) ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    (∀ x, ‖G t x‖ ≤ a t) ∧ LipschitzWith (Real.toNNReal (a t)) (G t)

theorem identify_solution [NeZero d] (hT : 0 < T)
    (h0 : ms μ 0 = ms ν 0) (hg : Distrib μ (kinetic G) T)
    (hf : Distrib ν (kinetic F) T) (hdata : StrongData ν F K T)
    (hk : Measurable K) (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x, represents K (G t) (rho μ t) x)
    {s D : ℝ} (hs : 0 ≤ s) (hK : boundedKernel s D K)
    (hcase : LpRange s μ T ∨ LipRange G T) :
    ∀ t ∈ Icc (0 : ℝ) T, ms μ t = ms ν t := by
  obtain ⟨B,hB,hu⟩ := hdata
  have hsrc : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ R : ℝ,
      TestBound (ms (relativeLaw μ) t) (ms (relativeLaw ν) t) R →
        Source (relativeLaw ν) (relvel G) (relvel F) t (2*B*R) := by
    filter_upwards [hu,hG] with t ht hGt
    obtain ⟨f,hf',he⟩ := ht.1
    exact source_estimate hf' he hGt ht.2.1
  rcases hcase with hp|hl
  · obtain ⟨hd,p,hp,hp2,hp0,r,hr,hr0,hm,hL⟩ := hp
    obtain ⟨Q,hq,hb⟩ := common_budget_time hs hd hp hp2 hp0 hr hr0 hm hL hB
      (hu.mono fun _ ht => ht.2.2) hK hG
    have hac : ∀ᵐ t ∂volume.restrict (Ioo 0 T),rho μ t ≪ volume ∧ rho ν t ≪ volume := by
      filter_upwards [hu,hm] with t ht hm'
      obtain ⟨v,_,_,hn,_⟩ := ht.2.2
      rw [hm',hn]
      exact ⟨withDensity_absolutelyContinuous ..,withDensity_absolutelyContinuous ..⟩
    obtain ⟨H,hH,he⟩ := force_version hT.le hg.1 hk hG (Or.inl hac)
    exact shear_unique hT h0 hg hf hH he hq hb (mul_nonneg (by norm_num) hB) hsrc
  · obtain ⟨a,ha,hL⟩ := hl
    obtain ⟨H,hH,he⟩ := force_version (ν := ν) hT.le hg.1 hk hG
      (Or.inr (hL.mono fun t ht => ⟨a t,ht⟩))
    have hb := hL.mono fun t ht => force_uniform (μ := rho μ t) (ν := rho ν t) (a t) ht.1 ht.2
    exact shear_unique hT h0 hg hf hH he (ha.const_mul 2) hb (mul_nonneg (by norm_num) hB) hsrc

end KineticRiesz.Impl.LaneA.WeakEnvelope
