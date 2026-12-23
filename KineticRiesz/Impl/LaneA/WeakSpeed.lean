module
public import KineticRiesz.Impl.LaneA.WeakPrimitive
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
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

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}

def budgetSet (Φ : ℝ → Z d → Z d) (S t : ℝ) :=
  {r : ℝ | r = 1 ∨ ∃ u ∈ Icc 0 S, u ≤ t ∧ ∃ z, r = 1 + ‖(Φ u z).2-z.2‖}

def speedCap (Φ : ℝ → Z d → Z d) (S t : ℝ) := sSup (budgetSet Φ S t)

theorem running_cap {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ t ∈ Icc 0 S, ∀ z,1 + ‖(Φ t z).2-z.2‖ ≤ B) :
    Monotone (speedCap Φ S) ∧ (∀ t, 1 ≤ speedCap Φ S t) ∧ (∀ t,speedCap Φ S t ≤ B) ∧
      (∀ t ∈ Icc 0 S, ∀ z, ‖(Φ t z).2-z.2‖ ≤ speedCap Φ S t - 1) := by
  have hne (t) : (budgetSet Φ S t).Nonempty := ⟨1,Or.inl rfl⟩
  have hu (t) (r) (hr : r ∈ budgetSet Φ S t) : r ≤ B := by
    rcases hr with rfl | ⟨u,hu,_,z,rfl⟩
    · exact hB
    · exact hb u hu z
  have hbd (t) : BddAbove (budgetSet Φ S t) := ⟨B,fun r hr => hu t r hr⟩
  refine ⟨?_,fun t => le_csSup (hbd t) (Or.inl rfl : (1:ℝ) ∈ budgetSet Φ S t),
    fun t => csSup_le (hne t) (hu t),?_⟩
  · intro t v h
    apply csSup_le (hne t)
    intro r hr
    apply le_csSup (hbd v)
    rcases hr with hr | ⟨u,hu,hut,hz⟩
    · exact Or.inl hr
    · exact Or.inr ⟨u,hu,hut.trans h,hz⟩
  · intro t ht z
    rw [le_sub_iff_add_le',speedCap]
    exact le_csSup (hbd t) (Or.inr ⟨t,ht,le_rfl,z,rfl⟩)

theorem speed_trajectory {v : ℝ → E d}
    (hv : ∀ t ∈ Icc 0 S,DifferentiableWithinAt ℝ v (Icc 0 S) t)
    (hb : IntegrableOn b (Ioo 0 S))
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ‖deriv v t‖ ≤ b t)
    (ht : t ∈ Icc 0 S) :
    ‖v t-v 0‖ ≤ ∫ u in (0:ℝ)..t,b u := by
  have hi : IntegrableOn (deriv v) (Ioo 0 S) := hb.mono' (measurable_deriv v).aestronglyMeasurable he
  have ho : Ioo 0 t ⊆ Ioo 0 S := Ioo_subset_Ioo le_rfl ht.2
  have ht' := int_oo ht.1 (hi.mono_set ho)
  have hd (u) (hu : u ∈ Ioo 0 t) : HasDerivAt v (deriv v u) u :=
    ((hv u (mem_Icc_of_Ioo (ho hu))).differentiableAt
      (Icc_mem_nhds hu.1 (lt_of_lt_of_le hu.2 ht.2))).hasDerivAt
  have hc : ContinuousOn v (Icc 0 t) :=
    (show DifferentiableOn ℝ v (Icc 0 S) from hv).continuousOn.mono (Icc_subset_Icc le_rfl ht.2)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc hd ht',
    intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hi.mono_set ho).norm
    (hb.mono_set ho) (ae_mono (Measure.restrict_mono ho le_rfl) he))

end KineticRiesz.Impl.LaneA.WeakEnvelope
