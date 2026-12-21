module
public import KineticRiesz.Impl.LaneA.WeakSourceTest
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


def free (φ : ℝ × Z d → ℝ) (t : ℝ) (z : Z d) := fderiv ℝ φ (t,z) (1,z.2,0)

theorem forced_split {φ : ℝ × Z d → ℝ} (hφ : ContDiff ℝ ∞ φ) (G : ℝ → E d → E d) (t : ℝ) :
    adv (kinetic G) φ t = free φ t + dforce (fun z => φ (t,z)) (G t) := by
  funext z
  unfold adv
  rw [Pi.add_apply,free,dforce,derivV,slice_deriv (hφ.of_le (by simp)),← map_add]
  simp [kinetic]

theorem source_compact {ψ : ℝ × Z d → ℝ} {A : Set (Z d)} (ha : IsCompact A)
    (h0 : ∀ u z,z ∉ A → ψ (u,z) = 0) (t : ℝ) :
    HasCompactSupport (fun z => (ψ ∘ relative) (t,z)) ∧
    HasCompactSupport (free (ψ ∘ relative) t) := by
  have hsub : tsupport (ψ ∘ relative) ⊆ (fun z : ℝ × Z d => shear z.1 z.2) ⁻¹' A := by
    apply closure_minimal _ (ha.isClosed.preimage (continuous_snd.comp relative.continuous))
    intro p hp
    exact Classical.byContradiction fun hn => hp (h0 _ _ hn)
  have hcomp := (ha.image (shear t).symm.continuous)
  have hb (z : Z d) (hz : (t,z) ∈ tsupport (ψ ∘ relative)) :
      z ∈ (shear t).symm '' A := ⟨_,hsub hz,(shear t).symm_apply_apply z⟩
  constructor
  · exact hcomp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun z hz => hb z (subset_tsupport _ hz)) hcomp.isClosed)
  · refine hcomp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hcomp.isClosed)
    intro z hz
    apply hb
    by_contra hn
    apply hz
    rw [free,fderiv_of_notMem_tsupport ℝ hn]
    rfl

theorem free_int {φ : ℝ × Z d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport (free φ t)) (ρ : Measure (Z d)) [IsProbabilityMeasure ρ] :
    Integrable (free φ t) ρ := by
  have hh : Continuous (free φ t) := by
    have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    unfold free; fun_prop
  exact hh.integrable_of_hasCompactSupport hc

theorem source_rate {ψ : ℝ × Z d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport (free (ψ ∘ relative) t)) (hν : ms ν t = density f)
    (hi : Integrable (dforce (fun z => (ψ ∘ relative) (t,z)) (G t)) (density f)) :
    rate (relativeLaw ν) (relvel G) ψ t =
      (∫ z, free (ψ ∘ relative) t z ∂density f) +
      ∫ z, dforce (fun z => (ψ ∘ relative) (t,z)) (G t) z ∂density f := by
  have hf := free_int (hψ.comp relative_smooth) hc (ms ν t)
  rw [hν] at hf
  have hr : rate (relativeLaw ν) (relvel G) ψ t =
      ∫ z,adv (kinetic G) (ψ ∘ relative) t z ∂ms ν t := by
    unfold rate relativeLaw
    rw [ProbabilityMeasure.toMeasure_map,(shear_embed t).integral_map]
    exact integral_congr_ae (ae_of_all _ fun z => (relative_test hψ t z).symm)
  rw [hr,hν,forced_split (hψ.comp relative_smooth),integral_add' hf hi]

theorem source_estimate (h : WeightBudget K f C) (hν : ms ν t = density f)
    (hG : ∀ᵐ x, represents K (G t) (rho μ t) x) (hF : ∀ᵐ x, represents K (F t) (rho ν t) x)
    (R : ℝ) (hh : TestBound (ms (relativeLaw μ) t) (ms (relativeLaw ν) t) R) :
    Source (relativeLaw ν) (relvel G) (relvel F) t (2*C*R) := by
  intro ψ hψ hb hs
  obtain ⟨A,ha,h0⟩ := hs
  obtain ⟨hc,hc'⟩ := source_compact ha h0 t
  have hφ : ContDiff ℝ 1 (fun z => (ψ ∘ relative) (t,z)) :=
    ((hψ.comp relative_smooth).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  obtain ⟨hi,hj,he⟩ := force_difference h hφ hc (fun z => hb _ _) hG hF hh
  rw [source_rate hψ hc' hν hi,source_rate hψ hc' hν hj,add_sub_add_left_eq_sub]
  exact he

end KineticRiesz.Impl.LaneA.WeakEnvelope
