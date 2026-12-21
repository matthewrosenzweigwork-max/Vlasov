module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# th:failure, node F16a: smooth finite partitions of unity with small supports

Consumer: F16 (`sec:smoothing`, l.6744-6750): "the `ψ_j` form a nonnegative smooth finite partition of
unity on the support of `f`, with support diameters at most `ε`".
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set Metric
open scoped Manifold ContDiff

theorem exists_smallPartition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset E) (ψ : t → E → ℝ), (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ j)) ∧
      (∀ j x, 0 ≤ ψ j x) ∧ (∀ x ∈ K, ∑ j, ψ j x = 1) ∧ (∀ x, ∑ j, ψ j x ≤ 1) ∧
      ∀ j, tsupport (ψ j) ⊆ ball (j : E) ε := by
  classical
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover' (fun x _ => ball x ε)
    (fun x _ => ball_mem_nhds x hε)
  let t' : Finset E := t.image Subtype.val
  have hcov' : K ⊆ ⋃ j : t', ball (j : E) ε := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨y.1, Finset.mem_image_of_mem Subtype.val hy⟩, hxy⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun j : t' => ball (j : E) ε) (fun _ => isOpen_ball) hcov'
  refine ⟨t', fun j => φ j, fun j => ?_, fun j x => φ.nonneg j x, fun x hx => ?_, fun x => ?_,
    fun j => hφ j⟩
  · exact contMDiff_iff_contDiff.1 (φ j).contMDiff
  · have := φ.sum_eq_one hx
    rwa [finsum_eq_sum_of_fintype] at this
  · have := φ.sum_le_one x
    rwa [finsum_eq_sum_of_fintype] at this

end KineticRiesz.Impl.LaneG.Failure
