module

public import KineticRiesz.Impl.LaneH.RemStab.PhaseField
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Lane H checked helper: lem:gavg node G4b-4, cutoff sub-step (discharge of `hχc`, LANES 26)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: `idealMajorant_of_local_stab` (interface 6a8a5e97), where
`hstab` (rem_stability_cutoff v3/v4) is applied in the moving frames. The cutoff `χ` is built here, NOT assumed.
* `isCompact_refSupport`: the reference support `K = closure {(Φ t z).1 | t ∈ [a,b], z ∈ tsupport f₀}` is compact
  (positions stay bounded: staged `RemStab.flow_bdd` with the Lipschitz phase field `RemStab.perturbed_phaseField`).
* `exists_smooth_cutoff`: smooth Urysohn (Mathlib `exists_contDiff_support_eq_eq_one_iff`) for compact `K ⊆ U` open:
  a `C^∞`, compactly supported `χ` with `tsupport χ ⊆ U` and `χ = 1` on an open `V ⊇ K`.
* `exists_cutoff_ref`: the two combined, in exactly the binder shape `hχ, hχU, hχc, hχ1` of `rem_stability_cutoff`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set Filter Topology Metric KineticRiesz
open scoped NNReal

variable {d : ℕ}

/-- The reference support of a smooth solution with compactly supported data is compact. -/
theorem isCompact_refSupport {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f)
    (hcpt : HasCompactSupport f₀) (ha : a ≤ 0) (hb : 0 ≤ b) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s κ f a b Φ) :
    IsCompact (closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x}) := by
  have hΦ' : IsSmoothCharFlowExt s κ (fun _ _ => 0) f a b Φ := hΦ
  obtain ⟨K, hK, -⟩ := RemStab.perturbed_phaseField hs (RemStab.perturbed_of_smooth hf)
    (H := fun _ _ => (0 : Pos d)) (KH := 0) (fun _ _ => LipschitzWith.const 0)
    (fun _ => continuousOn_const)
  obtain ⟨B, hB⟩ := RemStab.flow_bdd (V := fun t (z : Phase d) =>
      (z.2, κ • rieszFieldSmooth s (f t) z.1 + (fun _ _ => (0 : Pos d)) t z.1))
    ha hb hK (Φ := Φ) (fun z t ht => hΦ'.2 z t ht) hΦ'.1 hcpt.isCompact.isBounded
  refine (isBounded_iff_forall_norm_le.2 ⟨B, ?_⟩).isCompact_closure
  rintro x ⟨t, ht, z, hz, rfl⟩
  exact (norm_fst_le _).trans (hB t ht z hz)

/-- Smooth Urysohn for a compact set inside an open set of a finite-dimensional space. -/
theorem exists_smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ tsupport χ ⊆ U ∧ HasCompactSupport χ ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (isOpen_thickening (δ := δ) (E := K))
    (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (by linarith) K)
  have hts : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening δ K
  refine ⟨χ, hχ, hts.trans hδU, (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hts,
    thickening (δ / 2) K, isOpen_thickening, self_subset_thickening hδ2 K, fun x hx => ?_⟩
  exact (hone x).1 (thickening_subset_cthickening _ _ hx)

/-- The cutoff that `rem_stability_cutoff` needs, built for every open `U` containing the reference support. -/
theorem exists_cutoff_ref {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f)
    (hcpt : HasCompactSupport f₀) (ha : a ≤ 0) (hb : 0 ≤ b) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s κ f a b Φ) {U : Set (Pos d)} (hU : IsOpen U)
    (hKU : closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ U) :
    ∃ χ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ tsupport χ ⊆ U ∧ HasCompactSupport χ ∧
      ∃ V : Set (Pos d), IsOpen V ∧
        closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ V ∧ ∀ x ∈ V, χ x = 1 :=
  exists_smooth_cutoff (isCompact_refSupport hs hf hcpt ha hb hΦ) hU hKU

end KineticRiesz.Impl.LaneH.G4b
