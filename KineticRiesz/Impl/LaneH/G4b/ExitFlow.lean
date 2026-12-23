module

public import KineticRiesz.Impl.LaneH.RemStab.PhaseField
public import KineticRiesz.Impl.LaneH.RemStab.TransportSol
public import KineticRiesz.Impl.LaneH.RemStab.GlobalODE
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C4b (flow of a cut-off perturbed solution and the
support representation; l.7758-7762, "This excludes exit by … the support", l.9881-9882)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: C4 (`Exit.lean`), which feeds `Ψ` to clause 3 of
RemStability v5 on a sub-interval `[aj, bj] ∋ 0`.
* `exists_flow_supp`: for a perturbed solution `F` on `[a,b] ∋ 0` with field `χ • G` (`χ` a smooth compactly supported
  cutoff, `G` smooth on `U ⊇ tsupport χ` with bounded `C⁰`, `C¹` norms), there is an `IsSmoothCharFlowExt` `Ψ`, and every
  point of the support of `F t` is `Ψ t w` with `w ∈ tsupport f₀`. This is the `hflow` block of the staged
  `RemStab.SupportCond` (RS9), stated for an arbitrary interval.
* `ref_transport`: along a characteristic flow of a smooth solution, `f t (Φ t w) = f₀ w`; hence `Φ t` maps
  `tsupport f₀` into `tsupport (f t)`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.Impl.LaneH.RemStab
open scoped ENNReal NNReal

variable {d : ℕ}

/-- C4b: flow of a cut-off perturbed solution, and support representation through the flow. -/
theorem exists_flow_supp {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {U : Set (Pos d)}
    (hU : IsOpen U) {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) {G : ℝ → Pos d → Pos d} {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b)
    (hGx : ∀ t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G t) U)
    (hGt : ∀ x ∈ U, Continuous (fun t => G t x))
    (hGbd : ∀ k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G t) x‖ ≤ C)
    {f₀ : Phase d → ℝ} {F : ℝ → Phase d → ℝ}
    (hP : IsPerturbedRieszSol s κ (fun t x => χ x • G t x) f₀ a b F) :
    ∃ Ψ : ℝ → Phase d → Phase d, IsSmoothCharFlowExt s κ (fun t x => χ x • G t x) F a b Ψ ∧
      ∀ t ∈ Icc a b, ∀ z, F t z ≠ 0 → ∃ w ∈ tsupport f₀, Ψ t w = z := by
  obtain ⟨A, B, hA, hB, hcut⟩ := cutoff_smul_lipschitz hU hχ hχc hχU
  obtain ⟨C0, hC0⟩ := hGbd 0
  obtain ⟨C1, hC1⟩ := hGbd 1
  have hHL : ∀ t ∈ Icc a b, LipschitzWith (A * max C1 0 + B * max C0 0).toNNReal
      (fun x => χ x • G t x) := fun t ht =>
    hcut (G t) (max C0 0) (max C1 0) (le_max_right _ _) (le_max_right _ _) (hGx t)
      (fun x hx => by
        have := hC0 t ht x hx
        rw [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _))
      (fun x hx => by
        have := hC1 t ht x hx
        rw [norm_iteratedFDeriv_one] at this
        exact this.trans (le_max_left _ _))
  have hHc : ∀ x, ContinuousOn (fun t => χ x • G t x) (Icc a b) := by
    intro x
    by_cases hx : x ∈ U
    · exact ((continuous_const (y := χ x)).smul (hGt x hx)).continuousOn
    · have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχU h)
      simp only [this, zero_smul]
      exact continuousOn_const
  obtain ⟨K, hKL, hKc⟩ := perturbed_phaseField (H := fun t x => χ x • G t x) hs hP hHL hHc
  choose Ψ0 hΨ00 hΨ0 using fun w => exists_sol hKL hKc h0 w
  refine ⟨fun t w => Ψ0 w t, ⟨hΨ00, fun w t ht => hΨ0 w t ht⟩, fun t ht z hz => ?_⟩
  obtain ⟨γ, hγt, hγ⟩ := exists_sol hKL hKc ht z
  refine ⟨γ 0, subset_tsupport _ ?_, ?_⟩
  · have := curve_perturbed_eq hP hγ t ht 0 h0
    rw [Function.mem_support, ← hP.initial, ← this, hγt]
    exact hz
  · have := sol_unique hKL (hΨ0 (γ 0)) hγ h0 (hΨ00 _) ht
    simp only
    rw [this, hγt]

/-- C4b: transport of the data along a characteristic flow of a smooth solution. -/
theorem ref_transport {s κ : ℝ} {f₀ : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s κ f a b Φ) (h0 : (0 : ℝ) ∈ Icc a b) :
    ∀ t ∈ Icc a b, ∀ w, f t (Φ t w) = f₀ w := by
  have hP := perturbed_of_smooth hf
  have hΦ' : IsSmoothCharFlowExt s κ (fun _ _ => 0) f a b Φ := hΦ
  intro t ht w
  have h := curve_perturbed_eq hP (γ := fun u => Φ u w) (fun u hu => hΦ'.2 w u hu) t ht 0 h0
  rw [h, hΦ'.1 w, hP.initial]

/-- C4b: `Φ t` maps `tsupport f₀` into `tsupport (f t)`. -/
theorem ref_tsupport {s κ : ℝ} {f₀ : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s κ f a b Φ) (h0 : (0 : ℝ) ∈ Icc a b)
    (hΦc : ∀ t ∈ Icc a b, Continuous (Φ t)) :
    ∀ t ∈ Icc a b, ∀ w ∈ tsupport f₀, Φ t w ∈ tsupport (f t) := by
  intro t ht w hw
  have hsub : Function.support f₀ ⊆ Φ t ⁻¹' tsupport (f t) := by
    intro x hx
    simp only [mem_preimage]
    refine subset_tsupport _ ?_
    rw [Function.mem_support, ref_transport hf hΦ h0 t ht x]
    exact hx
  exact closure_minimal hsub ((isClosed_tsupport _).preimage (hΦc t ht)) hw

end KineticRiesz.Impl.LaneH.G4b
