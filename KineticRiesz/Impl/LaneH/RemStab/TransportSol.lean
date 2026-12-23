module

public import KineticRiesz.Impl.LaneH.RemStab.Transport
public import KineticRiesz.Frozen.Shared.IsPerturbedRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlowExt

/-! # Lane H checked helper: rem:stability node RS3a (perturbed solutions are transported by their flow)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: RS9 (`rem_stability_cutoff_support`).
`perturbed_comp_flow`: for `F` with `IsPerturbedRieszSol s κ G f₀ a b F` and a characteristic flow `Ψ` from time `0`
(`IsSmoothCharFlowExt s κ G F a b Ψ`), `F t (Ψ t w) = f₀ w` on `[a,b]`. `curve_perturbed_eq` is the same for any
integral curve: `F t (γ t) = F u (γ u)`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set KineticRiesz

variable {d : ℕ}

theorem perturbed_bounds {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ}
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) :
    ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ y, ‖fderiv ℝ (F t) y‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 (F t) y‖ ≤ M := by
  obtain ⟨C, hC⟩ := hF.decay 2 0
  refine ⟨C, fun t ht y => ⟨?_, ?_⟩⟩
  · have := hC t ht y 1 (by norm_num)
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at this
  · have := hC t ht y 2 le_rfl
    rwa [pow_zero, one_mul] at this

/-- Any integral curve of the perturbed characteristic field carries constant values of `F`. -/
theorem curve_perturbed_eq {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ}
    {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) {γ : ℝ → Phase d}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ
      ((γ t).2, κ • rieszFieldSmooth s (F t) (γ t).1 + G t (γ t).1) (Icc a b) t) :
    ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, F u (γ u) = F u' (γ u') := by
  obtain ⟨M, hM⟩ := perturbed_bounds hF
  refine eq_along_of_space (E := fun t z => (z.2, κ • rieszFieldSmooth s (F t) z.1 + G t z.1))
    (M1 := M) (M2 := M) (fun t ht => (hF.smooth_space t ht).of_le (WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)))
    (fun t ht y => (hM t ht y).1) (fun t ht y => (hM t ht y).2) (fun y => ?_) hF.equation hγ
  exact hF.continuous.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, mem_univ _⟩

/-- RS3a: `F t (Ψ t w) = f₀ w`. -/
theorem perturbed_comp_flow {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F)
    {Ψ : ℝ → Phase d → Phase d} (hΨ : IsSmoothCharFlowExt s κ G F a b Ψ) :
    ∀ t ∈ Icc a b, ∀ w, F t (Ψ t w) = f₀ w := by
  intro t ht w
  have := curve_perturbed_eq hF (γ := fun u => Ψ u w) (fun u hu => hΨ.2 w u hu) t ht 0 h0
  rw [this, hΨ.1 w, hF.initial]

end KineticRiesz.Impl.LaneH.RemStab
