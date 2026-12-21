module

public import KineticRiesz.Impl.LaneC.ContigDefs


set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneC.Contig

abbrev cor_contig_type : Prop :=
  ∀ {d : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) / 2)
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hρ : ∃ Mρ : ℝ≥0∞, Mρ < ∞ ∧ ∀ᵐ x : Pos d, spatialDensityL f₀ x ≤ Mρ)
    (hlog : s = 0 → ∃ R : ℝ, ∀ᵐ x : Pos d, R < ‖x‖ → spatialDensityL f₀ x = 0)
    (β : ℕ → ℝ) (B : ℝ) (hβ : ∀ N, 0 ≤ β N ∧ β N ≤ B),
    (ContiguousTo (fun N => modGibbs s f₀ N (β N)) (prodLaw f₀) ∧
      ContiguousTo (prodLaw f₀) (fun N => modGibbs s f₀ N (β N))) ∧
    ∀ t : ℝ, ∀ ht : 0 ≤ t,
      (∀ N : ℕ,
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩) (prodLaw f₀ N) ∧
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩)
          (modGibbs s f₀ N (β N))) ∧
      ∀ μ : Measure (Phase d), IsProbabilityMeasure μ →
      (IsChaoticM (fun N => lawAt (odeField s 1) t (prodLaw f₀ N) ⟨t, ht, le_rfl⟩) μ ↔
       IsChaoticM (fun N => lawAt (odeField s 1) t (modGibbs s f₀ N (β N)) ⟨t, ht, le_rfl⟩) μ)

end KineticRiesz.Impl.LaneC.Contig
