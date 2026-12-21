module

public import KineticRiesz.Impl.LaneE.ExistsIsSmoothTruncation

/-! Existence of the smooth force truncations in the tagged-particle fluctuation theorem. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set
namespace KineticRiesz
open Fluct

/-- Every admissible radial cutoff admits a smooth truncation of the given kernel. -/
theorem exists_isSmoothTruncation {d : ℕ} {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ Kl : ℕ → Pos d → Pos d, IsSmoothTruncation K χ Kl :=
  KineticRiesz.Impl.LaneE.exists_isSmoothTruncation hK2 hKb hχ

end KineticRiesz
