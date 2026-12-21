module

public import KineticRiesz.Impl.LaneV.FlowSepChart

/-!
# [FLOW-CD] v2 definitions: the enlarged chart set with the cap clause (lane V, PRD-82)

`fiv5SEc` = `fiv5SE` plus the three clauses of `fiv5SIn` that the chart derivatives need uniformly:
`‖c‖ = 1`, `c ⊥ e_σ` (`c = pr.2.2`), and the quantitative cap `‖w/‖w‖ − e_σ‖ ≤ 3/4` (`fiv5SIn` has `1/2`).
Shared definition for V5b (lane VA), V6, V8a, V8 (FLOWCD_D_SPLIT_v2). Definitions only. Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- The enlarged chart set with the cap clause (structured coordinates). -/
@[expose] def fiv5SEc {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (K' : Set (PairParam d)) (R : ℝ) : Set (Fiv5In d k) :=
  fiv5SE l σ ρ pr K' R ∩
    {z | ‖pr.2.2‖ = 1 ∧ inner ℝ pr.2.2 (capRef d σ) = 0 ∧ ‖‖z.2.1‖⁻¹ • z.2.1 - capRef d σ‖ ≤ 3 / 4}

theorem fiv5SEc_subset {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (K' : Set (PairParam d)) (R : ℝ) :
    fiv5SEc (k := k) l σ ρ pr K' R ⊆ fiv5SE l σ ρ pr K' R :=
  inter_subset_left

end KineticRiesz.Impl.LaneV
