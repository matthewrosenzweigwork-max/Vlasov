module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Impl.LaneD.RegularAvgCutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # lem:packet section 0: the ONE shared definition file of the packet lanes (LANES 71)
Author: Lane N (Haiku 5.5), 2026-12-15. Plan: Workers/H/notes/P12_P16_SPLIT.txt, section 0 with amendments 1-3.
Definitions only, no theorems. Each definition is `@[expose]` (the campaign convention for definitions whose
bodies are used across module boundaries, as in `rieszPotential` and `RegularAvg.cut`).
* `CkB k K f`: `f` is `C^k` and `‖iteratedFDeriv ℝ j f x‖ ≤ K` for all `j ≤ k` and all `x`. The codomain is generic
  (real-valued in S-B3, operator-valued in S-B1), so the bound is never vacuous (`iteratedFDeriv` is junk off `C^j`).
* `Bent B l i ξ = ⟪e_l, B ξ e_i⟫` with `e_j = EuclideanSpace.single j 1` (matrix-entry convention).
* `Tmap B i F ξ = Σ_l ∂_{e_l} (Bent B l i · F) ξ` (the operator `T_i` of S-B3; not section 0 text, shared per LANES 71).
* `nearPart s r = cut r · g_s` (g₁) and `farPart s r = (1 - cut r) · g_s` (g₂), with `g_s = rieszPotential s` and
  `cut = KineticRiesz.Impl.LaneD.RegularAvg.cut`. Both `g_s` and `cut` are referenced from frozen or staged files, not redefined.
Not defined here, by design (see Workers/N/SECTION0_DIFF.txt): the integral convention, `∂_l` (written inline as `fderiv`),
`a(u)`, the conformal system and `BH(M, u*)` (their consumers are not yet built; the disposition is for H to approve). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

variable {d : ℕ}

/-- `CkB k K f`: `f` is `C^k` and every derivative of order `j ≤ k` is bounded by `K` (plan section 0, amended 1). -/
@[expose] def CkB (k : ℕ) (K : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Pos d → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ j ≤ k, ∀ x : Pos d, ‖iteratedFDeriv ℝ j f x‖ ≤ K

/-- Matrix-entry convention (plan section 0, amended 1): `Bent B l i ξ = ⟪e_l, B ξ e_i⟫`, `e_j = EuclideanSpace.single j 1`. -/
@[expose] noncomputable def Bent (B : Pos d → (Pos d →L[ℝ] Pos d)) (l i : Fin d) (ξ : Pos d) : ℝ :=
  inner ℝ (EuclideanSpace.single l (1 : ℝ) : Pos d) (B ξ (EuclideanSpace.single i (1 : ℝ)))

/-- `T_i F ξ = Σ_l ∂_{e_l} (B_{li} F) ξ` (the S-B3 definition of `T B i F`; shared here per LANES 71). -/
@[expose] noncomputable def Tmap (B : Pos d → (Pos d →L[ℝ] Pos d)) (i : Fin d) (F : Pos d → ℝ) :
    Pos d → ℝ :=
  fun ξ => ∑ l : Fin d, fderiv ℝ (fun x => Bent B l i x * F x) ξ (EuclideanSpace.single l (1 : ℝ))

/-- Near part `g₁ = cut r · g_s` (plan section 0). -/
@[expose] noncomputable def nearPart (s r : ℝ) : Pos d → ℝ :=
  fun z => KineticRiesz.Impl.LaneD.RegularAvg.cut r z * rieszPotential s z

/-- Far part `g₂ = (1 - cut r) · g_s` (plan section 0). -/
@[expose] noncomputable def farPart (s r : ℝ) : Pos d → ℝ :=
  fun z => (1 - KineticRiesz.Impl.LaneD.RegularAvg.cut r z) * rieszPotential s z

end KineticRiesz.Impl.LaneN.Packet

end
