module

public import KineticRiesz.Impl.LaneN.Packet.Section0

/-! # lem:packet section 0b: shared `eV`, `pd`, `pdList` (LANES 75, Section0b)
Author: Lane N (Haiku 5.5), 2026-12-15. Reviewer: H (see Workers/N/REVIEW_REQUEST_SECTION0B.txt).
Byte copy of lane P's `eV`, `pd` and `pdList` with their doc comments, from
Workers/P/impl/KineticRiesz/Impl/LaneP/IbpComp.lean (lines 40-41, 47-49, 51-54; source sha256
c008a213b34b749e121dddb50f498e969d87d8ec528195306b46a719053a24cd at copy time). Verified byte for byte by
Workers/N/scratch/section0b_bytecheck.py.
Definitions only, no theorems. Same namespace as Section0 (KineticRiesz.Impl.LaneN.Packet); Section0 is not edited.
`eV` stays an `abbrev` as in P. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

variable {d : ℕ}

/-- `e_j := EuclideanSpace.single j 1` (plan section 0). -/
noncomputable abbrev eV (j : Fin d) : Pos d := EuclideanSpace.single j (1 : ℝ)

/-- `partial_l f ξ := fderiv ℝ f ξ e_l` (plan section 0). -/
@[expose] noncomputable def pd (l : Fin d) (f : Pos d → ℝ) (ξ : Pos d) : ℝ :=
  fderiv ℝ f ξ (eV l)

/-- `partial_{i_1} ⋯ partial_{i_k}` for the list `[i_1, …, i_k]`. -/
@[expose] noncomputable def pdList : List (Fin d) → (Pos d → ℝ) → Pos d → ℝ
  | [], f => f
  | i :: l, f => pd i (pdList l f)

end KineticRiesz.Impl.LaneN.Packet

end
