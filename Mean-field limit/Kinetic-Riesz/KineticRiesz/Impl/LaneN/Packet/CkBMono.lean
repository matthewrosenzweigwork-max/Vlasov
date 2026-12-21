module

public import KineticRiesz.Impl.LaneN.Packet.Section0

/-! # lem:packet section 0 (CkB_mono): monotonicity of CkB in the order k
Author: Lane N (Haiku 5.5), 2026-12-16. Source: Q6(b), note N3 of Amendment 8 (Workers/H/notes/P12_P16_SPLIT.txt).
`CkB 2 K f → CkB k K f` for `k ≤ 2`: the C^k property and the bounds for j ≤ k follow from those for j ≤ 2.
One theorem only. Section0 is not edited. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

theorem CkB_mono {d : ℕ} {k : ℕ} {K : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Pos d → F} (hk : k ≤ 2) (h : CkB 2 K f) : CkB k K f :=
  ⟨h.1.of_le (by exact_mod_cast hk), fun j hj x => h.2 j (hj.trans hk) x⟩

end KineticRiesz.Impl.LaneN.Packet

end
