import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqABridge
import TerminalFieldCoulomb.Hierarchy.FixedChiCast

/-!
# `hNf` for general levels `k ≤ N` (A52(4), A53; the corresponding source passage)

One `N`-particle density `G s` on `PS N`; at the level `k ≤ N` the omitted labels are
`m = N − k` with `hkm = Nat.add_sub_cancel' hk`, matching `levelNormQ`'s own cast.

* `levelNormQ_eq_integral_cast_clamped`: for `s ∈ [0, t]`, `t ≤ T`, `N_k(s) = levelNormQ` is the
  integral of `u(s) = (P_k H_k(tclamp T s))^q` (`‖·‖^q = (·)^q`, `tclamp_eq`, `dif_pos`).
* `levelNormQ_hNf`: the family form consumed by `barrier_of_fixedChi'` (`u k = 0` for `k > N`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory

/-- **`hNf` at a level `k ≤ N`** (A53): `m := N − k`, `hkm := Nat.add_sub_cancel' hk`. -/
theorem levelNormQ_eq_integral_cast_clamped {N : ℕ} {Gp : Space → ℝ} (hGp0 : ∀ x, 0 ≤ Gp x)
    {q T t : ℝ} (htT : t ≤ T) {G : ℝ → Existence.PS N → ℝ}
    (hG0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ G s z) {w : ℝ → Phase1 → ℝ}
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {k : ℕ} (hk : k ≤ N) :
    ∀ s ∈ Icc 0 t, levelNormQ N Gp q (G s) (w s) k =
      ∫ Z, (retWeight N Gp Z * markedMarginalCast k (N - k) (Nat.add_sub_cancel' hk)
        (G (tclamp T s)) (w (tclamp T s)) Z) ^ q := by
  intro s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
  rw [tclamp_eq hsT]
  exact levelNormQ_eq_rpow hGp0 (hG0 s hsT) (hw0 s hsT) (Nat.add_sub_cancel' hk)

/-- **`hNf` in the family form of `barrier_of_fixedChi'`**: `Nf j s = levelNormQ N … j` and
`u k s = (P_k H_k(tclamp T s))^q` for `k ≤ N` (and `0` above `N`). -/
theorem levelNormQ_hNf {N : ℕ} {Gp : Space → ℝ} (hGp0 : ∀ x, 0 ≤ Gp x)
    {q T t : ℝ} (htT : t ≤ T) {G : ℝ → Existence.PS N → ℝ}
    (hG0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ G s z) {w : ℝ → Phase1 → ℝ}
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) :
    ∀ k ≤ N, ∀ s ∈ Icc 0 t, levelNormQ N Gp q (G s) (w s) k =
      ∫ Z : Fin k → Phase1, (if hk : k ≤ N then
        (retWeight N Gp Z * markedMarginalCast k (N - k) (Nat.add_sub_cancel' hk)
          (G (tclamp T s)) (w (tclamp T s)) Z) ^ q else 0) := by
  intro k hk s hs
  simp only [hk, ↓reduceDIte]
  exact levelNormQ_eq_integral_cast_clamped hGp0 htT hG0 hw0 hk s hs

/-- `hnn` of `barrier_of_fixedChi'` for `Nf j s = levelNormQ N … j`. -/
theorem levelNormQ_hnn {N : ℕ} {Gp : Space → ℝ} {q t : ℝ} {G : ℝ → Existence.PS N → ℝ}
    {w : ℝ → Phase1 → ℝ} :
    ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ levelNormQ N Gp q (G s) (w s) j :=
  fun j _ _ => levelNormQ_nonneg j

/-- `htop` of `barrier_of_fixedChi'` for `Nf j s = levelNormQ N … j`. -/
theorem levelNormQ_htop {N : ℕ} {Gp : Space → ℝ} {q t : ℝ} {G : ℝ → Existence.PS N → ℝ}
    {w : ℝ → Phase1 → ℝ} :
    ∀ j, N < j → ∀ s ∈ Icc 0 t, levelNormQ N Gp q (G s) (w s) j = 0 :=
  fun _ hj _ _ => levelNormQ_of_lt hj

end TerminalFieldCoulomb.Hierarchy
