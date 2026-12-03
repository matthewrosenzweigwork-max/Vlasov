import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedLevels
import TerminalFieldCoulomb.Hierarchy.MarkedFubini

/-!
# `H_{k+1}`, `H_{k+2}` as marked marginals of level `k + 1`, `k + 2` (node `cmp_marked_eq`, A34(i))

`markedMarginal1 k m G w Z_k z` and `markedMarginal2 k m G w Z_k z z'` (the levels `H_{k+1}`,
`H_{k+2}` of eq:marked used in `J_i, S_1, S_2, S_3`, with the newly retained labels the first
omitted ones) are the general-level marked marginals `markedMarginalCast (k+1) m` resp.
`markedMarginalCast (k+2) m` of the same `G_N` at `Z_{k+1} = (Z_k, z)` resp.
`Z_{k+2} = (Z_k, z, z')` (`Fin.snoc`).  Only the particle-number cast `k+1+m = k+(m+1)` is
involved; no label is permuted.
-/

namespace TerminalFieldCoulomb.Hierarchy

open TerminalFieldCoulomb.Existence

variable {k m : ℕ}

theorem castPS_fst {n n' : ℕ} (h : n = n') (z : PS n) (i : Fin n') :
    (castPS h z).1 i = z.1 (Fin.cast h.symm i) := by
  subst h; rfl

theorem castPS_snd {n n' : ℕ} (h : n = n') (z : PS n) (i : Fin n') :
    (castPS h z).2 i = z.2 (Fin.cast h.symm i) := by
  subst h; rfl

theorem markSplit_symm_castAdd (A : Fin k → Phase1) (B : Fin m → Phase1) (i : Fin k) :
    (((markSplit k m).symm (A, B)).1 (Fin.castAdd m i),
      ((markSplit k m).symm (A, B)).2 (Fin.castAdd m i)) = A i := by
  rw [← retProj_apply, retProj_markSplit_symm]

theorem markSplit_symm_natAdd (A : Fin k → Phase1) (B : Fin m → Phase1) (j : Fin m) :
    (((markSplit k m).symm (A, B)).1 (Fin.natAdd k j),
      ((markSplit k m).symm (A, B)).2 (Fin.natAdd k j)) = B j := by
  rw [← omProj_apply, omProj_markSplit_symm]

theorem eq_of_label {n : ℕ} {y y' : PS n} (h : ∀ i, (y.1 i, y.2 i) = (y'.1 i, y'.2 i)) :
    y = y' :=
  Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))

theorem castPS_markSplit_symm_one (h : k + 1 + m = k + (m + 1)) (Z : Fin k → Phase1)
    (z : Phase1) (Z'' : Fin m → Phase1) :
    castPS h ((markSplit (k + 1) m).symm (Fin.snoc Z z, Z'')) =
      (markSplit k (m + 1)).symm (Z, Fin.cons z Z'') := by
  refine eq_of_label fun i => ?_
  rw [castPS_fst, castPS_snd]
  induction i using Fin.addCases with
  | left i =>
    rw [markSplit_symm_castAdd,
      show Fin.cast h.symm (Fin.castAdd (m + 1) i) = Fin.castAdd m (Fin.castSucc i) from
        Fin.ext rfl, markSplit_symm_castAdd, Fin.snoc_castSucc]
  | right j =>
    rw [markSplit_symm_natAdd]
    cases j using Fin.cases with
    | zero =>
      rw [show Fin.cast h.symm (Fin.natAdd k (0 : Fin (m + 1))) = Fin.castAdd m (Fin.last k) from
        Fin.ext (by simp), markSplit_symm_castAdd, Fin.snoc_last, Fin.cons_zero]
    | succ j =>
      rw [show Fin.cast h.symm (Fin.natAdd k j.succ) = Fin.natAdd (k + 1) j from
        Fin.ext (by simp; omega), markSplit_symm_natAdd, Fin.cons_succ]

theorem castPS_markSplit_symm_two (h : k + 2 + m = k + (m + 2)) (Z : Fin k → Phase1)
    (z z' : Phase1) (Z'' : Fin m → Phase1) :
    castPS h ((markSplit (k + 2) m).symm (Fin.snoc (Fin.snoc Z z) z', Z'')) =
      (markSplit k (m + 2)).symm (Z, Fin.cons z (Fin.cons z' Z'')) := by
  refine eq_of_label fun i => ?_
  rw [castPS_fst, castPS_snd]
  induction i using Fin.addCases with
  | left i =>
    rw [markSplit_symm_castAdd,
      show Fin.cast h.symm (Fin.castAdd (m + 2) i) = Fin.castAdd m (Fin.castSucc (Fin.castSucc i))
        from Fin.ext rfl, markSplit_symm_castAdd, Fin.snoc_castSucc, Fin.snoc_castSucc]
  | right j =>
    rw [markSplit_symm_natAdd]
    cases j using Fin.cases with
    | zero =>
      rw [show Fin.cast h.symm (Fin.natAdd k (0 : Fin (m + 2))) =
          Fin.castAdd m (Fin.castSucc (Fin.last k)) from Fin.ext (by simp),
        markSplit_symm_castAdd, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero]
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        rw [show Fin.cast h.symm (Fin.natAdd k (0 : Fin (m + 1)).succ) =
            Fin.castAdd m (Fin.last (k + 1)) from Fin.ext (by simp),
          markSplit_symm_castAdd, Fin.snoc_last, Fin.cons_succ, Fin.cons_zero]
      | succ j =>
        rw [show Fin.cast h.symm (Fin.natAdd k j.succ.succ) = Fin.natAdd (k + 2) j from
          Fin.ext (by simp; omega), markSplit_symm_natAdd, Fin.cons_succ, Fin.cons_succ]

/-- **`H_{k+1}(Z_k, z)` is the level-`(k+1)` marked marginal at `(Z_k, z)`** (A34(i)). -/
theorem markedMarginal1_eq_cast (G : PS (k + (m + 1)) → ℝ) (w : Phase1 → ℝ)
    (Z : Fin k → Phase1) (z : Phase1) :
    markedMarginal1 k m G w Z z =
      markedMarginalCast (k + 1) m (by omega) G w (Fin.snoc Z z) := by
  unfold markedMarginal1 markedMarginalCast markedMarginal
  simp only [castPS_markSplit_symm_one]

/-- **`H_{k+2}(Z_k, z, z')` is the level-`(k+2)` marked marginal at `(Z_k, z, z')`** (A34(i)). -/
theorem markedMarginal2_eq_cast (G : PS (k + (m + 2)) → ℝ) (w : Phase1 → ℝ)
    (Z : Fin k → Phase1) (z z' : Phase1) :
    markedMarginal2 k m G w Z z z' =
      markedMarginalCast (k + 2) m (by omega) G w (Fin.snoc (Fin.snoc Z z) z') := by
  unfold markedMarginal2 markedMarginalCast markedMarginal
  simp only [castPS_markSplit_symm_two]

end TerminalFieldCoulomb.Hierarchy
