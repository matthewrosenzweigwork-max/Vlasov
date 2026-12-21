module

public import KineticRiesz.Impl.LaneG.FailFiv5Defs

/-!
# th:failure (iv), Fiv5: the one-pair marginal for every member pattern (lane F, FIV5_IFACES v3, LANES 69)

Source l.6500-6505: "a complete pair and one member of each of `k-2` other prescribed pairs". The prescribed
member is arbitrary. `failMix` is invariant under group relabelling but not under swapping the members of a group
(G's FIV5_PATTERN_GAP), so the marginal is indexed by a member pattern `a`. Labels `0, 1` are both members of
group `0` (and ignore `a`); label `i ≥ 2` is member `a i` of group `i - 1`. `onePairIdxA_zero`: pattern `0` gives
the R259 `onePairIdx`. Definitions only (plus that rfl lemma). Author F; reviewer B. Consumers: 5a, 5g, 5h.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- Labels of the one-pair pattern with member choice `a`. -/
def onePairIdxA {m n k : ℕ} (hm : 2 ≤ m) (hk : k ≤ n) (a : Fin k → Fin m) (i : Fin k) : Fin (m * n) :=
  if h : i.val < 2 then
    finProdFinEquiv (⟨i.val, by omega⟩, ⟨0, by have := i.isLt; omega⟩)
  else finProdFinEquiv (a i, ⟨i.val - 1, by have := i.isLt; omega⟩)

/-- The one-pair marginal of the endpoint mixture, member pattern `a`. -/
def onePairMargA (δ : FailData d) (j : ℕ) (lam : ℝ) (n k : ℕ) (hk : k ≤ n) (a : Fin k → Fin (grpSize d)) :
    Measure (Config d k) :=
  (failMix δ 0 j lam n).map fun Z (i : Fin k) => Z (onePairIdxA (two_le_grpSize d) hk a i)

theorem onePairIdxA_zero {m n k : ℕ} (hm : 2 ≤ m) (hk : k ≤ n) :
    onePairIdxA hm hk (fun _ => ⟨0, by omega⟩) = onePairIdx hm hk := rfl

end KineticRiesz.Impl.LaneG.FailEnt
