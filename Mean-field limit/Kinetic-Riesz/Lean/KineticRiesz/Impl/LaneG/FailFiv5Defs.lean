module

public import KineticRiesz.Impl.LaneG.FailEntUpper

/-!
# th:failure (iv), Fiv5 (sec:logpair): the one-pair marginal (lane F, shared definitions)

Source l.6500-6505: "the law of a complete pair and one member of each of `k-2` other prescribed pairs".
The canonical label choice: both members of group `0` (labels `0, 1`), then member `0` of groups
`1, …, k-2` (labels `2, …, k-1`). Group convention: `grpOf (finProdFinEquiv (a, i)) = i` (frozen `grpConfig`).
The marginal is taken of the unpermuted endpoint mixture `failMix` (`failLaw = symmLaw failMix`).
Definitions only. Author F; reviewer B. Consumers: Fiv5 sub-nodes 5a, 5g, 5h (FIV5_IFACES).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

theorem two_le_grpSize (d : ℕ) : 2 ≤ grpSize d := by
  unfold grpSize
  split <;> omega

/-- Labels of the one-pair pattern: `i < 2` ↦ member `i` of group `0`; `i ≥ 2` ↦ member `0` of group `i - 1`. -/
def onePairIdx {m n k : ℕ} (hm : 2 ≤ m) (hk : k ≤ n) (i : Fin k) : Fin (m * n) :=
  if h : i.val < 2 then
    finProdFinEquiv (⟨i.val, by omega⟩, ⟨0, by have := i.isLt; omega⟩)
  else finProdFinEquiv (⟨0, by omega⟩, ⟨i.val - 1, by have := i.isLt; omega⟩)

/-- The one-pair marginal of the endpoint mixture (source l.6503-6505). -/
def onePairMarg (δ : FailData d) (j : ℕ) (lam : ℝ) (n k : ℕ) (hk : k ≤ n) : Measure (Config d k) :=
  (failMix δ 0 j lam n).map fun Z (i : Fin k) => Z (onePairIdx (two_le_grpSize d) hk i)

end KineticRiesz.Impl.LaneG.FailEnt
