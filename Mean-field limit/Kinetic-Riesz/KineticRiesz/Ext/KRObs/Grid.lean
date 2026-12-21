module
public import KineticRiesz.Ext.KRObs.Agree
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

open KineticRiesz.Impl.LaneG.Round

@[fun_prop] theorem measurable_obs (V : Bool) (I : Finset (Fin d)) (u : ℝ) :
    Measurable (obs V I u) := by
  cases V
  · exact measurable_roundX' _ _
  · exact measurable_roundV' _ _

@[fun_prop] theorem measurable_observe (V : Bool) (I : Finset (Fin d)) (u : ℝ) :
    Measurable (observe V I u) := (measurable_obs V I u).prodMap (measurable_obs V I u)

def select (V : Bool) (z : Phase d) : Pos d := if V then z.2 else z.1

def signOK (z : Duo d) : Prop :=
  0 < lastCoord z.1.2 ∧ lastCoord z.2.2 < 0

def cells (V : Bool) (u : ℝ) (z y : Duo d) : Prop :=
  ∀ j : Fin d, j.val ≠ d-1 →
    ⌊select V z.1 j / u⌋ = ⌊select V y.1 j / u⌋ ∧
    ⌊select V z.2 j / u⌋ = ⌊select V y.2 j / u⌋

theorem agree_signOK {V : Bool} {I : Finset (Fin d)} {z y : Duo d}
    (hz : signOK z) (he : agree V I z y) : signOK y := by
  unfold signOK
  cases V <;> simp only [agree,Bool.false_eq_true,↓reduceIte] at he
  · rwa [← he.1, ← he.2.1]
  · rw [← (equalOn_last he.2.2).1, ← (equalOn_last he.2.2).2]; exact hz

theorem observe_eq {V : Bool} {I : Finset (Fin d)} {u : ℝ} {z y : Duo d}
    (hz : signOK z) (he : agree V I z y) (hc : cells V u z y) :
    observe V I u z = observe V I u y := by
  have hy := agree_signOK hz he
  have h :
      equalOn I (select V z.1) (select V z.2) (select V y.1) (select V y.2) := by
    cases V <;> exact he.2.2
  have hm (j : Fin d) :
      (if j.val ≠ d-1 ∧ j ∈ I then u * ⌊select V z.1 j / u⌋ else select V z.1 j) =
      (if j.val ≠ d-1 ∧ j ∈ I then u * ⌊select V y.1 j / u⌋ else select V y.1 j) := by
    split
    · next e => rw [(hc _ e.1).1]
    · next e => exact h.1 _ (by tauto)
  have hn (j : Fin d) :
      (if j.val ≠ d-1 ∧ j ∉ I then u * ⌊select V z.2 j / u⌋ else select V z.2 j) =
      (if j.val ≠ d-1 ∧ j ∉ I then u * ⌊select V y.2 j / u⌋ else select V y.2 j) := by
    split
    · next e => rw [(hc _ e.1).2]
    · next e => exact h.2 _ (by tauto)
  cases V <;> simp only [agree,Bool.false_eq_true,↓reduceIte] at he <;>
    simp only [observe, obs, Prod.map, Bool.false_eq_true,↓reduceIte,roundX,roundV,Prod.mk.injEq,
      roundedIndex,hz.1.le,hy.1.le,hz.2.not_ge,hy.2.not_ge,iff_true,iff_false,he.1,he.2.1,
      true_and,and_true] <;>
    constructor
  all_goals ext j; first | exact hm j | exact hn j

def clear (u r x : ℝ) : Prop := ∀ n : ℤ, r ≤ |x - n * u|

theorem clear.floor_eq {u r x y : ℝ} (hu : 0 < u) (h : clear u r x) (hy : |y-x| < r) :
    ⌊x/u⌋ = ⌊y/u⌋ := by
  have h₁ := (le_div_iff₀ hu).mp (Int.floor_le (x/u))
  have h₂ := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (x/u))
  have b₁ := h ⌊x/u⌋
  have b₂ := h (⌊x/u⌋ + 1)
  rw [Int.cast_add, Int.cast_one] at b₂
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at b₁
  rw [abs_of_neg (sub_neg.mpr h₂)] at b₂
  rw [abs_lt] at hy
  exact (Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hu).mpr (by linarith),
    (div_lt_iff₀ hu).mpr (by linarith)⟩).symm

end KRObs
