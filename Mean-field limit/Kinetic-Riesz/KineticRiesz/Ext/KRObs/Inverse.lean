module
public import KineticRiesz.Ext.KRObs.Block
public import KineticRiesz.LaneG.RoundObsScale
public import Mathlib.Tactic.Module
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}


@[simp] theorem mix_same (I : Finset (Fin d)) (x : Pos d) : mix I x x = x := by
  ext j
  simp [mix]

@[simp] theorem half_diff (x y : Pos d) : half x y + diff x y = x := by unfold half diff; module
@[simp] theorem half_sub_diff (x y : Pos d) : half x y - diff x y = y := by unfold half diff; module

theorem tau_broken (p : Active d) (hw : lastCoord p.2.2.1 ≠ 0) :
    tau (broken 1 p) = p.2.2.2 := by
  have add (x y : Pos d) : lastCoord (x + y) = lastCoord x + lastCoord y := by
    simp [lastCoord, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; split <;> simp
  have sub (x y : Pos d) : lastCoord (x - y) = lastCoord x - lastCoord y := by
    simp [lastCoord, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; split <;> simp
  simp only [tau, broken, add, sub, KineticRiesz.Impl.LaneG.Round.lastCoord_smul, one_mul]
  apply (div_eq_iff (by intro H; apply hw; linarith)).mpr
  ring

theorem recover_broken (V : Bool) (I : Finset (Fin d)) (p : Active d)
    (hw : lastCoord p.2.2.1 ≠ 0) (ht : p.2.2.2 ≠ 0) :
    recover V I (broken 1 p) = p := by
  rw [recover, tau_broken p hw]
  rcases p with ⟨C,P,w,t⟩
  change t ≠ 0 at ht
  cases V
  · simp only [Bool.false_eq_true, ↓reduceIte, broken, one_mul, add_sub_cancel_right,
      mix_same, Prod.mk.injEq, true_and, and_true]
    unfold half diff
    constructor <;> module
  · have ha : t⁻¹ • diff (C + t • (P+w)) (C + t • (P-w)) = w := by
      rw [show diff (C + t • (P+w)) (C + t • (P-w)) = t • w by unfold diff; module]
      exact inv_smul_smul₀ ht _
    simp only [↓reduceIte, broken, one_mul, ha, add_sub_cancel_right, sub_add_cancel,
      mix_same, Prod.mk.injEq, and_true]
    unfold half
    module

theorem last_eq {j : Fin d} (hj : j.val = d - 1) (v : Pos d) : lastCoord v = v j := by
  simp [lastCoord, show ∀ i : Fin d, i.val = d-1 ↔ i = j from fun i => by rw [← hj, Fin.ext_iff]]

theorem axis_eq {z : Duo d} (hv : lastCoord z.1.2 - lastCoord z.2.2 ≠ 0)
    {j : Fin d} (hj : j.val = d-1) :
    (z.1.1 - tau z • z.1.2) j = (z.2.1 - tau z • z.2.2) j := by
  have h := div_mul_cancel₀ (lastCoord z.1.1 - lastCoord z.2.1) hv
  change tau z * _ = _ at h
  rw [last_eq hj z.1.2, last_eq hj z.2.2, last_eq hj z.1.1, last_eq hj z.2.1] at h
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

end KRObs
