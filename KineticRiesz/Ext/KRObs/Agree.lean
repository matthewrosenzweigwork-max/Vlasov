module
public import KineticRiesz.Ext.KRObs.Inverse
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}


def equalOn (I : Finset (Fin d)) (x y x' y' : Pos d) : Prop :=
  (∀ j : Fin d, j.val = d - 1 ∨ j ∉ I → x j = x' j) ∧
  (∀ j : Fin d, j.val = d - 1 ∨ j ∈ I → y j = y' j)

def agree (V : Bool) (I : Finset (Fin d)) (z y : Duo d) : Prop :=
  if V then z.1.1 = y.1.1 ∧ z.2.1 = y.2.1 ∧ equalOn I z.1.2 z.2.2 y.1.2 y.2.2
  else z.1.2 = y.1.2 ∧ z.2.2 = y.2.2 ∧ equalOn I z.1.1 z.2.1 y.1.1 y.2.1

theorem equal_exact (I : Finset (Fin d)) (x y a b : Pos d)
    (h : ∀ j : Fin d, j.val = d-1 → (x - a) j = (y - b) j) :
    equalOn I x y (mix I (x - a) (y - b) + a) (mix I (x - a) (y - b) + b) := by
  constructor
  · intro j hj
    by_cases hi : j ∈ I
    · have e := h j (hj.resolve_right (by exact fun H => H hi))
      simp only [mix, PiLp.add_apply, ite_eq_left hi, PiLp.sub_apply] at e ⊢
      linarith
    · simp [mix,hi]
  · intro j hj
    by_cases hi : j ∈ I
    · simp [mix,hi]
    · have e := h j (hj.resolve_right hi)
      simp only [mix, PiLp.add_apply, ite_eq_right hi, PiLp.sub_apply] at e ⊢
      linarith

theorem agree_recover (V : Bool) (I : Finset (Fin d)) {z : Duo d}
    (hv : lastCoord z.1.2 - lastCoord z.2.2 ≠ 0)
    (ht : tau z ≠ 0) : agree V I z (broken 1 (recover V I z)) := by
  cases V
  · simp only [agree,recover,broken,Bool.false_eq_true,↓reduceIte,half_diff,
      half_sub_diff,one_mul,true_and]
    exact equal_exact _ _ _ _ _ (fun j => axis_eq hv)
  let t := tau z
  let w := t⁻¹ • diff z.1.1 z.2.1
  let P := mix I (z.1.2 - w) (z.2.2 + w)
  have hw : t • w = diff z.1.1 z.2.1 := smul_inv_smul₀ ht _
  have e (j : Fin d) (hj : j.val = d - 1) :
      (z.1.2 - w) j = (z.2.2 - -w) j := by
    have hm := axis_eq hv hj
    have hn := congrArg (fun U : Pos d => U.ofLp j) hw
    simp only [diff,PiLp.smul_apply,PiLp.sub_apply,PiLp.neg_apply,smul_eq_mul] at hm hn ⊢
    apply mul_left_cancel₀ (show t ≠ 0 from ht)
    change (z.1.1 j - t * z.1.2 j) = z.2.1 j - t * z.2.2 j at hm
    linarith
  have H := equal_exact I _ _ _ _ e
  rw [sub_neg_eq_add,← sub_eq_add_neg] at H
  change z.1.1 = (half z.1.1 z.2.1 - t • P) + (1 * t) • (P+w) ∧
    z.2.1 = (half z.1.1 z.2.1 - t • P) + (1 * t) • (P-w) ∧
    equalOn I z.1.2 z.2.2 (P+w) (P-w)
  rw [one_mul,smul_add,smul_sub,hw]
  exact ⟨by unfold half diff; module, by unfold half diff; module, H⟩

theorem equalOn_last {I : Finset (Fin d)} {x y x' y' : Pos d}
    (h : equalOn I x y x' y') :
    lastCoord x = lastCoord x' ∧ lastCoord y = lastCoord y' := by
  unfold lastCoord
  constructor <;> apply Finset.sum_congr rfl <;> intro j _ <;> split
  · exact h.1 _ (.inl ‹_›)
  · rfl
  · exact h.2 _ (.inl ‹_›)
  · rfl

theorem agree_tau {V : Bool} {I : Finset (Fin d)} {z y : Duo d}
    (h : agree V I z y) : tau z = tau y := by
  cases V <;> simp only [agree,Bool.false_eq_true,↓reduceIte] at h <;>
    rw [tau,tau,h.1,h.2.1,(equalOn_last h.2.2).1,(equalOn_last h.2.2).2]

theorem recover_eq {V : Bool} {I : Finset (Fin d)} {z y : Duo d}
    (h : agree V I z y) : recover V I z = recover V I y := by
  have ht := agree_tau h
  cases V <;> simp only [agree,Bool.false_eq_true,↓reduceIte] at h <;>
    simp only [recover,Bool.false_eq_true,↓reduceIte,ht,h.1,h.2.1]
  · congr 1; ext j; simp only [mix, WithLp.ofLp_toLp,PiLp.sub_apply]
    split
    · rw [h.2.2.2 _ (.inr ‹_›)]
    · rw [h.2.2.1 _ (.inr ‹_›)]
  · have H (w : Pos d) : mix I (z.1.2 - w) (z.2.2 + w) = mix I (y.1.2 - w) (y.2.2 + w) := by
      ext j
      simp only [mix, WithLp.ofLp_toLp,PiLp.sub_apply,PiLp.add_apply]
      split
      · rw [h.2.2.2 _ (.inr ‹_›)]
      · rw [h.2.2.1 _ (.inr ‹_›)]
    rw [H]
end KRObs
