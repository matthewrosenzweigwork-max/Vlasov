module
public import KineticRiesz.Ext.KRObs.Array
public import KineticRiesz.Ext.KRObs.Perturb
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

abbrev Noise (d : ℕ) := Fin d → ℝ
def part (_I : Finset (Fin d)) (m : Fin d → Prop) [DecidablePred m] (r : Noise d) : Pos d :=
  WithLp.toLp 2 (fun j => if j.val ≠ d-1 ∧ m j then r j else 0)

def kick (V : Bool) (I : Finset (Fin d)) (r : Noise d) : Duo d :=
  let a := part I (· ∈ I) r
  let b := part I (· ∉ I) r
  if V then ((0,a),(0,b)) else ((a,0),(b,0))

def readNoise (V : Bool) (z : Duo d) (a : ℝ) : Noise d :=
  fun j => if j.val = d-1 then a else select V z.1 j + select V z.2 j

def decode (V : Bool) (I : Finset (Fin d)) (q : Duo d × ℝ) : Active d × Noise d :=
  let p := recover V I q.1
  (p,readNoise V (q.1 - broken 1 p) q.2)

theorem noise_kick (V : Bool) (I : Finset (Fin d)) (r : Noise d)
    {j : Fin d} (hj : j.val = d-1) : readNoise V (kick V I r) (r j) = r := by
  funext i
  by_cases hi : i.val = d-1
  · have : i = j := Fin.ext (hi.trans hj.symm)
    subst i; simp [readNoise,hj]
  by_cases h : i ∈ I <;> cases V <;> simp [readNoise,hi,h,kick,select,part]

theorem kick_agree (V : Bool) (I : Finset (Fin d)) (z : Duo d) (r : Noise d) :
    agree V I z (z + kick V I r) := by
  have he (x y : Pos d) : equalOn I x y (x + part I (· ∈ I) r) (y + part I (· ∉ I) r) := by
    constructor
    · rintro j (h|h) <;> simp [part,h]
    rintro j (h|h) <;> simp [part,h]
  cases V <;> simp only [agree,kick,Bool.false_eq_true,↓reduceIte,Prod.fst_add,Prod.snd_add,
    add_zero,true_and] <;> exact he _ _

theorem decode_kick (V : Bool) (I : Finset (Fin d)) (p : Active d)
    (hp : axial p.2) (r : Noise d) {j : Fin d} (hj : j.val = d-1) :
    decode V I (broken 1 p + kick V I r,r j) = (p,r) := by
  simp only [decode,← recover_eq (kick_agree V I (broken 1 p) r),
    recover_broken _ _ _ hp.1 hp.2,add_sub_cancel_left,noise_kick V I r hj]

theorem pole_kick (V : Bool) (I : Finset (Fin d)) (p : Active d)
    (hp : axial p.2) (r : Noise d) : pole (broken 1 p + kick V I r) := by
  have he := kick_agree V I (broken 1 p) r
  refine ⟨?_,by rw [← agree_tau he];exact (separation hp).2⟩
  have hv := (separation (p := p) hp).1
  cases V <;> simp only [agree,Bool.false_eq_true,↓reduceIte] at he
  · rwa [← he.1,← he.2.1]
  rw [← (equalOn_last he.2.2).1, ← (equalOn_last he.2.2).2];exact hv

theorem cont_kick (V : Bool) (I : Finset (Fin d)) : Continuous (kick V I) := by
  have h (m : Fin d → Prop) [DecidablePred m] : Continuous (part I m) := by
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun j => ?_)
    by_cases H : j.val ≠ d-1 ∧ m j
    · simp [H.1,H.2]; exact (continuous_apply j : Continuous (fun r : Noise d => r j))
    simp only [H,↓reduceIte]
    exact continuous_const
  unfold kick
  cases V <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    exact (Continuous.prodMk (by first | exact h _ | exact continuous_const)
      (by first | exact h _ | exact continuous_const)).prodMk
      (Continuous.prodMk (by first | exact h _ | exact continuous_const)
      (by first | exact h _ | exact continuous_const))
end KRObs
