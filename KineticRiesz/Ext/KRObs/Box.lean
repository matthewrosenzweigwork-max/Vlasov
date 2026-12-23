module
public import KineticRiesz.Ext.KRObs.Range
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}


def refineCell (u a x : ℝ) : Set ℝ :=
  let b := ((⌊x/u⌋:ℝ)*u-x)/a
  Ico b (b+u/a)

theorem in_cell {u a x s : ℝ} (hu : 0 < u) (ha : 0 < a) (hs : s ∈ refineCell u a x) :
    |s| ≤ u/a ∧ ⌊x/u⌋ = ⌊(x+a*s)/u⌋ := by
  have h₁ := (le_div_iff₀ hu).mp (Int.floor_le (x/u))
  have h₂ := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (x/u))
  simp only [refineCell, mem_Ico,← add_div, div_le_iff₀ ha, lt_div_iff₀ ha] at hs
  constructor
  · rw [le_div_iff₀ ha, ← abs_of_pos ha, ←abs_mul,abs_le]
    constructor <;> linarith
  rw [eq_comm,Int.floor_eq_iff,le_div_iff₀ hu,div_lt_iff₀ hu]
  constructor <;> linarith

def fibers (V : Bool) (I : Finset (Fin d)) (u h : ℝ) (z : Duo d) (j : Fin d) : Set ℝ :=
  if j.val = d-1 then Ico 0 1 else refineCell u (side V h)
    (if j ∈ I then select V (scaleP h z.1) j else select V (scaleP h z.2) j)

def box (V : Bool) (I : Finset (Fin d)) (u h : ℝ) (z : Duo d) : Set (Noise d) :=
  univ.pi (fibers V I u h z)

theorem box_mass (V : Bool) (I : Finset (Fin d)) (u h : ℝ) (z : Duo d)
    {j : Fin d} (hj : j.val = d-1) :
    volN d (box V I u h z) = ENNReal.ofReal (u/side V h) ^ (d-1) := by
  rw [box,volN,Measure.pi_pi,← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have he : volume (fibers V I u h z j) = 1 := by simp [fibers,hj,Real.volume_Ico]
  rw [he,mul_one]
  have hn : ∀ i ∈ Finset.univ.erase j,
      volume (fibers V I u h z i) = ENNReal.ofReal (u/side V h) := by
    intro i hi
    have hne : i.val ≠ d-1 := fun H => (Finset.mem_erase.mp hi).1 (Fin.ext (H.trans hj.symm))
    simp [fibers,hne,refineCell,Real.volume_Ico]
  rw [Finset.prod_congr rfl hn,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j)]
  simp

theorem side_pos {h : ℝ} (V : Bool) (hh : 0 < h) : 0 < side V h := by
  cases V <;> simp [side,hh]

theorem box_size {V : Bool} {I : Finset (Fin d)} {u h : ℝ} {z : Duo d} {r : Noise d}
    (hu : 0 < u) (hh : 0 < h) (hr : r ∈ box V I u h z) (i : Fin d) (hi : i.val ≠ d-1) :
    |r i| ≤ u/side V h := by
  have H : r i ∈ fibers V I u h z i := mem_univ_pi.mp hr i
  rw [fibers,if_neg hi] at H
  exact (in_cell hu (side_pos V hh) H).1

theorem box_unit {V : Bool} {I : Finset (Fin d)} {u h : ℝ} {z : Duo d} {r : Noise d}
    (hu : 0 < u) (hh : 0 < h) (hr : r ∈ box V I u h z) (ha : u / side V h ≤ 1) :
    ‖r‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  by_cases hj : j.val = d-1
  · have H : r j ∈ fibers V I u h z j := mem_univ_pi.mp hr j
    simp only [fibers,hj,↓reduceIte,mem_Ico] at H
    rw [abs_of_nonneg H.1]
    exact H.2.le
  exact (box_size hu hh hr j hj).trans ha

theorem box_axis {V : Bool} {I : Finset (Fin d)} {u h : ℝ} {z : Duo d} {r : Noise d}
    (hr : r ∈ box V I u h z) {j : Fin d} (hj : j.val = d-1) :
    r j ∈ Ico 0 1 := by
  have H : r j ∈ fibers V I u h z j := mem_univ_pi.mp hr j
  simpa [fibers,hj] using H

theorem box_part {V : Bool} {I : Finset (Fin d)} {u h : ℝ} {z : Duo d} {r : Noise d}
    (hu : 0 < u) (hh : 0 < h) (hr : r ∈ box V I u h z)
    (m : Fin d → Prop) [DecidablePred m] : ‖part I m r‖ ≤ (d+1)*(u/side V h) := by
  let c := u/side V h
  have hc : 0 ≤ c := (div_pos hu (side_pos V hh)).le
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by positivity) hc, ?_⟩
  calc
    _ ≤ ∑ _ : Fin d, c^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖if i.val ≠ d-1 ∧ m i then r i else (0:ℝ)‖ ≤ c
      split
      · next h => exact box_size hu hh hr i h.1
      simpa
    _ = (d:ℝ)*c^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
end KRObs
