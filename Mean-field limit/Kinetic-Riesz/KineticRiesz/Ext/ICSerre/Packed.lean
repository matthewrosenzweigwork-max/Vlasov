module
public import KineticRiesz.Ext.ICSerre.Sum
public import KineticRiesz.Ext.ICMatrix.Local

/-! Bound the determinant sum of any finite family of admissible ellipsoids. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff Function
namespace KineticRiesz.Pro.IC
variable {d : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
local notation "X" => EuclideanSpace ℝ (Fin (d+1))
local notation "Mat" => Matrix (Fin (d+1)) (Fin (d+1)) ℝ

theorem ic_packed_bound (hd : 1 ≤ d) {A : X → Mat} {M : ℝ} (hA : Continuous A)
    (hs : HasCompactSupport A) (hp : ∀ y, (A y).PosSemidef)
    (h : testBound A M) (x : ι → X) (r : ι → ℝ) (T : ι → X ≃L[ℝ] X)
    (hr : ∀ i, 0 < r i)
    (hdet : ∀ i, 0 < (icGram (T i)).det)
    (hc : ∀ i, ∀ y ∈ (fun z => x i + r i • T i z) '' ball (0:X) 1,
      (A y - (1 / 2 : ℝ) • icGram (T i)).PosSemidef)
    (hdisj : Pairwise (Disjoint on
      (fun i => (fun z => x i + r i • T i z) '' ball (0:X) 1))) :
    2 * ∑ i, volume.real ((fun z => x i + r i • T i z) '' ball (0:X) 1)
        * (icGram (T i)).det ^ ((1:ℝ)/d) ≤
      (2 * volume.real (ball (0:X) 1) *
      (16 / volume.real (ball (0:X) (1/8))) ^ (1+1/(d:ℝ))) * M ^ (1+1/(d:ℝ)) := by
  let V := volume.real (ball (0:X) 1)
  let H := volume.real (ball (0:X) (1/8))
  let D := fun i => |LinearMap.det (T i).toLinearEquiv.toLinearMap|
  let f := fun i => (icGram (T i)).det ^ ((1:ℝ)/d)
  let b := fun i => D i * r i^(d+1) * f i
  let B := ∑ i, b i
  have hH : 0 < H := ENNReal.toReal_pos
    (measure_ball_pos volume _ (by norm_num : (0:ℝ) < 1/8)).ne' measure_ball_lt_top.ne
  have hV : 0 ≤ V := measureReal_nonneg
  have hf (i : ι) : 0 < f i := Real.rpow_pos_of_pos (hdet i) _
  have hD (i : ι) : 0 < D i := by
    have hw : 0 < D i ^ 2 := (ic_det (T i)) ▸ hdet i
    exact lt_of_le_of_ne (abs_nonneg _) (by intro e; rw [← e] at hw; norm_num at hw)
  have he (i : ι) : f i^d = D i^2 := by
    dsimp only [f,D]
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hd)
    rw [← Real.rpow_mul_natCast (hdet i).le,one_div,inv_mul_cancel₀ hd'.ne',
      Real.rpow_one,ic_det]
  have hb (i : ι) : 0 < b i := mul_pos (mul_pos (hD i) (pow_pos (hr i) _)) (hf i)
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hsum :
      (∑ i, volume.real ((fun z => x i + r i • T i z) '' ball (0:X) 1)
        * (icGram (T i)).det ^ ((1:ℝ)/d)) = V * B := by
    rw [show B = ∑ i, b i from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ic_volume (x i) (hr i) (T i)]
    change D i * r i^(d+1) * V * f i = V * (D i * r i^(d+1) * f i)
    ring
  rw [hsum, ← mul_assoc, mul_assoc (2 * volume.real (ball (0:X) 1))]
  refine mul_le_mul_of_nonneg_left (ic_global_bound hd hB hH ?_) (by positivity)
  let c := fun i => D i * r i^(d+1) / (2*r i) * (4 * V / r i)
  refine ic_absorb_error (c := ∑ i, c i) fun ε hε => ?_
  obtain ⟨F,hF,hF1,hDF,hslope⟩ :=
    ICSerre.witness (by omega : 0 < d+1) x
      (fun i => (icAdj (T i)).toLinearMap) (fun i => b i / B)
      (fun i => div_pos (hb i) hB)
      (by rw [← Finset.sum_div]; exact (div_self hB.ne').le) hε
  refine le_trans ?_ (ic_trace_sum hA hs hp h hF hF1 hDF x r T hr hdisj)
  change (H/16/B^(1 / ((d:ℝ)+1))) * (∑ i, b i) - (∑ i, c i) * ε ≤ _
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨p,q,hsep,hnear⟩ := hslope i
  rw [ic_det_adj,Nat.cast_add,Nat.cast_one] at hsep
  refine le_trans ?_ (ic_local hA (hF.of_le (by simp)) hDF
    (x i) (hr i) (T i) (hc i) p q hε.le hnear)
  exact ic_cell_bound hd (hr i) (hD i).le (hf i) hB hH.le (he i) hsep

#print axioms ic_packed_bound
end KineticRiesz.Pro.IC
