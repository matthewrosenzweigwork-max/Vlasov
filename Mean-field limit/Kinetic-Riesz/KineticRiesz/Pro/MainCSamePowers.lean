module

public import KineticRiesz.Pro.MainCSameSplit

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


variable {d : ℕ} {r τ α δ : ℝ}

structure SameGap (d : ℕ) (α δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1
  short : 2*α+2*δ ≤ d+1
  long : 3 ≤ d → α+1+δ ≤ d
  plane : d = 2 → α+2*δ ≤ 1 + 0.46*(2-α)

def sameRate (r τ α δ : ℝ) := r^(α+δ)*τ^(-(1-δ))

lemma inverse_pow (h : SameGap d α δ) (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < τ) :
    (r/τ)^(1-δ) * (r^d * r^(-α)) ≤ sameRate r τ α δ := by
  unfold sameRate
  rw [Real.div_rpow hr.le ht.le, Real.rpow_neg ht.le,div_eq_mul_inv,
    ← Real.rpow_natCast,← Real.rpow_add hr,mul_right_comm,← Real.rpow_add hr]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hr'
    (by linarith [h.short])) (by positivity)

lemma short_pow (h : SameGap d α δ) (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < τ) (ht' : τ ≤ r) :
    r^d * r^(-α) ≤ sameRate r τ α δ := by
  refine le_trans (le_mul_of_one_le_left (by positivity) ?_) (inverse_pow h hr hr' ht)
  exact Real.one_le_rpow ((one_le_div ht).mpr ht') (sub_nonneg.mpr h.small.le)

lemma long_pow (h : SameGap d α δ) (hd : 3 ≤ d)
    (hr : 0 < r) (ht : r ≤ τ) (ht' : τ ≤ 1) :
    τ/r * (r^d * τ^(-α)) ≤ sameRate r τ α δ := by
  have hτ := hr.trans_le ht
  have hr' := ht.trans ht'
  have ha := h.long hd
  have he : τ/r * (r^d * τ^(-α)) =
      r^((d:ℝ)-1) * τ^((2-δ)-α) * τ^(-(1-δ)) := by
    rw [mul_assoc,← Real.rpow_add hτ,show 2-δ-α+ -(1-δ) = 1+ -α by ring,
      Real.rpow_add hτ,Real.rpow_one,Real.rpow_sub hr,Real.rpow_natCast,Real.rpow_one]
    ring
  rw [he,sameRate]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases ht0 : 0 ≤ 2-δ-α
  · exact (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hτ.le ht' ht0)).trans
      (Real.rpow_le_rpow_of_exponent_ge hr hr' (by linarith))
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr ht (le_of_not_ge ht0)) (by positivity)).trans ?_
  rw [← Real.rpow_add hr]
  exact Real.rpow_le_rpow_of_exponent_ge hr hr' (by linarith [h.short])

lemma plane_pow (h : SameGap d α δ) (hd : d = 2)
    (hr : 0 < r) (ht : r ≤ τ) (ht' : τ ≤ 1) :
    τ/r * (((r^(0.46:ℝ))^d * (r^(0.46:ℝ))^(-α)) * (r/τ)^d) ≤ sameRate r τ α δ := by
  have hτ := hr.trans_le ht
  have hr' := ht.trans ht'
  have ha := h.plane hd
  have he : τ/r * (((r^(0.46:ℝ))^d * (r^(0.46:ℝ))^(-α)) * (r/τ)^d) =
      r^(1+0.46*(2-α)) * τ^(-δ) * τ^(-(1-δ)) := by
    rw [hd,mul_assoc (r^(1+0.46*(2-α))), ← Real.rpow_add hτ,
      show -δ + -(1-δ) = -1 by ring, Real.rpow_neg_one,Real.rpow_add hr,
      Real.rpow_one,Real.rpow_mul hr.le,Real.rpow_sub (by positivity : 0 < r^(0.46:ℝ)),
      Real.rpow_two, Real.rpow_neg (by positivity : 0 ≤ r^(0.46:ℝ))]
    field_simp
  rw [he,sameRate]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr ht
    (neg_nonpos.mpr h.pos.le)) (by positivity)).trans ?_
  rw [← Real.rpow_add hr]
  exact Real.rpow_le_rpow_of_exponent_ge hr hr' (by linarith)

#print axioms plane_pow

end KineticRiesz.Pro.MainC
