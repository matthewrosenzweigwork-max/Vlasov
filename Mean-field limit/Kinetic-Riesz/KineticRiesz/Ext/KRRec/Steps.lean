module
public import KineticRiesz.Ext.KRRec.Central
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open Real

@[expose] def slope (s lam c : ℝ) := total s lam c * (4 + 2*(1/s)) + 1
@[expose] def steps (s lam c : ℝ) (N : ℕ) := ⌊slope s lam c * log N⌋₊
@[expose] def growth (d : ℕ) (s lam c : ℝ) :=
  4 + d * (1 / s) + slope s lam c * log (Fintype.card (VecCode d × VecCode d))
    + 2 * d * (1 + 1/s)

lemma steps_gt (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c)
    (hℓ : 0 < ℓ) (hl1 : ℓ ≤ 1) (hp : 0 < h) (hh : h ≤ 1)
    (hl : log ℓ = -(1/s)* log N) (h1 : 1 < log N) (h5 : log 5 ≤ log N) :
    total s lam c * (2 * Real.log (1 + 4*h/ℓ) + 2) < steps s lam c N := by
  have ht : 0 < total s lam c := by
    unfold total; linarith [coeff_nonneg hs.le hlam.le hc]
  have aux : 1 + 4*h/ℓ ≤ 5 / ℓ := by
    field_simp
    linarith
  have hh' : 0 < 1 + 4*h/ℓ := by positivity
  · have hb := Real.log_le_log hh' aux
    rw [Real.log_div (by norm_num) hℓ.ne',hl] at hb
    have hb' : 2 * Real.log (1 + 4*h/ℓ) + 2 ≤ (4+2*(1/s))*log N := by linarith
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb' ht.le)
    have hi := Nat.lt_floor_add_one (slope s lam c * log N)
    unfold steps
    unfold slope at hi ⊢
    linarith

lemma sys_of_bounds (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c)
    (hS : 0 ≤ S) (hh : 0 < h) (h1 : h ≤ 1) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h)
    (hl : ℓ = ((2*n:ℕ):ℝ)^(-(1/s))) (hn : 0 < (2*n:ℕ)) (hlog : 1 < log (2*n:ℕ))
    (h5 : log 5 ≤ log (2*n:ℕ)) (hu : h * external s lam h S (2*n) ≤ 1) :
    System s lam ℓ h c S n (steps s lam c (2*n)) := by
  have hn' : 0 < ((2*n:ℕ):ℝ) := by exact_mod_cast hn
  refine ⟨hs.le, hlam.le, hc, hS, hh, h1, hℓ, hℓh, ?_, hu,
    steps_gt hs hlam hc hℓ (hℓh.trans h1) hh h1 ?_ hlog h5⟩
  · rw [hl, ← Real.rpow_mul hn'.le, neg_mul,one_div,inv_mul_cancel₀ hs.ne',Real.rpow_neg_one]
  · rw [hl,Real.log_rpow hn']


lemma growth_nonneg (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) :
    0 ≤ growth d s lam c := by
  have ht : 0 < total s lam c := by
    unfold total; linarith [coeff_nonneg hs.le hlam.le hc]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card (VecCode d × VecCode d) by
    letI : Nonempty (Fin (8*d+8)) := ⟨⟨0,by omega⟩⟩
    exact_mod_cast (Fintype.card_pos (α:= VecCode d × VecCode d)))
  unfold growth slope
  positivity

end KineticRiesz.Pro.Round.Recovery

