module
public import KineticRiesz.Ext.KRRec.Steps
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

lemma card_pos : 0 < (Fintype.card (VecCode d × VecCode d) : ℝ) := by
  let : Nonempty (Fin (8*d+8)) := ⟨⟨0,by omega⟩⟩
  exact_mod_cast (Fintype.card_pos (α:= VecCode d × VecCode d))

lemma cost_pos (hℓ : 0 < ℓ) (K : ℕ) : 0 < cost d N K ℓ := by
  unfold cost
  simp only [Codes, Fintype.card_fun, Fintype.card_fin,Nat.cast_pow]
  have := card_pos (d:=d)
  positivity

lemma log_cost (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c)
    (hℓ : 0 < ℓ) (hl : log ℓ = -(1/s)* log N) (h1 : 1 < log N) (h10 : log 10 ≤ log N) :
    log (cost d N (steps s lam c N) ℓ) ≤
      (slope s lam c * log (Fintype.card (VecCode d × VecCode d)) +
        2 * d * (1 + 1/s)) * N * log N := by
  let M := (Fintype.card (VecCode d × VecCode d) : ℝ)
  have hm : 1 ≤ M := by
    have hp : 0 < Fintype.card (VecCode d × VecCode d) := by
      exact_mod_cast card_pos (d:=d)
    unfold M
    exact_mod_cast (show 1 ≤ Fintype.card (VecCode d × VecCode d) from hp)
  have ht : 0 < total s lam c := by
    unfold total; linarith [coeff_nonneg hs.le hlam.le hc]
  have hp : 0 ≤ slope s lam c * log N := by
    have h0 : 0 < log N := by linarith
    unfold slope
    positivity
  have hsteps : (steps s lam c N : ℝ) ≤ slope s lam c * log N := Nat.floor_le hp
  have hcard : (Fintype.card (Codes N d (steps s lam c N)) : ℝ) =
      (M ^ (steps s lam c N)) ^ N := by
    simp [M,Codes]
  have hm' : 0 < M := by linarith
  rw [cost,hcard,Real.log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    Real.log_div (by norm_num) hℓ.ne', hl]
  have hN := Nat.cast_nonneg (α:=ℝ) N
  have hlm := Real.log_nonneg hm
  push_cast
  have hst := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsteps hlm) hN
  have hvol := mul_le_mul_of_nonneg_left h10
    (show (0:ℝ) ≤ (N:ℝ) * (2 * d) by positivity)
  change _ ≤ (slope s lam c * Real.log M + 2 * d * (1 + 1/s)) * N * log N
  linarith

lemma log_bound (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c)
    (hℓ : 0 < ℓ) (hl : ℓ = (N:ℝ)^(-(1/s))) (hN : 1 ≤ N)
    (h1 : 1 < log N) (h10 : log 10 ≤ log N) (hn : n ≤ N)
    {C b : ℝ} (hC : 0 < C) (hb : 0 < b)
    (hC' : log C ≤ log N) (hb' : -log b ≤ log N) :
    log (2 * (exp N * (cost d N (steps s lam c N) ℓ *
      (C * (((N:ℝ) ^ (1 / s)) ^ d)) ^ n)) / b ^ N) ≤ growth d s lam c * N * log N := by
  have hn' : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hlog : 0 < log N := by linarith
  have hp : 0 < cost d N (steps s lam c N) ℓ := cost_pos hℓ _
  have hcst := log_cost (d:=d) hs hlam hc hℓ (by rw [hl,Real.log_rpow hN0]) h1 h10
  rw [Real.log_div (by positivity) (by positivity),log_pow, Real.log_mul
    (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_mul hp.ne' (by positivity),log_pow, Real.log_mul hC.ne' (by positivity),
    log_pow,Real.log_rpow hN0]
  have hnum := (mul_le_mul_of_nonneg_left (show log C + d * (1 / s * log N) ≤
      log N + d * (1 / s * log N) by linarith) (Nat.cast_nonneg (α:=ℝ) n)).trans
      (mul_le_mul_of_nonneg_right hn' (by positivity))
  have h2 := (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 10)).trans h10
  unfold growth
  linarith [mul_le_mul_of_nonneg_left hb' hN0.le,
    mul_le_mul_of_nonneg_left h1.le hN0.le,
    mul_le_mul_of_nonneg_right hN' hlog.le]

end KineticRiesz.Pro.Round.Recovery

