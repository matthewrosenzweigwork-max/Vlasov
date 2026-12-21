module

public import KineticRiesz.Impl.LaneD.PairInverse0
public import KineticRiesz.Impl.LaneD.PairLogScale

/-!
# th:failure (i), Fi5 = I1-log, step G3: `N`-explicit inverse Lipschitz bound at `s = 0`

Author: worker-D. Reviewer: worker-B. Route: PRD-55 Fi5 addendum, notes R1-R5.

On the compact parameter box, for every `N ≥ 1` and pair orbits `w, w'` at `(lam, N)`,
`|q - q'| ≤ A e^{BN} |w(0)₀ - w'(0)₀|` with `A, B` independent of `N`.

With `r = r_N(p)`, `r' = r_N(p')` and `C_X = 1 + U b + U²` (so `r ≤ |y(0)| ≤ C_X r`, R1 explicit):
* far case `r' ≤ r / (2 C_X)` (or symmetrically): `|y(0) - y'(0)| ≥ r / 2 ≥ e^{-BN}/2`, and
  `|q - q'| ≤ 2R`;
* near case: `|p'² - p²| / (2κ) < ρ₁ = log (2 C_X)`. Dilate both orbits with the same factor to the fixed
  reference `(lam, 1)` (chosen before `N`, R4), with `p₀² = 1 + 2κ₀ρ₁` and
  `p̃² = p₀² + (κ₀/κ)(p'² - p²) ∈ [1, 1 + 4κ₀ρ₁]` (G2, `isPairOrbit_dil`), and apply G1
  (`central_inverse_lip0`) on the reference box; the dilation costs `max(c⁻¹, c⁻¹γ) ≤ e^{BN}`, and
  `|p - p'| ≤ (P₂/pmin)|p₀ - p̃|`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairLogInverse

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneD.PairSection KineticRiesz.Impl.LaneD.PairInverse
open KineticRiesz.Impl.LaneD.PairMeas KineticRiesz.Impl.LaneD.PairI1M0
open KineticRiesz.Impl.LaneD.PairInverse0 KineticRiesz.Impl.LaneD.PairLogScale

variable {d : ℕ} {lam : ℝ}

theorem pairR0_zero (lam : ℝ) (N : ℕ) (p e : ℝ) :
    pairR0 0 lam N p e = Real.exp (-(p ^ 2) / (2 * pairKappa 0 lam N)) := by
  simp [pairR0]

theorem exponent_eq (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) (p : ℝ) :
    p ^ 2 / (2 * pairKappa 0 lam N) = p ^ 2 * N / lam := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [pairKappa0]
  field_simp

/-- `r_N(p)⁻¹ ≤ e^{BN}`, `B = pmax²/lam + 1`. -/
theorem inv_pairR0_le (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) {p pmax e : ℝ} (hp : 0 ≤ p)
    (hpm : p ≤ pmax) :
    (pairR0 0 lam N p e)⁻¹ ≤ Real.exp ((pmax ^ 2 / lam + 1) * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [pairR0_zero, ← Real.exp_neg, neg_div, neg_neg, exponent_eq hlam hN]
  refine Real.exp_le_exp.2 ?_
  have h1 : p ^ 2 ≤ pmax ^ 2 := pow_le_pow_left₀ hp hpm 2
  have h2 : p ^ 2 * N / lam ≤ pmax ^ 2 * N / lam :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hN'.le) hlam.le
  calc p ^ 2 * N / lam ≤ pmax ^ 2 * N / lam := h2
    _ = pmax ^ 2 / lam * N := by ring
    _ ≤ (pmax ^ 2 / lam + 1) * N := mul_le_mul_of_nonneg_right (by linarith) hN'.le

/-- `√κ₀ / √κ_N = √N ≤ e^{BN}` for `B ≥ 1`. -/
theorem sqrt_ratio_le (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (hB : 1 ≤ B) :
    Real.sqrt (pairKappa 0 lam 1) / Real.sqrt (pairKappa 0 lam N) ≤ Real.exp (B * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hκ := pairKappa_pos (s := 0) (N := N) hlam (by omega)
  have hκ₁ := pairKappa_pos (s := 0) (N := 1) hlam one_pos
  have heq : Real.sqrt (pairKappa 0 lam 1) / Real.sqrt (pairKappa 0 lam N) = Real.sqrt N := by
    rw [← Real.sqrt_div hκ₁.le, pairKappa0, pairKappa0]
    congr 1
    field_simp
    push_cast
    ring
  rw [heq]
  calc Real.sqrt N ≤ N := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
    _ ≤ N + 1 := by linarith
    _ ≤ Real.exp N := Real.add_one_le_exp _
    _ ≤ Real.exp (B * N) := Real.exp_le_exp.2 (le_mul_of_one_le_left (by linarith) hB)

/-- Far case: separated position norms. -/
theorem far_dist {z z' : Phase d} {r r' CX : ℝ} (hCX : 0 < CX) (hz : r ≤ ‖z.1‖)
    (hz' : ‖z'.1‖ ≤ CX * r') (hrr : r' ≤ r / (2 * CX)) : r / 2 ≤ dist z z' := by
  have h1 : CX * r' ≤ r / 2 := by
    calc CX * r' ≤ CX * (r / (2 * CX)) := mul_le_mul_of_nonneg_left hrr hCX.le
      _ = r / 2 := by field_simp
  calc r / 2 ≤ ‖z.1‖ - ‖z'.1‖ := by linarith
    _ ≤ ‖z.1 - z'.1‖ := norm_sub_norm_le _ _
    _ = dist z.1 z'.1 := (dist_eq_norm _ _).symm
    _ ≤ dist z z' := dist_fst_le' z z'

/-- In the near case, `|p'² - p²| / (2κ) < ρ₁`. -/
theorem near_exponent {κ p p' CX : ℝ} (hCX : 0 < CX)
    (h1 : Real.exp (-(p ^ 2) / (2 * κ)) / (2 * CX) < Real.exp (-(p' ^ 2) / (2 * κ)))
    (h2 : Real.exp (-(p' ^ 2) / (2 * κ)) / (2 * CX) < Real.exp (-(p ^ 2) / (2 * κ))) :
    |(p' ^ 2 - p ^ 2) / (2 * κ)| < Real.log (2 * CX) := by
  have h2C : 0 < 2 * CX := by linarith
  have e : ∀ x : ℝ, Real.exp x / (2 * CX) = Real.exp (x - Real.log (2 * CX)) := fun x => by
    rw [Real.exp_sub, Real.exp_log h2C]
  rw [e, Real.exp_lt_exp] at h1 h2
  rw [abs_lt]
  constructor
  · have : (p' ^ 2 - p ^ 2) / (2 * κ) = -(p ^ 2) / (2 * κ) - -(p' ^ 2) / (2 * κ) := by ring
    rw [this]; linarith
  · have : (p' ^ 2 - p ^ 2) / (2 * κ) = -(p ^ 2) / (2 * κ) - -(p' ^ 2) / (2 * κ) := by ring
    rw [this]; linarith

/-- `|p - p'| ≤ (P₂/pmin) |p₀ - p̃|` from `p'² - p² = (κ/κ₀)(p̃² - p₀²)`, `κ ≤ κ₀`. -/
theorem p_dist_le {p p' p₀ pt pmin P2 t : ℝ} (hpmin : 0 < pmin) (hp : pmin ≤ p) (hp' : pmin ≤ p')
    (hp₀ : 0 ≤ p₀) (hpt : 0 ≤ pt) (hp₀2 : p₀ ≤ P2) (hpt2 : pt ≤ P2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : p' ^ 2 - p ^ 2 = t * (pt ^ 2 - p₀ ^ 2)) :
    |p - p'| ≤ P2 / pmin * |p₀ - pt| := by
  have hsum : 0 < p + p' := by linarith
  have h1 : |p - p'| * (p + p') = t * (|p₀ - pt| * (pt + p₀)) := by
    rw [← abs_of_pos hsum, ← abs_mul, show (p - p') * (p + p') = -(p' ^ 2 - p ^ 2) by ring, heq,
      abs_neg, abs_mul, abs_of_nonneg ht0, show pt ^ 2 - p₀ ^ 2 = (pt - p₀) * (pt + p₀) by ring,
      abs_mul, abs_sub_comm pt p₀, abs_of_nonneg (by linarith : 0 ≤ pt + p₀)]
  have h2 : t * (|p₀ - pt| * (pt + p₀)) ≤ |p₀ - pt| * (2 * P2) := by
    have := abs_nonneg (p₀ - pt)
    have h3 : |p₀ - pt| * (pt + p₀) ≤ |p₀ - pt| * (2 * P2) :=
      mul_le_mul_of_nonneg_left (by linarith) this
    calc t * (|p₀ - pt| * (pt + p₀)) ≤ 1 * (|p₀ - pt| * (pt + p₀)) :=
          mul_le_mul_of_nonneg_right ht1 (mul_nonneg this (by linarith))
      _ ≤ _ := by rw [one_mul]; exact h3
  have h4 : |p - p'| * (2 * pmin) ≤ |p₀ - pt| * (2 * P2) := by
    calc |p - p'| * (2 * pmin) ≤ |p - p'| * (p + p') :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ _ := h1 ▸ h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hpmin]
  nlinarith [abs_nonneg (p - p'), abs_nonneg (p₀ - pt)]

/-- `qParam 0` sees `p` only in its first coordinate. -/
theorem dist_qParam_le {k k' : PairParam d} {p₀ pt K : ℝ} (hK : 1 ≤ K)
    (hp : |k.1 - k'.1| ≤ K * |p₀ - pt|) :
    dist (qParam 0 k) (qParam 0 k') ≤ K * dist (qParam 0 ((p₀, k.2) : PairParam d))
      (qParam 0 ((pt, k'.2) : PairParam d)) := by
  have hd : 0 ≤ dist (qParam 0 ((p₀, k.2) : PairParam d)) (qParam 0 ((pt, k'.2) : PairParam d)) :=
    dist_nonneg
  simp only [qParam, Prod.dist_eq, Real.dist_eq] at hd ⊢
  refine max_le ?_ ?_
  · exact hp.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    change max (dist (pairNMinus 0 k) (pairNMinus 0 k')) (max (dist (pairNPlus 0 k)
      (pairNPlus 0 k')) |k.2.2.2.2 - k'.2.2.2.2|) ≤ K * max (dist (pairNMinus 0 k) (pairNMinus 0 k'))
      (max (dist (pairNPlus 0 k) (pairNPlus 0 k')) |k.2.2.2.2 - k'.2.2.2.2|)
    exact le_mul_of_one_le_left (le_trans dist_nonneg (le_max_left _ _)) hK

/-- The reference parameter `p̃` of the near case (pure algebra): with `p₀² = 1 + 2κ₀ρ₁`,
`p̃² = p₀² + (κ₀/κ)(p'² - p²) ∈ [1, 1 + 4κ₀ρ₁]`, the two dilation factors agree and
`|p - p'| ≤ (P₂/pmin)|p₀ - p̃|`. -/
theorem near_ref {κ κ₀ ρ₁ p p' pmin : ℝ} (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hκκ : κ ≤ κ₀)
    (hρ₁ : 0 ≤ ρ₁) (hpmin : 0 < pmin) (hp : pmin ≤ p) (hp' : pmin ≤ p')
    (hx : |(p' ^ 2 - p ^ 2) / (2 * κ)| < ρ₁) :
    ∃ pt : ℝ, 1 ≤ pt ∧ pt ≤ Real.sqrt (1 + 4 * κ₀ * ρ₁) ∧
      Real.exp (-(p' ^ 2) / (2 * κ)) / Real.exp (-(pt ^ 2) / (2 * κ₀)) =
        Real.exp (-(p ^ 2) / (2 * κ)) /
          Real.exp (-(Real.sqrt (1 + 2 * κ₀ * ρ₁) ^ 2) / (2 * κ₀)) ∧
      |p - p'| ≤ Real.sqrt (1 + 4 * κ₀ * ρ₁) / pmin * |Real.sqrt (1 + 2 * κ₀ * ρ₁) - pt| := by
  set x := p' ^ 2 - p ^ 2 with hxdef
  have hratio : κ₀ / κ * x = 2 * κ₀ * (x / (2 * κ)) := by
    field_simp
  have habs : |κ₀ / κ * x| ≤ 2 * κ₀ * ρ₁ := by
    rw [hratio, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * κ₀)]
    exact mul_le_mul_of_nonneg_left hx.le (by linarith)
  have hin1 : 1 ≤ 1 + 2 * κ₀ * ρ₁ + κ₀ / κ * x := by
    nlinarith [neg_abs_le (κ₀ / κ * x)]
  have hin2 : 1 + 2 * κ₀ * ρ₁ + κ₀ / κ * x ≤ 1 + 4 * κ₀ * ρ₁ := by
    nlinarith [le_abs_self (κ₀ / κ * x)]
  have h0 : 0 ≤ κ₀ * ρ₁ := mul_nonneg hκ₀.le hρ₁
  refine ⟨Real.sqrt (1 + 2 * κ₀ * ρ₁ + κ₀ / κ * x), ?_, Real.sqrt_le_sqrt hin2, ?_, ?_⟩
  · rw [Real.one_le_sqrt]
    exact hin1
  · have hpt_sq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + 2 * κ₀ * ρ₁ + κ₀ / κ * x)
    have hp₀_sq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + 2 * κ₀ * ρ₁)
    rw [← Real.exp_sub, ← Real.exp_sub, hpt_sq, hp₀_sq, hxdef]
    congr 1
    field_simp
    ring
  · have hpt_sq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + 2 * κ₀ * ρ₁ + κ₀ / κ * x)
    have hp₀_sq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + 2 * κ₀ * ρ₁)
    have hp₀1 : 1 ≤ Real.sqrt (1 + 2 * κ₀ * ρ₁) := by
      rw [Real.one_le_sqrt]
      linarith
    have hpt1 : 1 ≤ Real.sqrt (1 + 2 * κ₀ * ρ₁ + κ₀ / κ * x) := by
      rw [Real.one_le_sqrt]
      exact hin1
    refine p_dist_le hpmin hp hp' (by linarith) (by linarith)
      (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hin2) (div_pos hκ hκ₀).le
      ((div_le_one hκ₀).2 hκκ) ?_
    rw [hpt_sq, hp₀_sq]
    field_simp
    ring

theorem pairKappa_le_one (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    pairKappa 0 lam N ≤ pairKappa 0 lam 1 := by
  rw [pairKappa0, pairKappa0]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

/-- Near case of G3: dilate both orbits by the same factor to the reference `(lam, 1)` and apply G1
there. -/
theorem near_case (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ} (hKp0 : Kp ⊆ Ioi 0)
    {a b pmin pmax ρ₁ L₀ : ℝ} (ha : 0 < a) (hpmin : 0 < pmin) (hKpI : Kp ⊆ Icc pmin pmax)
    (hρ₁ : 0 ≤ ρ₁)
    (hL₀ : ∀ k ∈ kSet d (Icc 1 (Real.sqrt (1 + 4 * pairKappa 0 lam 1 * ρ₁))) Ku a b,
      ∀ k' ∈ kSet d (Icc 1 (Real.sqrt (1 + 4 * pairKappa 0 lam 1 * ρ₁))) Ku a b,
      ∀ w w' : ℝ → Config d 2, IsPairOrbit 0 lam 1 k w → IsPairOrbit 0 lam 1 k' w' →
      dist (qParam 0 k) (qParam 0 k') ≤ L₀ * dist (w 0 0) (w' 0 0))
    {k k' : PairParam d} (hk : k ∈ kSet d Kp Ku a b) (hk' : k' ∈ kSet d Kp Ku a b)
    {w w' : ℝ → Config d 2} (hw : IsPairOrbit 0 lam N k w) (hw' : IsPairOrbit 0 lam N k' w')
    (hx : |(k'.1 ^ 2 - k.1 ^ 2) / (2 * pairKappa 0 lam N)| < ρ₁) :
    dist (qParam 0 k) (qParam 0 k') ≤
      max (Real.sqrt (1 + 4 * pairKappa 0 lam 1 * ρ₁) / pmin) 1 * max L₀ 0 *
        Real.exp ((pmax ^ 2 / lam + 1) * N) * dist (w 0 0) (w' 0 0) := by
  have hN0 : 0 < N := by omega
  obtain ⟨hpK, he, hA, hB, hu, hAB⟩ := mem_kSet.1 hk
  obtain ⟨hpK', he', hA', hB', hu', hAB'⟩ := mem_kSet.1 hk'
  have hkd := domain0 hKp0 ha hk
  have hkd' := domain0 hKp0 ha hk'
  have hp := hKpI hpK
  have hp' := hKpI hpK'
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN0
  have hκ₀ : 0 < pairKappa 0 lam 1 := pairKappa_pos hlam one_pos
  obtain ⟨pt, hpt1, hpt2, hcc, hpd⟩ := near_ref hκ hκ₀ (pairKappa_le_one hlam hN) hρ₁ hpmin hp.1
    hp'.1 hx
  set P2 := Real.sqrt (1 + 4 * pairKappa 0 lam 1 * ρ₁) with hP2def
  set p₀ := Real.sqrt (1 + 2 * pairKappa 0 lam 1 * ρ₁) with hp₀def
  set B := pmax ^ 2 / lam + 1 with hBdef
  have h0 : 0 ≤ pairKappa 0 lam 1 * ρ₁ := mul_nonneg hκ₀.le hρ₁
  have hp₀1 : 1 ≤ p₀ := by
    rw [hp₀def, Real.one_le_sqrt]
    linarith
  have hp₀2 : p₀ ≤ P2 := Real.sqrt_le_sqrt (by linarith)
  have hB1 : 1 ≤ B := by
    have : 0 ≤ pmax ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
    linarith
  have hr : 0 < pairR0 0 lam N k.1 k.2.1 :=
    pairR0_pos (s := 0) hlam hN0 hkd.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  have hrB := inv_pairR0_le (e := k.2.1) hlam hN0 (hpmin.le.trans hp.1) hp.2
  have hcc' : pairR0 0 lam N k'.1 k'.2.1 / pairR0 0 lam 1 pt k'.2.1 =
      pairR0 0 lam N k.1 k.2.1 / pairR0 0 lam 1 p₀ k.2.1 := by
    simp only [pairR0_zero]
    exact hcc
  have hR₀ : 0 < pairR0 0 lam 1 p₀ k.2.1 :=
    pairR0_pos (s := 0) hlam one_pos (by linarith) (fun h => (lt_irrefl _ h).elim) le_rfl
  have hR₀1 : pairR0 0 lam 1 p₀ k.2.1 ≤ 1 := by
    rw [pairR0_zero, Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.2 (div_nonneg (sq_nonneg _) (by linarith))
  have hc : 0 < pairR0 0 lam N k.1 k.2.1 / pairR0 0 lam 1 p₀ k.2.1 := div_pos hr hR₀
  have hγ : 0 < pairR0 0 lam N k.1 k.2.1 / pairR0 0 lam 1 p₀ k.2.1 *
      (Real.sqrt (pairKappa 0 lam 1) / Real.sqrt (pairKappa 0 lam N)) :=
    mul_pos hc (div_pos (Real.sqrt_pos.2 hκ₀) (Real.sqrt_pos.2 hκ))
  have hŵ := isPairOrbit_dil hlam hN0 hlam one_pos hkd (p' := p₀) (by linarith) hw
  have hŵ' := isPairOrbit_dil hlam hN0 hlam one_pos hkd' (p' := pt) (by linarith) hw'
  rw [hcc'] at hŵ'
  have hm : ((p₀, k.2) : PairParam d) ∈ kSet d (Icc 1 P2) Ku a b :=
    mem_kSet.2 ⟨⟨hp₀1, hp₀2⟩, he, hA, hB, hu, hAB⟩
  have hm' : ((pt, k'.2) : PairParam d) ∈ kSet d (Icc 1 P2) Ku a b :=
    mem_kSet.2 ⟨⟨hpt1, hpt2⟩, he', hA', hB', hu', hAB'⟩
  have hG1 := hL₀ _ hm _ hm' _ _ hŵ hŵ'
  have hdil := dist_dil_le hc hγ w w' 0 0
  rw [mul_zero] at hdil
  have hmax : max (pairR0 0 lam N k.1 k.2.1 / pairR0 0 lam 1 p₀ k.2.1)⁻¹
      ((pairR0 0 lam N k.1 k.2.1 / pairR0 0 lam 1 p₀ k.2.1)⁻¹ *
        (pairR0 0 lam N k.1 k.2.1 / pairR0 0 lam 1 p₀ k.2.1 *
          (Real.sqrt (pairKappa 0 lam 1) / Real.sqrt (pairKappa 0 lam N)))) ≤
      Real.exp (B * N) := by
    refine max_le ?_ ?_
    · rw [inv_div, div_eq_mul_inv]
      calc pairR0 0 lam 1 p₀ k.2.1 * (pairR0 0 lam N k.1 k.2.1)⁻¹ ≤
            1 * (pairR0 0 lam N k.1 k.2.1)⁻¹ :=
            mul_le_mul_of_nonneg_right hR₀1 (inv_pos.2 hr).le
        _ ≤ _ := by rw [one_mul]; exact hrB
    · rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      exact sqrt_ratio_le hlam hN hB1
  have hK1 : (1 : ℝ) ≤ max (P2 / pmin) 1 := le_max_right _ _
  have hq := dist_qParam_le (k := k) (k' := k') (p₀ := p₀) (pt := pt) hK1
    (hpd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
  have hδ : 0 ≤ dist (w 0 0) (w' 0 0) := dist_nonneg
  calc dist (qParam 0 k) (qParam 0 k') ≤ max (P2 / pmin) 1 *
        dist (qParam 0 ((p₀, k.2) : PairParam d)) (qParam 0 ((pt, k'.2) : PairParam d)) := hq
    _ ≤ max (P2 / pmin) 1 * (max L₀ 0 * (Real.exp (B * N) * dist (w 0 0) (w' 0 0))) := by
        refine mul_le_mul_of_nonneg_left (hG1.trans ?_) (by linarith)
        refine (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) dist_nonneg).trans ?_
        exact mul_le_mul_of_nonneg_left (hdil.trans
          (mul_le_mul_of_nonneg_right hmax hδ)) (le_max_right _ _)
    _ = _ := by ring

/-- **G3.** `N`-explicit inverse Lipschitz bound on the box: `A, B` depend on `Kp, Ku, a, b, lam` only
(the reference `(lam, 1)` and `p₀` are fixed before `N`, R4). -/
theorem central_inverse_log (hlam : 0 < lam) {Kp Ku : Set ℝ} (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ k ∈ kSet d Kp Ku a b, ∀ k' ∈ kSet d Kp Ku a b, ∀ w w' : ℝ → Config d 2,
      IsPairOrbit 0 lam N k w → IsPairOrbit 0 lam N k' w' →
      dist (qParam 0 k) (qParam 0 k') ≤ A * Real.exp (B * N) * dist (w 0 0) (w' 0 0) := by
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hKp0 hKu
  obtain ⟨R, hR⟩ := ((isCompact_kSet hKp hKu a b).image_of_continuousOn
    (continuousOn_qParam0 (d := d) ha)).isBounded.exists_norm_le
  have hCX1 : 1 ≤ 1 + |U| * |b| + U ^ 2 := by
    nlinarith [sq_nonneg U, mul_nonneg (abs_nonneg U) (abs_nonneg b)]
  set CX := 1 + |U| * |b| + U ^ 2 with hCXdef
  have hCX : 0 < CX := by linarith
  have hρ₁ : 0 ≤ Real.log (2 * CX) := Real.log_nonneg (by linarith)
  obtain ⟨L₀, hL₀⟩ := central_inverse_lip0 (d := d) (lam := lam) (N := 1) hlam one_pos
    (isCompact_Icc (a := (1 : ℝ)) (b := Real.sqrt (1 + 4 * pairKappa 0 lam 1 * Real.log (2 * CX))))
    (fun x hx => lt_of_lt_of_le one_pos hx.1) hKu (b := b) ha
  set K := max (Real.sqrt (1 + 4 * pairKappa 0 lam 1 * Real.log (2 * CX)) / pmin) 1 with hKdef
  set B := pmax ^ 2 / lam + 1 with hBdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hL0 : 0 ≤ max L₀ 0 := le_max_right _ _
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hKL : 0 ≤ K * max L₀ 0 := mul_nonneg (by linarith) hL0
  have hB0 : 0 ≤ B := by
    have : 0 ≤ pmax ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
    linarith
  refine ⟨K * max L₀ 0 + 4 * max R 0, B, by linarith, hB0, ?_⟩
  intro N hN k hk k' hk' w w' hw hw'
  have hN0 : 0 < N := by omega
  have hkd := domain0 hKp0 ha hk
  have hkd' := domain0 hKp0 ha hk'
  have hp := hKpI (mem_kSet.1 hk).1
  have hp' := hKpI (mem_kSet.1 hk').1
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN0
  have hr : 0 < pairR0 0 lam N k.1 k.2.1 :=
    pairR0_pos (s := 0) hlam hN0 hkd.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  have hr' : 0 < pairR0 0 lam N k'.1 k'.2.1 :=
    pairR0_pos (s := 0) hlam hN0 hkd'.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  have hδ : 0 ≤ dist (w 0 0) (w' 0 0) := dist_nonneg
  have hEB : 0 < Real.exp (B * N) := Real.exp_pos _
  have hdq : dist (qParam 0 k) (qParam 0 k') ≤ 2 * max R 0 := by
    have h1 := hR _ (mem_image_of_mem _ hk)
    have h2 := hR _ (mem_image_of_mem _ hk')
    calc _ ≤ ‖qParam 0 k‖ + ‖qParam 0 k'‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * max R 0 := by linarith [le_max_left R 0]
  have hCXk : ∀ {k : PairParam d}, k ∈ kSet d Kp Ku a b →
      1 + |k.2.2.2.2| * k.2.1 + k.2.2.2.2 ^ 2 ≤ CX := fun {k} hk => by
    obtain ⟨-, he, -, -, hu, -⟩ := mem_kSet.1 hk
    have hU := (hKuU _ hu).trans (le_abs_self U)
    have h1 : |k.2.2.2.2| * k.2.1 ≤ |U| * |b| :=
      mul_le_mul hU (he.2.trans (le_abs_self b)) (ha.le.trans he.1) (abs_nonneg U)
    have h2 : k.2.2.2.2 ^ 2 ≤ U ^ 2 := by
      rw [← sq_abs k.2.2.2.2, ← sq_abs U]
      exact pow_le_pow_left₀ (abs_nonneg _) hU 2
    linarith
  have hY : ‖(w 0 0).1‖ ≤ CX * pairR0 0 lam N k.1 k.2.1 := by
    have h1 := norm_y0_le hlam hN0 hkd hw
    have h2 := mul_le_mul_of_nonneg_left (hCXk hk) hr.le
    linarith
  have hY' : ‖(w' 0 0).1‖ ≤ CX * pairR0 0 lam N k'.1 k'.2.1 := by
    have h1 := norm_y0_le hlam hN0 hkd' hw'
    have h2 := mul_le_mul_of_nonneg_left (hCXk hk') hr'.le
    linarith
  have hfar : ∀ ρ : ℝ, 0 < ρ → ρ⁻¹ ≤ Real.exp (B * N) → ρ / 2 ≤ dist (w 0 0) (w' 0 0) →
      dist (qParam 0 k) (qParam 0 k') ≤
        (K * max L₀ 0 + 4 * max R 0) * Real.exp (B * N) * dist (w 0 0) (w' 0 0) := by
    intro ρ hρ hρB hρd
    have h1 : 1 ≤ 2 * dist (w 0 0) (w' 0 0) / ρ := by
      rw [one_le_div hρ]
      linarith
    calc dist (qParam 0 k) (qParam 0 k') ≤ 2 * max R 0 * 1 := by linarith
      _ ≤ 2 * max R 0 * (2 * dist (w 0 0) (w' 0 0) / ρ) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 4 * max R 0 * ρ⁻¹ * dist (w 0 0) (w' 0 0) := by
          field_simp
          ring
      _ ≤ 4 * max R 0 * Real.exp (B * N) * dist (w 0 0) (w' 0 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρB (by linarith)) hδ
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hEB.le) hδ
  by_cases h1 : pairR0 0 lam N k'.1 k'.2.1 ≤ pairR0 0 lam N k.1 k.2.1 / (2 * CX)
  · exact hfar _ hr (inv_pairR0_le hlam hN0 (hpmin.le.trans hp.1) hp.2)
      (far_dist hCX (norm_y_ge0 hlam hN0 hkd hw 0) hY' h1)
  by_cases h2 : pairR0 0 lam N k.1 k.2.1 ≤ pairR0 0 lam N k'.1 k'.2.1 / (2 * CX)
  · exact hfar _ hr' (inv_pairR0_le hlam hN0 (hpmin.le.trans hp'.1) hp'.2)
      (dist_comm (w 0 0) (w' 0 0) ▸ far_dist hCX (norm_y_ge0 hlam hN0 hkd' hw' 0) hY h2)
  rw [not_le, pairR0_zero, pairR0_zero] at h1 h2
  have hnear := near_case hlam hN hKp0 ha hpmin hKpI hρ₁ hL₀ hk hk' hw hw'
    (near_exponent hCX h1 h2)
  refine hnear.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ hEB.le) hδ)
  linarith

end KineticRiesz.Impl.LaneD.PairLogInverse
