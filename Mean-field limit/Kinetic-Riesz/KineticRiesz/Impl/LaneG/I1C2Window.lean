module

public import KineticRiesz.Impl.LaneG.I1C2Crude
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# I1-C2, node C2-6: conjunct (d), the size of the relative position on the window (lane F)

Source: l.6535 "`|y(h)| ≤ Ch`", l.6615 "`|Y| ≤ Ch`", l.6633 "`|y(hu)| ≤ Ch`", and l.6581 "Use now
`|y| ≥ ct/√N`", on `|t| ≤ h = N^{-H}`.

With `y(t) = r₀ Y(u)`, `u = u₀ + t√κ/r₀`, and eq:logbounds `R ≍ (1+|u|)√(log(2+|u|))` (G's staged
`logOrbit_bounds`, uniform in `b ∈ [b₁,b₂]`):
* upper: `r₀ R ≤ C (r₀(1+U)√L + |t|√(κL))`, with `κL ≤ B₀` and `r₀ = e^{-p²N/λ}` exponentially small;
* lower: `|t|√κ = r₀|u-u₀| ≤ (1+U) r₀ (1+|u|) ≤ C r₀ R`, and `√κ = √(λ/2)/√N`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

theorem compact_p_lower {d : ℕ} {K : Set (PairParam d)} (hK : IsCompact K)
    (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) : ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ k ∈ K, p₁ ≤ k.1 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun k hk => hk.elim⟩
  obtain ⟨k₁, hk₁, hmin⟩ := hK.exists_isMinOn hne
    (continuous_fst : Continuous fun k : PairParam d => k.1).continuousOn
  exact ⟨k₁.1, (hdom k₁ hk₁).1, fun k hk => hmin hk⟩

/-- `e^{-bN} √N ≤ N^{-H}` eventually. -/
theorem eventually_exp_sqrt_le {b H : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-b * N) * Real.sqrt N ≤ (N : ℝ) ^ (-H) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (H + 1 / 2) b hb).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  simp only [Function.comp_apply] at hN
  have e : (N : ℝ) ^ (-H) * (N : ℝ) ^ (H + 1 / 2) = Real.sqrt N := by
    rw [← Real.rpow_add hNpos, Real.sqrt_eq_rpow]
    congr 1
    ring
  have hpos : 0 ≤ (N : ℝ) ^ (-H) := Real.rpow_nonneg hNpos.le _
  calc Real.exp (-b * N) * Real.sqrt N =
        (N : ℝ) ^ (-H) * ((N : ℝ) ^ (H + 1 / 2) * Real.exp (-b * N)) := by rw [← e]; ring
    _ ≤ (N : ℝ) ^ (-H) * 1 := mul_le_mul_of_nonneg_left hN hpos
    _ = _ := mul_one _

/-- Upper bound, scalar form. -/
theorem window_upper_scalar {R r u u₀ t κ L C₀ U B₀ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hR : R ≤ C₀ * ((1 + |u|) * Real.sqrt L)) (hC₀ : 0 ≤ C₀)
    (hu : u = u₀ + t * Real.sqrt κ / r) (hu₀ : |u₀| ≤ U) (hκL : κ * L ≤ B₀) :
    r * R ≤ C₀ * (r * (1 + U) * Real.sqrt L + |t| * Real.sqrt B₀) := by
  have hsL : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hs0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg _
  have h1 : r * (1 + |u|) ≤ r * (1 + U) + |t| * Real.sqrt κ := by
    have : |u| ≤ U + |t| * Real.sqrt κ / r := by
      rw [hu]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos hr]
      linarith
    have e : r * (|t| * Real.sqrt κ / r) = |t| * Real.sqrt κ := by field_simp
    nlinarith
  have h2 : Real.sqrt κ * Real.sqrt L ≤ Real.sqrt B₀ := by
    rw [← Real.sqrt_mul hκ.le]; exact Real.sqrt_le_sqrt hκL
  have h3 : r * (1 + |u|) * Real.sqrt L ≤ r * (1 + U) * Real.sqrt L + |t| * Real.sqrt B₀ := by
    have := mul_le_mul_of_nonneg_right h1 hsL
    have h4 : |t| * Real.sqrt κ * Real.sqrt L ≤ |t| * Real.sqrt B₀ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  calc r * R ≤ r * (C₀ * ((1 + |u|) * Real.sqrt L)) := mul_le_mul_of_nonneg_left hR hr.le
    _ = C₀ * (r * (1 + |u|) * Real.sqrt L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hC₀

/-- Lower bound, scalar form. -/
theorem window_lower_scalar {R r u u₀ t κ L c₀ U : ℝ} (hr : 0 < r) (hc₀ : 0 < c₀) (hU : 0 ≤ U)
    (hR : c₀ * ((1 + |u|) * Real.sqrt L) ≤ R) (hL2 : Real.log 2 ≤ L)
    (hu : u = u₀ + t * Real.sqrt κ / r) (hu₀ : |u₀| ≤ U) :
    c₀ * Real.sqrt (Real.log 2) * (|t| * Real.sqrt κ) / (1 + U) ≤ r * R := by
  have hs0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg _
  have hl : Real.sqrt (Real.log 2) ≤ Real.sqrt L := Real.sqrt_le_sqrt hL2
  have hl0 : 0 ≤ Real.sqrt (Real.log 2) := Real.sqrt_nonneg _
  have h1 : |t| * Real.sqrt κ ≤ (1 + U) * (r * (1 + |u|)) := by
    have e : |t| * Real.sqrt κ = r * |u - u₀| := by
      rw [hu, add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos hr]
      field_simp
    rw [e]
    have : |u - u₀| ≤ (1 + U) * (1 + |u|) := by
      have := abs_sub u u₀
      nlinarith [abs_nonneg u]
    nlinarith
  have hU1 : 0 < 1 + U := by linarith
  rw [div_le_iff₀ hU1]
  have h2 : c₀ * Real.sqrt (Real.log 2) * (|t| * Real.sqrt κ) ≤
      c₀ * Real.sqrt (Real.log 2) * ((1 + U) * (r * (1 + |u|))) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : c₀ * Real.sqrt (Real.log 2) * (r * (1 + |u|)) ≤ c₀ * Real.sqrt L * (r * (1 + |u|)) := by
    have : 0 ≤ r * (1 + |u|) := by positivity
    have := mul_le_mul_of_nonneg_left hl hc₀.le
    nlinarith
  have h4 : r * (c₀ * ((1 + |u|) * Real.sqrt L)) ≤ r * R := mul_le_mul_of_nonneg_left hR hr.le
  nlinarith

/-- `κ log(2+|u|) ≤ B₀` on `|t| ≤ 1`, `κ ≤ λ`, `0 ≤ p ≤ p₂`, `|u₀| ≤ U`. -/
theorem kappa_log_le_B0 {κ u₀ t p lam U p₂ : ℝ} (hκ : 0 < κ) (hκl : κ ≤ lam)
    (hp : 0 ≤ p) (hkp : p ≤ p₂) (hu₀ : |u₀| ≤ U) (ht1 : |t| ≤ 1) :
    κ * Real.log (2 + |lu κ u₀ t p|) ≤ lam * (3 + U + lam) + p₂ ^ 2 / 2 := by
  set s := Real.sqrt κ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt hκ.le
  have hlam : 0 < lam := hκ.trans_le hκl
  have hs1 : s ≤ 1 + κ := by
    have := sq_nonneg (s - 1)
    nlinarith
  have hsl : s ≤ 1 + lam := by linarith
  have hL := kappa_log_le (u₀ := u₀) (t := t) (p := p) hκ
  have hk1 : p ^ 2 ≤ p₂ ^ 2 := pow_le_pow_left₀ hp hkp 2
  have hts : |t| * s ≤ 1 + lam := by
    calc |t| * s ≤ 1 * (1 + lam) := mul_le_mul ht1 hsl hs0 zero_le_one
      _ = 1 + lam := one_mul _
  have hX : κ * (2 + |u₀| + |t| * s) ≤ lam * (3 + U + lam) := by
    have : 2 + |u₀| + |t| * s ≤ 3 + U + lam := by linarith
    exact mul_le_mul hκl this (by positivity) hlam.le
  linarith

/-- Conjunct (d) of I1-C2 for the witness `Psi lam`: `|y(t)| ≤ C h` and `|y(t)| ≥ c|t|/√N` on
`|t| ≤ h = N^{-H}`. -/
theorem Psi_window {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, |t| ≤ (N : ℝ) ^ (-H) →
      ‖(Psi lam N k t 0).1‖ ≤ C * (N : ℝ) ^ (-H) ∧
        c * |t| / Real.sqrt N ≤ ‖(Psi lam N k t 0).1‖ := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  obtain ⟨⟨c₀, C₀, hc₀, hcC⟩, -⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  set B₀ := lam * (3 + U + lam) + p₂ ^ 2 / 2 with hB₀
  refine ⟨c₀ * Real.sqrt (Real.log 2) * Real.sqrt (lam / 2) / (1 + U),
    C₀ * ((1 + U) * Real.sqrt (2 * B₀ / lam) + Real.sqrt B₀), by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity, ?_⟩
  filter_upwards [eventually_exp_sqrt_le (b := p₁ ^ 2 / lam) (H := H) (by positivity),
    eventually_ge_atTop 1] with N hsmall hN1 k hk t ht
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hN0 : 0 < N := hN1
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hnpos : (0 : ℝ) < N := by linarith
  have hκe : pairKappa 0 lam N = lam / (2 * N) := pairKappa_zero_eq lam N
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN0
  have hκl : pairKappa 0 lam N ≤ lam := by
    rw [hκe, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * N by linarith) hlam.le
    linarith
  have ht1 : |t| ≤ 1 := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith))
  have hP := isLogPair_logPair (hb rfl)
  set κ := pairKappa 0 lam N with hκdef
  set r := lr κ k.1 with hrdef
  set u := lu κ k.2.2.2.2 t k.1 with hudef
  have hr0 : 0 < r := lr_pos κ k.1
  have hnorm : ‖(Psi lam N k t 0).1‖ = r * ‖(logPair k.2.1).1 u‖ :=
    norm_planeMap_lpos hA hB hAB _ _ _ _ _
  rw [hnorm]
  obtain ⟨hlo, hup⟩ := hcC k.2.1 hkb _ _ hP u
  set L := Real.log (2 + |u|) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith [abs_nonneg u])
  have hL0 : 0 ≤ L := (Real.log_nonneg one_le_two).trans hL2
  have huu : u = k.2.2.2.2 + t * Real.sqrt κ / r := rfl
  have hΛ : 0 < (1 + |u|) * Real.sqrt L :=
    mul_pos (by positivity) (Real.sqrt_pos.2 ((Real.log_pos one_lt_two).trans_le hL2))
  have hC₀ : 0 ≤ C₀ := by
    by_contra hneg
    have h1 : C₀ * ((1 + |u|) * Real.sqrt L) < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hΛ
    have h2 : 0 < c₀ * ((1 + |u|) * Real.sqrt L) := mul_pos hc₀ hΛ
    linarith
  have hκL : κ * L ≤ B₀ := kappa_log_le_B0 hκ hκl hp.le hkp hku ht1
  constructor
  · have h1 := window_upper_scalar hr0 hκ hup hC₀ huu hku hκL
    -- `√L ≤ √(2B₀/λ) √N`
    have hB0 : 0 ≤ B₀ := le_trans (mul_nonneg hκ.le hL0) hκL
    have hsL : Real.sqrt L ≤ Real.sqrt (2 * B₀ / lam) * Real.sqrt N := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have e : 2 * B₀ / lam * N = B₀ / κ := by rw [hκe]; field_simp
      rw [e, le_div_iff₀ hκ]; linarith
    -- `r ≤ e^{-(p₁²/λ) N}`
    have hrexp : r ≤ Real.exp (-(p₁ ^ 2 / lam) * N) := by
      rw [hrdef, lr]
      apply Real.exp_le_exp.2
      have e : -(k.1 ^ 2) / (2 * κ) = -(k.1 ^ 2 / lam) * N := by rw [hκe]; field_simp
      rw [e]
      have : p₁ ^ 2 / lam ≤ k.1 ^ 2 / lam :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hp₁.le (hK1 k hk) 2) hlam.le
      nlinarith
    have hrN : r * Real.sqrt L ≤ Real.sqrt (2 * B₀ / lam) * (N : ℝ) ^ (-H) := by
      have hs2 : 0 ≤ Real.sqrt (2 * B₀ / lam) := Real.sqrt_nonneg _
      calc r * Real.sqrt L ≤ r * (Real.sqrt (2 * B₀ / lam) * Real.sqrt N) :=
            mul_le_mul_of_nonneg_left hsL hr0.le
        _ = Real.sqrt (2 * B₀ / lam) * (r * Real.sqrt N) := by ring
        _ ≤ Real.sqrt (2 * B₀ / lam) * (Real.exp (-(p₁ ^ 2 / lam) * N) * Real.sqrt N) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrexp (Real.sqrt_nonneg _)) hs2
        _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hs2
    have h2 : r * (1 + U) * Real.sqrt L + |t| * Real.sqrt B₀ ≤
        ((1 + U) * Real.sqrt (2 * B₀ / lam) + Real.sqrt B₀) * (N : ℝ) ^ (-H) := by
      have a1 : r * (1 + U) * Real.sqrt L ≤ (1 + U) * (Real.sqrt (2 * B₀ / lam) * (N : ℝ) ^ (-H)) := by
        rw [show r * (1 + U) * Real.sqrt L = (1 + U) * (r * Real.sqrt L) by ring]
        exact mul_le_mul_of_nonneg_left hrN (by linarith)
      have a2 : |t| * Real.sqrt B₀ ≤ (N : ℝ) ^ (-H) * Real.sqrt B₀ :=
        mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)
      have e : ((1 + U) * Real.sqrt (2 * B₀ / lam) + Real.sqrt B₀) * (N : ℝ) ^ (-H) =
          (1 + U) * (Real.sqrt (2 * B₀ / lam) * (N : ℝ) ^ (-H)) + (N : ℝ) ^ (-H) * Real.sqrt B₀ := by
        ring
      linarith
    calc r * ‖(logPair k.2.1).1 u‖ ≤ C₀ * (r * (1 + U) * Real.sqrt L + |t| * Real.sqrt B₀) := h1
      _ ≤ C₀ * (((1 + U) * Real.sqrt (2 * B₀ / lam) + Real.sqrt B₀) * (N : ℝ) ^ (-H)) :=
          mul_le_mul_of_nonneg_left h2 hC₀
      _ = _ := by ring
  · have h1 := window_lower_scalar hr0 hc₀ hU hlo hL2 huu hku
    have hsκ : Real.sqrt κ = Real.sqrt (lam / 2) / Real.sqrt N := by
      rw [hκe, show lam / (2 * (N : ℝ)) = lam / 2 / N by ring, Real.sqrt_div (by positivity)]
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hnpos
    have e : c₀ * Real.sqrt (Real.log 2) * Real.sqrt (lam / 2) / (1 + U) * |t| / Real.sqrt N =
        c₀ * Real.sqrt (Real.log 2) * (|t| * Real.sqrt κ) / (1 + U) := by
      rw [hsκ]; field_simp
    rw [e]
    exact h1

end KineticRiesz.Impl.LaneG.I1C2
