module

public import KineticRiesz.Impl.LaneF.DyadicMeans
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# th:class TC-14, second half (l.4545-4549), author A: integrability of `D^{-ar}` under a small-ball volume bound

Source route (coordinator ruling): `|k_ij| ≲ 1 + D^{-a}` (eq:gridJ, F's staged `gridJ_bound`) and
`μ_j{D(x, ·) ≤ ρ} ≲ ρ^{d-q}` (F's staged `volume_gridDist_le` with the density bound). This gives
`E|k_ij|^r ≲ 1 + ∫ D^{-ar} dμ_j < ∞` when `a r < d - q`.

This file holds the measure-theoretic core: if `μ{D ≤ ρ} ≤ A ρ^p` for `0 ≤ ρ ≤ 1` and `0 ≤ b < p`, then
`∫ D^{-b} dμ ≤ μ(X) + A 2^b / (1 - 2^{b-p})`. The proof uses dyadic shells `2^{-(k+1)} < D ≤ 2^{-k}`.

`lintegral_gridDist_rpow_neg_le` specializes this to `μ = densMeas f`. It assumes `f ≤ M`, velocity support in
`B_R`, and plane radii of `x` at most `Rr`. Provenance: it reuses F's staged
`KineticRiesz.Impl.LaneF.lintegral_norm_densMeas_le` (DyadicMeans.lean l.222), which is built on
`volume_gridDist_le` (l.136), unchanged, with `g = 1_{D(x,·) ≤ ρ}`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory Set
open scoped ENNReal

/-- Pointwise dyadic domination of `D^{-b}`. -/
theorem rpow_neg_le_dyadic {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    ENNReal.ofReal (t ^ (-b)) ≤
      1 + ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ b) *
        Set.indicator {u : ℝ | u ≤ (1 / 2 : ℝ) ^ k} 1 t := by
  rcases ht.eq_or_lt with rfl | ht0
  · rcases hb.eq_or_lt with rfl | hb0
    · simp
    · rw [Real.zero_rpow (by linarith), ENNReal.ofReal_zero]; exact bot_le
  rcases le_or_gt 1 t with h1 | h1
  · refine le_trans ?_ le_self_add
    rw [ENNReal.ofReal_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (one_le_one_div ht0 h1.le) (one_lt_two : (1 : ℝ) < 2)
    refine le_trans ?_ (le_add_left (ENNReal.le_tsum n))
    have hmem : t ≤ (1 / 2 : ℝ) ^ n := by
      rw [div_pow, one_pow, ← one_div_one_div t]
      exact one_div_le_one_div_of_le (by positivity) hn1
    rw [Set.indicator_of_mem (show t ∈ {u : ℝ | u ≤ (1 / 2 : ℝ) ^ n} from hmem), Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le, ← one_div]
    exact Real.rpow_le_rpow (by positivity) hn2.le hb

/-- **TC-14 core.** Small-ball volume bound `μ{D ≤ ρ} ≤ A ρ^p` gives `∫ D^{-b} dμ < ∞` for `0 ≤ b < p`. -/
theorem lintegral_rpow_neg_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {D : X → ℝ}
    (hD : Measurable D) (hD0 : ∀ x, 0 ≤ D x) {A p b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hbp : b < p)
    (hvol : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → μ {x | D x ≤ ρ} ≤ ENNReal.ofReal (A * ρ ^ p)) :
    ∫⁻ x, ENNReal.ofReal (D x ^ (-b)) ∂μ ≤
      μ univ + ENNReal.ofReal (A * 2 ^ b / (1 - (2 : ℝ) ^ (b - p))) := by
  set θ : ℝ := (2 : ℝ) ^ (b - p)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hS : ∀ k : ℕ, MeasurableSet {x | D x ≤ (1 / 2 : ℝ) ^ k} := fun k =>
    measurableSet_le hD measurable_const
  -- the term identity `2^{(k+1)b} (2^{-k})^p = 2^b θ^k`
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (k + 1)) ^ b * (A * ((1 / 2 : ℝ) ^ k) ^ p) = A * 2 ^ b * θ ^ k := by
    intro k
    have h1 : ((2 : ℝ) ^ (k + 1)) ^ b = 2 ^ b * ((2 : ℝ) ^ b) ^ k := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_natCast_mul (by norm_num), mul_comm (k : ℝ) b, Real.rpow_mul_natCast (by norm_num)]; ring
    have h2 : ((1 / 2 : ℝ) ^ k) ^ p = (((1 / 2 : ℝ)) ^ p) ^ k := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm (k : ℝ) p, Real.rpow_mul_natCast (by norm_num)]
    have h3 : (2 : ℝ) ^ b * (1 / 2 : ℝ) ^ p = θ := by
      show _ = (2 : ℝ) ^ (b - p)
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, Real.rpow_sub two_pos]; ring
    rw [h1, h2, ← h3, mul_pow]; ring
  calc ∫⁻ x, ENNReal.ofReal (D x ^ (-b)) ∂μ
      ≤ ∫⁻ x, (1 + ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ b) *
          Set.indicator {x | D x ≤ (1 / 2 : ℝ) ^ k} 1 x) ∂μ := by
        refine lintegral_mono fun x => (rpow_neg_le_dyadic (hD0 x) hb).trans_eq ?_
        rfl
    _ = μ univ + ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ b) * μ {x | D x ≤ (1 / 2 : ℝ) ^ k} := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
          lintegral_tsum fun k => Measurable.aemeasurable (by exact (measurable_const.indicator (hS k)).const_mul _)]
        congr 1
        refine tsum_congr fun k => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hS k)), lintegral_indicator_one (hS k)]
    _ ≤ μ univ + ∑' k : ℕ, ENNReal.ofReal (A * 2 ^ b * θ ^ k) := by
        gcongr with k
        refine (mul_le_mul' le_rfl (hvol _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), hterm]
    _ = μ univ + ENNReal.ofReal (A * 2 ^ b / (1 - θ)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one hθ0 hθ1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hθ0 hθ1, div_eq_mul_inv]

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF in
theorem continuous_gridDist_left {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) :
    Continuous fun z : Phase d => gridDist q hq x z.1 :=
  ((continuous_gridDist q hq).comp (Continuous.prodMk_right x)).comp
    (continuous_fst : Continuous (Prod.fst : Pos d × Pos d → Pos d))

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF in
/-- **TC-14, densMeas form.** Under `μ_f = densMeas f` with `0 ≤ f ≤ M` and velocity support in `B_R`, and for
`x` with plane radii `≤ Rr`, `∫ D(x,·)^{-b} dμ_f < ∞` for `0 ≤ b < d - q`, with an explicit constant. -/
theorem lintegral_gridDist_rpow_neg_le {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) {Rr R M b : ℝ}
    (hRr : 0 ≤ Rr) (hxR : ∀ j, planeRadius q hq j x ≤ Rr) (hM : 0 ≤ M) {f : Phase d → ℝ} (hf : Measurable f)
    (hfM : ∀ z, f z ≤ M) (hfR : ∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) (hb : 0 ≤ b) (hbp : b < ((d - q : ℕ) : ℝ)) :
    ∫⁻ z, ENNReal.ofReal (gridDist q hq x z.1 ^ (-b)) ∂(densMeas f) ≤
      densMeas f univ + ENNReal.ofReal
        (M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
            (volume (Metric.closedBall (0 : Pos d) R)).toReal * 2 ^ b /
          (1 - (2 : ℝ) ^ (b - ((d - q : ℕ) : ℝ)))) := by
  have hDc := continuous_gridDist_left q hq x
  refine lintegral_rpow_neg_le _ hDc.measurable (fun z => Real.sqrt_nonneg _) (by positivity) hb hbp ?_
  intro ρ hρ hρ1
  have hS : MeasurableSet {z : Phase d | gridDist q hq x z.1 ≤ ρ} :=
    measurableSet_le hDc.measurable measurable_const
  have h := lintegral_norm_densMeas_le (E := ℝ) q hq x hRr hxR hρ hρ1 zero_le_one hM hf hfM hfR
    (fun z => if gridDist q hq x z.1 ≤ ρ then 1 else 0) (fun z _ => by split_ifs <;> simp)
  calc densMeas f {z | gridDist q hq x z.1 ≤ ρ}
      = ∫⁻ z, ENNReal.ofReal ‖(if gridDist q hq x z.1 ≤ ρ then (1 : ℝ) else 0)‖ ∂(densMeas f) := by
        rw [← lintegral_indicator_one hS]
        refine lintegral_congr fun z => ?_
        by_cases hz : gridDist q hq x z.1 ≤ ρ
        · simp [hz]
        · simp [hz]
    _ ≤ _ := h
    _ = _ := by
        congr 1
        rw [Real.rpow_natCast]; ring

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF in
/-- **TC-14, kernel moment.** If `‖J(z)‖ ≤ C (1 + D(x,z)^{-a})` on the positivity set of `f`, with `1 ≤ r` and
`a r < d - q`, then `∫ ‖J‖^r dμ_f ≤ C^r 2^{r-1} (2 μ_f(univ) + K)`. Here `K` is the constant of
`lintegral_gridDist_rpow_neg_le` at `b = a r`. The bound `|J| ≲ 1 + D^{-a}` is eq:gridJ (F's `gridJ_bound`). -/
theorem lintegral_kernel_rpow_le {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) {Rr R M C a r : ℝ}
    (hRr : 0 ≤ Rr) (hxR : ∀ j, planeRadius q hq j x ≤ Rr) (hM : 0 ≤ M) {f : Phase d → ℝ} (hf : Measurable f)
    (hfM : ∀ z, f z ≤ M) (hfR : ∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : 1 ≤ r)
    (har : a * r < ((d - q : ℕ) : ℝ)) {E : Type*} [NormedAddCommGroup E] (J : Pos d → E)
    (hJ : ∀ z, f z ≠ 0 → ‖J z.1‖ ≤ C * (1 + gridDist q hq x z.1 ^ (-a))) :
    ∫⁻ z, ENNReal.ofReal (‖J z.1‖ ^ r) ∂(densMeas f) ≤
      ENNReal.ofReal C ^ r * 2 ^ (r - 1) * (densMeas f univ + (densMeas f univ + ENNReal.ofReal
        (M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
            (volume (Metric.closedBall (0 : Pos d) R)).toReal * 2 ^ (a * r) /
          (1 - (2 : ℝ) ^ (a * r - ((d - q : ℕ) : ℝ)))))) := by
  have hDc := continuous_gridDist_left q hq x
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hgm : Measurable fun z : Phase d => ENNReal.ofReal (gridDist q hq x z.1 ^ (-(a * r))) :=
    (hDc.measurable.pow_const _).ennreal_ofReal
  have hpt : ∀ᵐ z ∂(densMeas f), ENNReal.ofReal (‖J z.1‖ ^ r) ≤
      ENNReal.ofReal C ^ r * 2 ^ (r - 1) * (1 + ENNReal.ofReal (gridDist q hq x z.1 ^ (-(a * r)))) := by
    refine ae_densMeas_of hf fun z hz => ?_
    have hD0 : 0 ≤ gridDist q hq x z.1 := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0]
    calc ENNReal.ofReal ‖J z.1‖ ^ r
        ≤ (ENNReal.ofReal C * (1 + ENNReal.ofReal (gridDist q hq x z.1 ^ (-a)))) ^ r := by
          refine ENNReal.rpow_le_rpow ?_ hr0
          refine (ENNReal.ofReal_le_ofReal (hJ z hz)).trans_eq ?_
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      _ = ENNReal.ofReal C ^ r * (1 + ENNReal.ofReal (gridDist q hq x z.1 ^ (-a))) ^ r :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0
      _ ≤ ENNReal.ofReal C ^ r * (2 ^ (r - 1) * (1 ^ r + ENNReal.ofReal (gridDist q hq x z.1 ^ (-a)) ^ r)) := by
          gcongr
          exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr
      _ = ENNReal.ofReal C ^ r * 2 ^ (r - 1) * (1 + ENNReal.ofReal (gridDist q hq x z.1 ^ (-(a * r)))) := by
          rw [ENNReal.one_rpow, ENNReal.ofReal_rpow_of_nonneg (x := gridDist q hq x z.1 ^ (-a)) (by positivity) hr0,
            ← Real.rpow_mul hD0, neg_mul, mul_assoc]
  calc ∫⁻ z, ENNReal.ofReal (‖J z.1‖ ^ r) ∂(densMeas f)
      ≤ ∫⁻ z, ENNReal.ofReal C ^ r * 2 ^ (r - 1) *
          (1 + ENNReal.ofReal (gridDist q hq x z.1 ^ (-(a * r)))) ∂(densMeas f) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal C ^ r * 2 ^ (r - 1) * (densMeas f univ +
          ∫⁻ z, ENNReal.ofReal (gridDist q hq x z.1 ^ (-(a * r))) ∂(densMeas f)) := by
        rw [lintegral_const_mul _ (by exact measurable_const.add hgm), lintegral_add_left measurable_const,
          lintegral_const, one_mul]
    _ ≤ _ := by
        gcongr
        exact lintegral_gridDist_rpow_neg_le q hq x hRr hxR hM hf hfM hfR (by positivity) har

end KineticRiesz.Impl.LaneA.ThClass
