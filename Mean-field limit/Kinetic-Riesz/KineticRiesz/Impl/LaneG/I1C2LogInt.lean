module

public import KineticRiesz.Impl.LaneG.I1C2Window
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# I1-C2, node C2-8: conjunct (f), eq:logbounds in integrated form (lane F)

Source l.6600-6604: `(1/h)∫₀^h t² M(t) dt ≤ C ∫₀¹ du / log(2 + hu√κ/r₀) = o(1)`, with `κ|y|⁻² ≤ CM`
(l.6559).

Pointwise, `t²κ = r₀²|u-u₀|² ≤ (1+U)² r₀²(1+|u|)²` and `|y|² = r₀² R² ≥ c₀² r₀²(1+|u|)² log(2+|u|)`
(eq:logbounds), so `t²κ/|y|² ≤ (1+U)²/(c₀² log(2+|u|))`. This is bounded by `A = (1+U)²/(c₀² log 2)`,
and is `≤ ε/4` once `|t| ≥ δh`, because there `|u| ≥ δh√κ/r₀ - U` and `h√κ/r₀ ≥ √(λ/2) N^{-H-1/2} e^{p₁²N/λ}`
is eventually huge. Splitting `[-h,h]` at `±δh` gives the average `≤ ε/2 + 2δA ≤ ε`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.LaneG

/-- `e^{-bN} √N ≤ η N^{-H}` eventually, for every `η > 0`. -/
theorem eventually_exp_sqrt_le_mul {b H η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-b * N) * Real.sqrt N ≤ η * (N : ℝ) ^ (-H) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (H + 1 / 2) b hb).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (ge_mem_nhds hη), eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  simp only [Function.comp_apply] at hN
  have e : (N : ℝ) ^ (-H) * (N : ℝ) ^ (H + 1 / 2) = Real.sqrt N := by
    rw [← Real.rpow_add hNpos, Real.sqrt_eq_rpow]
    congr 1
    ring
  have hpos : 0 ≤ (N : ℝ) ^ (-H) := Real.rpow_nonneg hNpos.le _
  calc Real.exp (-b * N) * Real.sqrt N =
        (N : ℝ) ^ (-H) * ((N : ℝ) ^ (H + 1 / 2) * Real.exp (-b * N)) := by rw [← e]; ring
    _ ≤ (N : ℝ) ^ (-H) * η := mul_le_mul_of_nonneg_left hN hpos
    _ = _ := mul_comm _ _

/-- Average over `[-h,h]` of a continuous function bounded by `A`, and by `e` on `|t| ≥ δh`. -/
theorem avg_le_of_split {f : ℝ → ℝ} {h δ A e : ℝ} (hh : 0 < h) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (he0 : 0 ≤ e) (hf : Continuous f) (hA : ∀ t ∈ Icc (-h) h, f t ≤ A)
    (he : ∀ t ∈ Icc (-h) h, δ * h ≤ |t| → f t ≤ e) :
    h⁻¹ * ∫ t in (-h)..h, f t ≤ 2 * e + 2 * δ * A := by
  have hδh : δ * h ≤ h := by nlinarith
  have hδh0 : 0 ≤ δ * h := by positivity
  have ii : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have split : ∫ t in (-h)..h, f t =
      (∫ t in (-h)..(-(δ * h)), f t) + (∫ t in (-(δ * h))..(δ * h), f t) +
        ∫ t in (δ * h)..h, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _),
      intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _)]
  have b1 : ∫ t in (-h)..(-(δ * h)), f t ≤ (h - δ * h) * e := by
    have := intervalIntegral.integral_mono_on (show -h ≤ -(δ * h) by linarith) (ii _ _)
      (intervalIntegrable_const (c := e)) (fun t ht => he t ⟨ht.1, by linarith [ht.2]⟩
        (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have b2 : ∫ t in (-(δ * h))..(δ * h), f t ≤ (2 * (δ * h)) * A := by
    have := intervalIntegral.integral_mono_on (show -(δ * h) ≤ δ * h by linarith) (ii _ _)
      (intervalIntegrable_const (c := A)) (fun t ht => hA t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have b3 : ∫ t in (δ * h)..h, f t ≤ (h - δ * h) * e := by
    have := intervalIntegral.integral_mono_on hδh (ii _ _)
      (intervalIntegrable_const (c := e)) (fun t ht => he t ⟨by linarith [ht.1], ht.2⟩
        (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  rw [split]
  have hsum : (∫ t in (-h)..(-(δ * h)), f t) + (∫ t in (-(δ * h))..(δ * h), f t) +
      (∫ t in (δ * h)..h, f t) ≤ 2 * h * e + 2 * δ * A * h := by
    have : (h - δ * h) * e ≤ h * e := by nlinarith
    nlinarith
  calc h⁻¹ * ((∫ t in (-h)..(-(δ * h)), f t) + (∫ t in (-(δ * h))..(δ * h), f t) +
        ∫ t in (δ * h)..h, f t) ≤ h⁻¹ * (2 * h * e + 2 * δ * A * h) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hh.le)
    _ = 2 * e + 2 * δ * A := by field_simp

/-- Pointwise: `t²κ/|y|² ≤ (1+U)²/(c₀² L)` from eq:logbounds. -/
theorem ratio_le_scalar {R r u u₀ t κ L c₀ U : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hc₀ : 0 < c₀)
    (hU : 0 ≤ U) (hR : c₀ * ((1 + |u|) * Real.sqrt L) ≤ R) (hL : 0 < L)
    (hu : u = u₀ + t * Real.sqrt κ / r) (hu₀ : |u₀| ≤ U) :
    t ^ 2 * κ / (r * R) ^ 2 ≤ (1 + U) ^ 2 / (c₀ ^ 2 * L) := by
  have hs0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg _
  set X := r * (1 + |u|) with hX
  have hX0 : 0 < X := by positivity
  have h1 : |t| * Real.sqrt κ ≤ (1 + U) * X := by
    have e : |t| * Real.sqrt κ = r * |u - u₀| := by
      rw [hu, add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos hr]
      field_simp
    rw [e, hX]
    have : |u - u₀| ≤ (1 + U) * (1 + |u|) := by
      have := abs_sub u u₀
      nlinarith [abs_nonneg u]
    nlinarith
  have ht2 : t ^ 2 * κ ≤ ((1 + U) * X) ^ 2 := by
    have e : t ^ 2 * κ = (|t| * Real.sqrt κ) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hκ]
    rw [e]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hsL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hRX : c₀ * X * Real.sqrt L ≤ r * R := by
    have := mul_le_mul_of_nonneg_left hR hr.le
    rw [hX]; nlinarith
  have hR2 : c₀ ^ 2 * L * X ^ 2 ≤ (r * R) ^ 2 := by
    have h0 : 0 ≤ c₀ * X * Real.sqrt L := by positivity
    have := pow_le_pow_left₀ h0 hRX 2
    rw [mul_pow, mul_pow, hsL] at this
    linarith
  have hrR : 0 < (r * R) ^ 2 := by
    have : 0 < c₀ ^ 2 * L * X ^ 2 := by positivity
    linarith
  rw [div_le_div_iff₀ hrR (by positivity)]
  have a1 := mul_le_mul_of_nonneg_right ht2 (by positivity : (0 : ℝ) ≤ c₀ ^ 2 * L)
  have a2 := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ (1 + U) ^ 2)
  nlinarith

theorem continuous_Psi_fst {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (hb : 0 < k.2.1) :
    Continuous fun t => (Psi lam N k t 0).1 := by
  obtain ⟨hc3, -⟩ := IsLogPair.contDiff (isLogPair_logPair hb)
  have e : (fun t => (Psi lam N k t 0).1) = fun t => planeCLM k.2.2.1 k.2.2.2.1
      (((lr (pairKappa 0 lam N) k.1 : ℝ) : ℂ) * (logPair k.2.1).1
        (k.2.2.2.2 + t * Real.sqrt (pairKappa 0 lam N) / lr (pairKappa 0 lam N) k.1)) := by
    funext t; rw [planeCLM_apply]; rfl
  rw [e]
  exact (planeCLM _ _).continuous.comp (continuous_const.mul (hc3.continuous.comp
    (continuous_const.add ((continuous_id.mul continuous_const).div_const _))))

theorem lr_le_exp {lam p p₁ : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N) (hp₁ : 0 ≤ p₁)
    (hp : p₁ ≤ p) : lr (pairKappa 0 lam N) p ≤ Real.exp (-(p₁ ^ 2 / lam) * N) := by
  have hκe : pairKappa 0 lam N = lam / (2 * N) := pairKappa_zero_eq lam N
  have hnpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lr]
  apply Real.exp_le_exp.2
  have e : -(p ^ 2) / (2 * pairKappa 0 lam N) = -(p ^ 2 / lam) * N := by rw [hκe]; field_simp
  rw [e]
  have : p₁ ^ 2 / lam ≤ p ^ 2 / lam :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hp₁ hp 2) hlam.le
  nlinarith

theorem key_scalar {r sN h η E δ S : ℝ} (hsN : 0 < sN) (hE : 0 < E) (hrN : r * sN ≤ η * h)
    (hη : E * η = δ * S) : E * r ≤ δ * h * (S / sN) := by
  rw [mul_div_assoc', le_div_iff₀ hsN]
  have h1 := mul_le_mul_of_nonneg_left hrN hE.le
  have e2 : E * (η * h) = δ * h * S := by rw [← mul_assoc, hη]; ring
  linarith

theorem far_scalar {r u u₀ t sκ δ h U Q : ℝ} (hr0 : 0 < r) (hru : r * |u - u₀| = |t| * sκ)
    (hsκ : 0 ≤ sκ) (hu₀ : |u₀| ≤ U) (ht : δ * h ≤ |t|)
    (key : (Real.exp Q + U) * r ≤ δ * h * sκ) : Q ≤ Real.log (2 + |u|) := by
  have h1 : |u - u₀| ≤ |u| + U := by
    have := abs_sub u u₀; linarith
  have h2 : δ * h * sκ ≤ |t| * sκ := mul_le_mul_of_nonneg_right ht hsκ
  have h3 : r * |u - u₀| ≤ r * (|u| + U) := mul_le_mul_of_nonneg_left h1 hr0.le
  have h4 : Real.exp Q * r ≤ |u| * r := by linarith
  have hu1 : Real.exp Q ≤ |u| := le_of_mul_le_mul_right h4 hr0
  rw [← Real.log_exp Q]
  exact Real.log_le_log (Real.exp_pos _) (by linarith)

/-- Conjunct (f) of I1-C2 for the witness `Psi lam`: `h⁻¹ ∫_{-h}^{h} t² κ |y(t)|⁻² dt → 0`. -/
theorem Psi_logInt {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k ∈ K,
      ((N : ℝ) ^ (-H))⁻¹ * ∫ t in (-(N : ℝ) ^ (-H))..((N : ℝ) ^ (-H)),
        t ^ 2 * pairKappa 0 lam N / ‖(Psi lam N k t 0).1‖ ^ 2 ≤ ε := by
  intro ε hε
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  obtain ⟨⟨c₀, C₀, hc₀, hcC⟩, -⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A := (1 + U) ^ 2 / (c₀ ^ 2 * Real.log 2) with hA
  have hA0 : 0 ≤ A := by positivity
  set δ := min 1 (ε / (4 * (A + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδA : 2 * δ * A ≤ ε / 2 := by
    have h1 : δ ≤ ε / (4 * (A + 1)) := min_le_right _ _
    have h2 : δ * (4 * (A + 1)) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set Q := 4 * (1 + U) ^ 2 / (c₀ ^ 2 * ε) with hQ
  set η := δ * Real.sqrt (lam / 2) / (Real.exp Q + U) with hη
  have hη0 : 0 < η := by
    have : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (by positivity)
    have : 0 < Real.exp Q + U := by positivity
    positivity
  filter_upwards [eventually_exp_sqrt_le_mul (b := p₁ ^ 2 / lam) (H := H) (by positivity) hη0,
    eventually_ge_atTop 1] with N hsmall hN1 k hk
  obtain ⟨hp, -, hb, hA', hB', hAB⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hN0 : 0 < N := hN1
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hnpos : (0 : ℝ) < N := by linarith
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hnpos
  set h := (N : ℝ) ^ (-H) with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos hnpos _
  have hκe : pairKappa 0 lam N = lam / (2 * N) := pairKappa_zero_eq lam N
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN0
  have hP := isLogPair_logPair (hb rfl)
  set κ := pairKappa 0 lam N with hκdef
  set r := lr κ k.1 with hrdef
  have hr0 : 0 < r := lr_pos κ k.1
  have hsκ : Real.sqrt κ = Real.sqrt (lam / 2) / Real.sqrt N := by
    rw [hκe, show lam / (2 * (N : ℝ)) = lam / 2 / N by ring, Real.sqrt_div (by positivity)]
  have hrexp : r ≤ Real.exp (-(p₁ ^ 2 / lam) * N) := lr_le_exp hlam hN0 hp₁.le (hK1 k hk)
  have hrN : r * Real.sqrt N ≤ η * h :=
    (mul_le_mul_of_nonneg_right hrexp hsN.le).trans hsmall
  -- `(e^Q + U) r ≤ δ h √κ`
  have key : (Real.exp Q + U) * r ≤ δ * h * Real.sqrt κ := by
    rw [hsκ]
    exact key_scalar hsN (by positivity) hrN (by rw [hη]; field_simp)
  -- the integrand
  set f : ℝ → ℝ := fun t => t ^ 2 * κ / ‖(Psi lam N k t 0).1‖ ^ 2 with hf
  have hnorm : ∀ t, ‖(Psi lam N k t 0).1‖ = r * ‖(logPair k.2.1).1 (lu κ k.2.2.2.2 t k.1)‖ :=
    fun t => norm_planeMap_lpos hA' hB' hAB _ _ _ _ _
  have hne : ∀ t, ‖(Psi lam N k t 0).1‖ ^ 2 ≠ 0 := fun t => by
    rw [hnorm]
    exact pow_ne_zero 2 (mul_pos hr0 (norm_pos_iff.2 (hP.ne _))).ne'
  have hfc : Continuous f :=
    ((continuous_id.pow 2).mul continuous_const).div
      ((continuous_Psi_fst lam N k (hb rfl)).norm.pow 2) hne
  have hpt : ∀ t, f t ≤ (1 + U) ^ 2 / (c₀ ^ 2 * Real.log (2 + |lu κ k.2.2.2.2 t k.1|)) := by
    intro t
    have hL : 0 < Real.log (2 + |lu κ k.2.2.2.2 t k.1|) :=
      Real.log_pos (by linarith [abs_nonneg (lu κ k.2.2.2.2 t k.1)])
    show t ^ 2 * κ / ‖(Psi lam N k t 0).1‖ ^ 2 ≤ _
    rw [hnorm]
    exact ratio_le_scalar hr0 hκ.le hc₀ hU (hcC k.2.1 hkb _ _ hP _).1 hL rfl hku
  have hfA : ∀ t ∈ Icc (-h) h, f t ≤ A := by
    intro t _
    refine (hpt t).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log two_pos (by linarith [abs_nonneg (lu κ k.2.2.2.2 t k.1)])) (by positivity)
  have hfe : ∀ t ∈ Icc (-h) h, δ * h ≤ |t| → f t ≤ ε / 4 := by
    intro t _ ht
    set u := lu κ k.2.2.2.2 t k.1 with hu
    have hru : r * |u - k.2.2.2.2| = |t| * Real.sqrt κ := by
      rw [hu, lu, add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos hr0]
      field_simp
    have hLQ := far_scalar hr0 hru (Real.sqrt_nonneg _) hku ht key
    have hQ0 : 0 < Q := by positivity
    refine (hpt t).trans ?_
    calc (1 + U) ^ 2 / (c₀ ^ 2 * Real.log (2 + |u|)) ≤ (1 + U) ^ 2 / (c₀ ^ 2 * Q) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hLQ (by positivity))
      _ = ε / 4 := by rw [hQ]; field_simp
  have := avg_le_of_split hh hδ0.le hδ1 (by positivity : (0 : ℝ) ≤ ε / 4) hfc hfA hfe
  have e : (-(N : ℝ) ^ (-H)) = -h := rfl
  show h⁻¹ * ∫ t in (-h)..h, f t ≤ ε
  linarith

end KineticRiesz.Impl.LaneG.I1C2
