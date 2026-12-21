module

public import KineticRiesz.Impl.LaneC.LemFieldderYoungConv
public import KineticRiesz.Impl.LaneC.LemFieldderEuclid
public import KineticRiesz.Impl.LaneC.LemFieldderA2Mom

/-!
# lem:fieldder node 14 (A3): the mean kernel via Young's convolution inequality (l.2357-2369)

"writing `d(x) = ∫ |D_{ik}| f_t(x,v) dv`, we obtain by Hölder and eq:fieldlp
`∫ d^{p₀} ≤ ∫ ρ^{p₀-1} ∫ |D|^{p₀} f_t ≤ C H^{2p₀}`, `‖d‖₁ ≤ C H²`. Choose `1/p₁ = 1 + 1/p₂ − 1/p₀` ...
Young's convolution inequality, boundedness of `ρ_{f_t}` and its unit mass imply
`‖E_k D_{ik} L_t(z_k, z_n)‖_{L^{p₂}_n} ≤ C‖d * (1_{|·|≤1}|·|^{-α})‖_{p₂} + C‖d‖₁ ≤ C H²`."

`a3_young`: for a probability law `ν = volume.withDensity F` on phase space whose position
marginal density is bounded (`∫ F(x,·) dv ≤ R`), any measurable `G ≥ 0` with `∫ G^{p₀} dν ≤ b^{p₀}`
satisfies `∫ (∫ G(x)(1 + |x−y|^{-α}) dν(x))^{p₂} dν(y) ≤ a3Const · b^{p₂}`, where `α p₁ < d`.
Consumer: the A2 mean term (`γ` input of `a2_term2`), with `G = ‖∂_{v_k}P_{i·}‖` and the pointwise
bound `|L_t(x,y)| ≤ C(1 + |x−y|^{-α})` (`Lt_norm_le`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Metric
open scoped ENNReal

variable {d : ℕ}

/-- The truncated Riesz kernel `1_{|ξ|≤1} |ξ|^{-α}`. -/
@[expose] def kTrunc (α : ℝ) : Pos d → ℝ≥0∞ :=
  (closedBall (0 : Pos d) 1).indicator fun ξ => ENNReal.ofReal (‖ξ‖ ^ (-α))

theorem measurable_kTrunc (α : ℝ) : Measurable (kTrunc (d := d) α) :=
  (measurable_norm_rpow α).indicator measurableSet_closedBall

theorem kTrunc_sub_comm (α : ℝ) (x y : Pos d) : kTrunc α (x - y) = kTrunc α (y - x) := by
  simp only [kTrunc, indicator, mem_closedBall, dist_zero_right, norm_sub_rev]

/-- `1 + |ξ|^{-α} ≤ 2 + 1_{|ξ|≤1}|ξ|^{-α}` for `α ≥ 0`. -/
theorem one_add_rpow_le_kTrunc {α : ℝ} (hα0 : 0 ≤ α) (ξ : Pos d) :
    ENNReal.ofReal (1 + ‖ξ‖ ^ (-α)) ≤ 2 + kTrunc α ξ := by
  rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
  by_cases h : ‖ξ‖ ≤ 1
  · have hk : kTrunc α ξ = ENNReal.ofReal (‖ξ‖ ^ (-α)) := by
      simp [kTrunc, indicator, h]
    rw [hk]
    exact add_le_add (by norm_num) le_rfl
  · push_neg at h
    have h1 : ‖ξ‖ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith)
    calc 1 + ENNReal.ofReal (‖ξ‖ ^ (-α)) ≤ 1 + 1 :=
          add_le_add le_rfl (ENNReal.ofReal_le_one.2 h1)
      _ = 2 := one_add_one_eq_two
      _ ≤ 2 + kTrunc α ξ := le_add_right le_rfl

/-- `∫ (1_{|ξ|≤1}|ξ|^{-α})^{q} < ∞` for `0 ≤ α q < d`. -/
theorem lintegral_kTrunc_rpow_lt_top {α q : ℝ} (hα0 : 0 ≤ α) (hq : 0 < q) (hαq : α * q < d) :
    ∫⁻ ξ, kTrunc (d := d) α ξ ^ q < ⊤ := by
  obtain ⟨Cb, -, hb⟩ := ball_rpow_bound (d := d) (α := α * q) (by positivity) hαq
  have e : (fun ξ => kTrunc (d := d) α ξ ^ q) =
      (closedBall (0 : Pos d) 1).indicator fun ξ => ENNReal.ofReal (‖ξ‖ ^ (-(α * q))) := by
    funext ξ
    by_cases hξ : ξ ∈ closedBall (0 : Pos d) 1
    · rw [indicator_of_mem hξ, kTrunc, indicator_of_mem hξ,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq.le,
        ← Real.rpow_mul (norm_nonneg _), neg_mul]
    · rw [indicator_of_notMem hξ, kTrunc, indicator_of_notMem hξ, ENNReal.zero_rpow_of_pos hq]
  have h := hb 0 0 (1 / 2) (by norm_num)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  simp only [sub_zero] at h
  rw [e, lintegral_indicator measurableSet_closedBall]
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- The constant of `a3_young`. -/
@[expose] def a3Const (d : ℕ) (R : ℝ≥0∞) (α p₀ p₁ p₂ : ℝ) : ℝ≥0∞ :=
  2 ^ (p₂ - 1) * (2 ^ p₂ + R * (R ^ ((p₀ - 1) / p₀) *
    (∫⁻ ξ, kTrunc (d := d) α ξ ^ p₁) ^ (1 / p₁)) ^ p₂)

theorem a3Const_ne_top {R : ℝ≥0∞} (hR : R ≠ ⊤) {α p₀ p₁ p₂ : ℝ} (hα0 : 0 ≤ α) (hp01 : 1 ≤ p₀)
    (hp11 : 1 ≤ p₁) (hp21 : 1 ≤ p₂) (hαp : α * p₁ < d) : a3Const d R α p₀ p₁ p₂ ≠ ⊤ := by
  have hk := lintegral_kTrunc_rpow_lt_top (d := d) hα0 (by linarith) hαp
  have h0 : 0 ≤ (p₀ - 1) / p₀ := div_nonneg (by linarith) (by linarith)
  unfold a3Const
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top,
      ENNReal.mul_ne_top hR (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h0 hR)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hk.ne)))⟩)

section young

variable {F : Phase d → ℝ≥0∞} (hFm : Measurable F)
include hFm

/-- Position integrals against `ν = volume.withDensity F` with bounded position marginal. -/
theorem a3_pos_le {R : ℝ≥0∞} (hR : ∀ x, ∫⁻ v, F (x, v) ≤ R) {H : Pos d → ℝ≥0∞}
    (hH : Measurable H) : ∫⁻ y, H y.1 ∂(volume.withDensity F) ≤ R * ∫⁻ ξ, H ξ := by
  have hHf : Measurable fun y : Phase d => H y.1 := hH.comp measurable_fst
  have e1 : ∫⁻ y, H y.1 ∂(volume.withDensity F) = ∫⁻ y, F y * H y.1 :=
    lintegral_withDensity_eq_lintegral_mul _ hFm hHf
  have hm : Measurable fun y : Phase d => F y * H y.1 := hFm.mul hHf
  rw [e1, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ x, ∫⁻ v, F (x, v) * H (x, v).1 ∂volume ∂volume
      = ∫⁻ x, (∫⁻ v, F (x, v)) * H x := lintegral_congr fun x => by
        simp only [Pi.mul_apply]
        exact lintegral_mul_const _ (hFm.comp (measurable_const.prodMk measurable_id))
    _ ≤ ∫⁻ x, R * H x := lintegral_mono fun x => mul_le_mul' (hR x) le_rfl
    _ = R * ∫⁻ ξ, H ξ := lintegral_const_mul _ hH

/-- The position marginal `dd(ξ) = ∫ F(ξ,v) G(ξ,v) dv` and the convolution form. -/
theorem a3_conv_eq {G : Phase d → ℝ≥0∞} (hGm : Measurable G) (α : ℝ) (y : Pos d) :
    ∫⁻ x, G x * kTrunc α (x.1 - y) ∂(volume.withDensity F) =
      ∫⁻ ξ, (∫⁻ v, F (ξ, v) * G (ξ, v)) * kTrunc α (y - ξ) := by
  have hk : Measurable fun x : Phase d => kTrunc (d := d) α (x.1 - y) :=
    (measurable_kTrunc α).comp (measurable_fst.sub_const y)
  have hGk : Measurable fun x : Phase d => G x * kTrunc (d := d) α (x.1 - y) := hGm.mul hk
  have e1 : ∫⁻ x, G x * kTrunc α (x.1 - y) ∂(volume.withDensity F) =
      ∫⁻ x, F x * (G x * kTrunc α (x.1 - y)) :=
    lintegral_withDensity_eq_lintegral_mul _ hFm hGk
  have hm : Measurable fun x : Phase d => F x * (G x * kTrunc (d := d) α (x.1 - y)) := hFm.mul hGk
  rw [e1, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  have hFG : Measurable fun v : Pos d => F (ξ, v) * G (ξ, v) :=
    (hFm.comp (measurable_const.prodMk measurable_id)).mul
      (hGm.comp (measurable_const.prodMk measurable_id))
  rw [kTrunc_sub_comm, ← lintegral_mul_const _ hFG]
  refine lintegral_congr fun v => ?_
  dsimp only
  ring

/-- Hölder for the marginal: `∫ dd^{p₀} ≤ R^{p₀-1} ∫ G^{p₀} dν`. -/
theorem a3_marg_le {R : ℝ≥0∞} (hR : ∀ x, ∫⁻ v, F (x, v) ≤ R) {G : Phase d → ℝ≥0∞}
    (hGm : Measurable G) {p₀ : ℝ} (hp01 : 1 ≤ p₀) :
    ∫⁻ ξ, (∫⁻ v, F (ξ, v) * G (ξ, v)) ^ p₀ ≤
      R ^ (p₀ - 1) * ∫⁻ z, G z ^ p₀ ∂(volume.withDensity F) := by
  have hFξ : ∀ ξ, Measurable fun v : Pos d => F (ξ, v) := fun ξ =>
    hFm.comp (measurable_const.prodMk measurable_id)
  have hGξ : ∀ ξ, Measurable fun v : Pos d => G (ξ, v) := fun ξ =>
    hGm.comp (measurable_const.prodMk measurable_id)
  have hpt : ∀ ξ, (∫⁻ v, F (ξ, v) * G (ξ, v)) ^ p₀ ≤
      R ^ (p₀ - 1) * ∫⁻ v, F (ξ, v) * G (ξ, v) ^ p₀ := by
    intro ξ
    have h := lintegral_rpow_le_mass_mul (μ := volume.withDensity fun v => F (ξ, v))
      (hGξ ξ).aemeasurable hp01
    rw [lintegral_withDensity_eq_lintegral_mul _ (hFξ ξ) (hGξ ξ),
      lintegral_withDensity_eq_lintegral_mul _ (hFξ ξ) ((hGξ ξ).pow_const p₀),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    refine h.trans (mul_le_mul' (ENNReal.rpow_le_rpow (hR ξ) (by linarith)) le_rfl)
  calc ∫⁻ ξ, (∫⁻ v, F (ξ, v) * G (ξ, v)) ^ p₀
      ≤ ∫⁻ ξ, R ^ (p₀ - 1) * ∫⁻ v, F (ξ, v) * G (ξ, v) ^ p₀ := lintegral_mono hpt
    _ = R ^ (p₀ - 1) * ∫⁻ ξ, ∫⁻ v, F (ξ, v) * G (ξ, v) ^ p₀ :=
        lintegral_const_mul _ ((hFm.mul (hGm.pow_const p₀)).lintegral_prod_right')
    _ = R ^ (p₀ - 1) * ∫⁻ z, G z ^ p₀ ∂(volume.withDensity F) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hFm (hGm.pow_const p₀),
          Measure.volume_eq_prod, lintegral_prod _ (hFm.mul (hGm.pow_const p₀)).aemeasurable]
        rfl

/-- **A3, Young step** (l.2357-2369). -/
theorem a3_young [IsProbabilityMeasure (volume.withDensity F)] {R : ℝ≥0∞}
    (hR : ∀ x, ∫⁻ v, F (x, v) ≤ R) {α p₀ p₁ p₂ : ℝ} (hα0 : 0 ≤ α) (hp01 : 1 ≤ p₀)
    (hp11 : 1 ≤ p₁) (hp21 : 1 ≤ p₂) (hY : 1 / p₀ + 1 / p₁ = 1 + 1 / p₂)
    {G : Phase d → ℝ≥0∞} (hGm : Measurable G) {b : ℝ≥0∞}
    (hGp : ∫⁻ z, G z ^ p₀ ∂(volume.withDensity F) ≤ b ^ p₀) :
    ∫⁻ y, (∫⁻ x, G x * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α)) ∂(volume.withDensity F)) ^ p₂
      ∂(volume.withDensity F) ≤ a3Const d R α p₀ p₁ p₂ * b ^ p₂ := by
  set ν := volume.withDensity F
  have hp00 : 0 < p₀ := by linarith
  have hp20 : 0 < p₂ := by linarith
  set dd : Pos d → ℝ≥0∞ := fun ξ => ∫⁻ v, F (ξ, v) * G (ξ, v) with hdd
  have hddm : Measurable dd := (hFm.mul hGm).lintegral_prod_right'
  set cv : Pos d → ℝ≥0∞ := fun x => ∫⁻ ξ, dd ξ * kTrunc α (x - ξ) with hcv
  have hcvm : Measurable cv := by
    have : Measurable fun q : Pos d × Pos d => dd q.2 * kTrunc (d := d) α (q.1 - q.2) :=
      (hddm.comp measurable_snd).mul ((measurable_kTrunc α).comp (measurable_fst.sub measurable_snd))
    exact this.lintegral_prod_right'
  set Kk : ℝ≥0∞ := (∫⁻ ξ, kTrunc (d := d) α ξ ^ p₁) ^ (1 / p₁)
  -- ‖d‖₁ ≤ b (Jensen under the probability ν)
  have hA : ∫⁻ x, G x ∂ν ≤ b :=
    (lintegral_le_rpow_of_moment hGm.aemeasurable hp01).trans
      ((ENNReal.rpow_le_rpow hGp (by positivity)).trans_eq (by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp00.ne', ENNReal.rpow_one]))
  -- pointwise in y
  have hpt : ∀ y : Phase d, ∫⁻ x, G x * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α)) ∂ν ≤
      2 * b + cv y.1 := by
    intro y
    calc ∫⁻ x, G x * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α)) ∂ν
        ≤ ∫⁻ x, (2 * G x + G x * kTrunc α (x.1 - y.1)) ∂ν := lintegral_mono fun x => by
          calc G x * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α)) ≤ G x * (2 + kTrunc α (x.1 - y.1)) :=
                mul_le_mul' le_rfl (one_add_rpow_le_kTrunc hα0 _)
            _ = 2 * G x + G x * kTrunc α (x.1 - y.1) := by ring
      _ = 2 * ∫⁻ x, G x ∂ν + ∫⁻ x, G x * kTrunc α (x.1 - y.1) ∂ν := by
          rw [lintegral_add_left (hGm.const_mul 2), lintegral_const_mul _ hGm]
      _ ≤ 2 * b + cv y.1 := by
          rw [a3_conv_eq hFm hGm α y.1]
          exact add_le_add (mul_le_mul' le_rfl hA) le_rfl
  -- Young
  have hYoung : (∫⁻ x, cv x ^ p₂) ^ (1 / p₂) ≤ (R ^ (p₀ - 1) * b ^ p₀) ^ (1 / p₀) * Kk := by
    refine (young_lintegral_pos hp01 hp11 hp20 hY hddm (measurable_kTrunc α)).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow ((a3_marg_le hFm hR hGm hp01).trans
      (mul_le_mul' le_rfl hGp)) (by positivity)) le_rfl
  have hRb : (R ^ (p₀ - 1) * b ^ p₀) ^ (1 / p₀) = R ^ ((p₀ - 1) / p₀) * b := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp00.ne', ENNReal.rpow_one, mul_one_div]
  have hcv2 : ∫⁻ x, cv x ^ p₂ ≤ (R ^ ((p₀ - 1) / p₀) * b * Kk) ^ p₂ := by
    have h := ENNReal.rpow_le_rpow hYoung hp20.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp20.ne', ENNReal.rpow_one, hRb] at h
  calc ∫⁻ y, (∫⁻ x, G x * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α)) ∂ν) ^ p₂ ∂ν
      ≤ ∫⁻ y, 2 ^ (p₂ - 1) * ((2 * b) ^ p₂ + cv y.1 ^ p₂) ∂ν := lintegral_mono fun y =>
        (ENNReal.rpow_le_rpow (hpt y) hp20.le).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp21)
    _ = 2 ^ (p₂ - 1) * ((2 * b) ^ p₂ + ∫⁻ y, cv y.1 ^ p₂ ∂ν) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ 2 ^ (p₂ - 1) * ((2 * b) ^ p₂ + R * (R ^ ((p₀ - 1) / p₀) * b * Kk) ^ p₂) := by
        gcongr
        exact (a3_pos_le hFm hR (hcvm.pow_const p₂)).trans (mul_le_mul' le_rfl hcv2)
    _ = a3Const d R α p₀ p₁ p₂ * b ^ p₂ := by
        simp only [a3Const, Kk]
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hp20.le]
        ring

end young

end KineticRiesz.Impl.LaneC.LemFieldderAux
