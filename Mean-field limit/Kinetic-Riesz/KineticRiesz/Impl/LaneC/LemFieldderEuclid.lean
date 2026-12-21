module

public import KineticRiesz.Impl.LaneC.PairFlow
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Euclidean estimates for eq:weighted (S5)

Consumer: `LemFieldderWeighted` (sec:geometry eq:weighted, l.2034-2037). Contents:
- the scaling of `∫_{B_R} |x|^{-α}`;
- the ball bound `∫_{B(c,2r)} |x-y'|^{-α} ≤ C r^d (r + |c-y'|)^{-α}`;
- the velocity average `∫ m(v) (r + |w + τ v|)^{-α} dv ≤ C (r+τ)^{-α}` for bounded, integrable `m`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz

variable {d : ℕ}

theorem measurable_norm_rpow (α : ℝ) :
    Measurable fun x : Pos d => ENNReal.ofReal (‖x‖ ^ (-α)) :=
  ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)

/-- Scaling: `∫_{B_R} |x|^{-α} = R^{d-α} ∫_{B_1} |x|^{-α}`. -/
theorem lintegral_ball_rpow_scale (α : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in ball (0 : Pos d) R, ENNReal.ofReal (‖x‖ ^ (-α)) =
      ENNReal.ofReal (R ^ (d : ℝ)) * ENNReal.ofReal (R ^ (-α)) *
        ∫⁻ x in ball (0 : Pos d) 1, ENNReal.ofReal (‖x‖ ^ (-α)) := by
  set g : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖x‖ ^ (-α)) with hg
  set G : Pos d → ℝ≥0∞ := (ball (0 : Pos d) R).indicator g with hG
  have hGm : Measurable G := (measurable_norm_rpow α).indicator measurableSet_ball
  have hmap := Measure.map_addHaar_smul (volume : Measure (Pos d)) hR.ne'
  have h1 : ∫⁻ x, G (R • x) = ENNReal.ofReal |(R ^ d)⁻¹| * ∫⁻ x, G x := by
    rw [← lintegral_map hGm (measurable_const_smul R), hmap, lintegral_smul_measure,
      finrank_euclideanSpace_fin, smul_eq_mul]
  have h2 : ∫⁻ x, G (R • x) = ENNReal.ofReal (R ^ (-α)) *
      ∫⁻ x in ball (0 : Pos d) 1, ENNReal.ofReal (‖x‖ ^ (-α)) := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul _
      ((measurable_norm_rpow α).indicator measurableSet_ball)]
    refine lintegral_congr fun x => ?_
    have hmem : R • x ∈ ball (0 : Pos d) R ↔ x ∈ ball (0 : Pos d) 1 := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      constructor
      · intro h; nlinarith [norm_nonneg x]
      · intro h; nlinarith [norm_nonneg x]
    by_cases hx : x ∈ ball (0 : Pos d) 1
    · rw [hG, indicator_of_mem (hmem.2 hx), indicator_of_mem hx, hg]
      simp only
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg _)]
    · rw [hG, indicator_of_notMem (fun h => hx (hmem.1 h)), indicator_of_notMem hx, mul_zero]
  have hd0 : (0 : ℝ) < R ^ d := pow_pos hR d
  have hR' : ENNReal.ofReal (R ^ (d : ℝ)) * ENNReal.ofReal |(R ^ d)⁻¹| = 1 := by
    rw [abs_of_pos (inv_pos.2 hd0), ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      Real.rpow_natCast, mul_inv_cancel₀ hd0.ne', ENNReal.ofReal_one]
  rw [← lintegral_indicator measurableSet_ball]
  change ∫⁻ x, G x = _
  calc ∫⁻ x, G x = ENNReal.ofReal (R ^ (d : ℝ)) * (ENNReal.ofReal |(R ^ d)⁻¹| * ∫⁻ x, G x) := by
        rw [← mul_assoc, hR', one_mul]
    _ = _ := by rw [← h1, h2, mul_assoc]

/-- Translation of the previous scaling. -/
theorem lintegral_ball_rpow_center (α : ℝ) (c : Pos d) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in ball c R, ENNReal.ofReal (‖x - c‖ ^ (-α)) =
      ENNReal.ofReal (R ^ (d : ℝ)) * ENNReal.ofReal (R ^ (-α)) *
        ∫⁻ x in ball (0 : Pos d) 1, ENNReal.ofReal (‖x‖ ^ (-α)) := by
  rw [← lintegral_ball_rpow_scale α hR, ← lintegral_indicator measurableSet_ball,
    ← lintegral_indicator measurableSet_ball]
  have : (fun x => (ball c R).indicator (fun x => ENNReal.ofReal (‖x - c‖ ^ (-α))) x) =
      fun x => (ball (0 : Pos d) R).indicator (fun x => ENNReal.ofReal (‖x‖ ^ (-α))) (x - c) := by
    funext x
    by_cases hx : x ∈ ball c R
    · have hx' : x - c ∈ ball (0 : Pos d) R := by
        rwa [mem_ball_zero_iff, ← dist_eq_norm]
      rw [indicator_of_mem hx, indicator_of_mem hx']
    · have hx' : x - c ∉ ball (0 : Pos d) R := by
        rwa [mem_ball_zero_iff, ← dist_eq_norm]
      rw [indicator_of_notMem hx, indicator_of_notMem hx']
  rw [this]
  exact lintegral_sub_right_eq_self _ c

/-- Ball bound: `∫_{B̄(c,2r)} |x-y'|^{-α} ≤ Cb r^d (r + |c-y'|)^{-α}` for `0 ≤ α < d`. -/
theorem ball_rpow_bound {α : ℝ} (hα0 : 0 ≤ α) (hαd : α < d) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (c y' : Pos d) (r : ℝ), 0 < r →
      ∫⁻ x in closedBall c (2 * r), ENNReal.ofReal (‖x - y'‖ ^ (-α)) ≤
        ENNReal.ofReal (Cb * r ^ d * (r + ‖c - y'‖) ^ (-α)) := by
  have hd1 : 1 ≤ d := by
    have : (0 : ℝ) < d := lt_of_le_of_lt hα0 hαd
    exact_mod_cast this
  have hI := KineticRiesz.Impl.LaneC.PairFlow.lintegral_ball_rpow_lt_top (d := d) hd1 hαd
  set I := (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-α))).toReal with hIdef
  set vB := (volume (ball (0 : Pos d) 1)).toReal with hvB
  have hvBt : volume (ball (0 : Pos d) 1) < ⊤ := measure_ball_lt_top
  refine ⟨2 ^ d * vB * (5 / 2) ^ α + 6 ^ d * I * 5 ^ α, by positivity, fun c y' r hr => ?_⟩
  set ρ := ‖c - y'‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hrρ : 0 < r + ρ := by positivity
  rcases le_or_gt (4 * r) ρ with hfar | hnear
  · -- far: the integrand is at most `(5/2)^α (r+ρ)^{-α}`
    have hpt : ∀ x ∈ closedBall c (2 * r), ENNReal.ofReal (‖x - y'‖ ^ (-α)) ≤
        ENNReal.ofReal ((5 / 2) ^ α * (r + ρ) ^ (-α)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hx' : ‖x - c‖ ≤ 2 * r := by rwa [mem_closedBall, dist_eq_norm] at hx
      have hlow : 2 / 5 * (r + ρ) ≤ ‖x - y'‖ := by
        have : ρ ≤ ‖x - y'‖ + ‖x - c‖ := by
          rw [hρ]; calc ‖c - y'‖ = ‖(x - y') - (x - c)‖ := by congr 1; abel
            _ ≤ ‖x - y'‖ + ‖x - c‖ := norm_sub_le _ _
        linarith
      have hpos : 0 < 2 / 5 * (r + ρ) := by positivity
      calc ‖x - y'‖ ^ (-α) ≤ (2 / 5 * (r + ρ)) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
        _ = (5 / 2) ^ α * (r + ρ) ^ (-α) := by
            rw [Real.mul_rpow (by norm_num) hrρ.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2 / 5),
              ← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2 / 5)]
            norm_num
    refine (setLIntegral_mono' measurableSet_closedBall hpt).trans ?_
    rw [setLIntegral_const, Measure.addHaar_closedBall _ _ (by positivity),
      finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hvBt.ne, ← hvB,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : 0 ≤ 6 ^ d * I * 5 ^ α * r ^ d * (r + ρ) ^ (-α) := by positivity
    have e : (5 / 2) ^ α * (r + ρ) ^ (-α) * ((2 * r) ^ d * vB) =
        2 ^ d * vB * (5 / 2) ^ α * r ^ d * (r + ρ) ^ (-α) := by rw [mul_pow]; ring
    rw [e]; nlinarith
  · -- near: `B̄(c,2r) ⊆ B(y',6r)`
    have hsub : closedBall c (2 * r) ⊆ ball y' (6 * r) := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm]
      calc ‖x - y'‖ = ‖(x - c) + (c - y')‖ := by congr 1; abel
        _ ≤ ‖x - c‖ + ‖c - y'‖ := norm_add_le _ _
        _ < 6 * r := by linarith
    refine (lintegral_mono_set hsub).trans ?_
    rw [lintegral_ball_rpow_center α y' (by positivity : (0:ℝ) < 6 * r),
      ← ENNReal.ofReal_toReal hI.ne, ← hIdef, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
    have h1 : (6 * r) ^ (d : ℝ) = 6 ^ d * r ^ d := by
      rw [Real.rpow_natCast, mul_pow]
    have h2 : (6 * r) ^ (-α) ≤ 5 ^ α * (r + ρ) ^ (-α) := by
      calc (6 * r) ^ (-α) ≤ (r + ρ) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hrρ (by linarith) (by linarith)
        _ ≤ 5 ^ α * (r + ρ) ^ (-α) :=
            le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) hα0)
    rw [h1]
    have h5 : 0 ≤ 2 ^ d * vB * (5 / 2) ^ α * r ^ d * (r + ρ) ^ (-α) := by positivity
    have hrd : 0 ≤ (6 : ℝ) ^ d * r ^ d := by positivity
    calc 6 ^ d * r ^ d * (6 * r) ^ (-α) * I ≤ 6 ^ d * r ^ d * (5 ^ α * (r + ρ) ^ (-α)) * I := by
          gcongr
      _ ≤ _ := by nlinarith

/-- Velocity average: for `0 ≤ m ≤ M` with `∫ m ≤ M1`,
`∫ m(v) (r + |w + τ v|)^{-α} dv ≤ Cv (r+τ)^{-α}` for `τ ≥ 0`, `r > 0`. -/
theorem vel_avg_bound {α : ℝ} (hα0 : 0 ≤ α) (hαd : α < d) {m : Pos d → ℝ} (hmm : Measurable m)
    {M M1 : ℝ} (hmb : ∀ v, 0 ≤ m v ∧ m v ≤ M) (hmi : Integrable m) (hmI : ∫ v, m v ≤ M1) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ (w : Pos d) (τ r : ℝ), 0 ≤ τ → 0 < r →
      ∫⁻ v, ENNReal.ofReal (m v) * ENNReal.ofReal ((r + ‖w + τ • v‖) ^ (-α)) ≤
        ENNReal.ofReal (Cv * (r + τ) ^ (-α)) := by
  have hd1 : 1 ≤ d := by
    have : (0 : ℝ) < d := lt_of_le_of_lt hα0 hαd
    exact_mod_cast this
  have hI := KineticRiesz.Impl.LaneC.PairFlow.lintegral_ball_rpow_lt_top (d := d) hd1 hαd
  set I := (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-α))).toReal with hIdef
  have hM0 : 0 ≤ M := (hmb 0).1.trans (hmb 0).2
  have hM10 : 0 ≤ M1 := (integral_nonneg fun v => (hmb v).1).trans hmI
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hm1 : ∫⁻ v, ENNReal.ofReal (m v) ≤ ENNReal.ofReal M1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmi (Eventually.of_forall fun v => (hmb v).1)]
    exact ENNReal.ofReal_le_ofReal hmI
  refine ⟨2 ^ α * (M * I + M1), by positivity, fun w τ r hτ hr => ?_⟩
  have h2a : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα0
  rcases le_or_gt τ r with hτr | hτr
  · -- `(r + |·|)^{-α} ≤ r^{-α} ≤ 2^α (r+τ)^{-α}`
    have hb : r ^ (-α) ≤ 2 ^ α * (r + τ) ^ (-α) := by
      have : (2 * r) ^ (-α) ≤ (r + τ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hr.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at this
      have h2p : (0 : ℝ) < 2 ^ α := by positivity
      calc r ^ (-α) = 2 ^ α * ((2 ^ α)⁻¹ * r ^ (-α)) := by field_simp
        _ ≤ 2 ^ α * (r + τ) ^ (-α) := mul_le_mul_of_nonneg_left this h2p.le
    have hpt : ∀ v, ENNReal.ofReal (m v) * ENNReal.ofReal ((r + ‖w + τ • v‖) ^ (-α)) ≤
        ENNReal.ofReal (2 ^ α * (r + τ) ^ (-α)) * ENNReal.ofReal (m v) := by
      intro v
      rw [mul_comm]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_trans ?_ hb)) le_rfl
      exact Real.rpow_le_rpow_of_nonpos hr (by linarith [norm_nonneg (w + τ • v)]) (by linarith)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul (f := fun v => ENNReal.ofReal (m v)) _ hmm.ennreal_ofReal]
    refine (mul_le_mul' le_rfl hm1).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (r + τ) ^ (-α) := by positivity
    have : 0 ≤ 2 ^ α * (r + τ) ^ (-α) * (M * I) := by positivity
    nlinarith
  · -- `τ > r`: scale out `τ`
    have hτ0 : 0 < τ := lt_trans hr hτr
    set v₀ : Pos d := -τ⁻¹ • w with hv₀
    have hscale : ∀ v, ‖w + τ • v‖ = τ * ‖v - v₀‖ := by
      intro v
      have : w + τ • v = τ • (v - v₀) := by
        rw [hv₀, neg_smul, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul, add_comm]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
    -- pointwise, off the single point `v₀`
    have hpt : ∀ v, v ≠ v₀ → ENNReal.ofReal (m v) * ENNReal.ofReal ((r + ‖w + τ • v‖) ^ (-α)) ≤
        ENNReal.ofReal (τ ^ (-α)) * (ENNReal.ofReal M *
          (ball (0 : Pos d) 1).indicator (fun W => ENNReal.ofReal (‖W‖ ^ (-α))) (v - v₀) +
          ENNReal.ofReal (m v)) := by
      intro v hv
      have hn : 0 < ‖v - v₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
      have h1 : (r + ‖w + τ • v‖) ^ (-α) ≤ τ ^ (-α) * ‖v - v₀‖ ^ (-α) := by
        rw [hscale, ← Real.mul_rpow hτ0.le hn.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h2 : ENNReal.ofReal (m v) * ENNReal.ofReal ((r + ‖w + τ • v‖) ^ (-α)) ≤
          ENNReal.ofReal (m v) * ENNReal.ofReal (τ ^ (-α) * ‖v - v₀‖ ^ (-α)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h1)
      refine h2.trans ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hτ0.le _), mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      by_cases hb : v - v₀ ∈ ball (0 : Pos d) 1
      · rw [indicator_of_mem hb, ← ENNReal.ofReal_mul (hmb v).1, ← ENNReal.ofReal_mul hM0]
        refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (hmb v).2 (Real.rpow_nonneg hn.le _)
      · rw [indicator_of_notMem hb, mul_zero, zero_add, ← ENNReal.ofReal_mul (hmb v).1]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ‖v - v₀‖ ^ (-α) ≤ 1 := by
          have h1' : 1 ≤ ‖v - v₀‖ := by simpa [mem_ball_zero_iff] using hb
          exact Real.rpow_le_one_of_one_le_of_nonpos h1' (by linarith)
        nlinarith [(hmb v).1]
    have hae : ∀ᵐ v ∂(volume : Measure (Pos d)), v ≠ v₀ := by
      rw [ae_iff]
      simp only [ne_eq, not_not, setOf_eq_eq_singleton]
      haveI : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
      haveI : Nontrivial (Pos d) := inferInstance
      exact measure_singleton v₀
    refine (lintegral_mono_ae (hae.mono fun v hv => hpt v hv)).trans ?_
    have hgm : Measurable fun v : Pos d =>
        (ball (0 : Pos d) 1).indicator (fun W => ENNReal.ofReal (‖W‖ ^ (-α))) (v - v₀) :=
      ((measurable_norm_rpow α).indicator measurableSet_ball).comp (measurable_id.sub_const _)
    rw [lintegral_const_mul (f := fun v => ENNReal.ofReal M *
        (ball (0 : Pos d) 1).indicator (fun W => ENNReal.ofReal (‖W‖ ^ (-α))) (v - v₀) +
          ENNReal.ofReal (m v)) _ ((hgm.const_mul _).add hmm.ennreal_ofReal),
      lintegral_add_left (f := fun v => ENNReal.ofReal M *
        (ball (0 : Pos d) 1).indicator (fun W => ENNReal.ofReal (‖W‖ ^ (-α))) (v - v₀))
        (hgm.const_mul _),
      lintegral_const_mul (f := fun v =>
        (ball (0 : Pos d) 1).indicator (fun W => ENNReal.ofReal (‖W‖ ^ (-α))) (v - v₀)) _ hgm,
      lintegral_sub_right_eq_self (fun W => (ball (0 : Pos d) 1).indicator
        (fun W => ENNReal.ofReal (‖W‖ ^ (-α))) W) v₀, lintegral_indicator measurableSet_ball,
      ← ENNReal.ofReal_toReal hI.ne, ← hIdef]
    refine (mul_le_mul' le_rfl (add_le_add le_rfl hm1)).trans ?_
    rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_add (by positivity) hM10,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hτ0.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb : τ ^ (-α) ≤ 2 ^ α * (r + τ) ^ (-α) := by
      have : (2 * τ) ^ (-α) ≤ (r + τ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hτ0.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at this
      have h2p : (0 : ℝ) < 2 ^ α := by positivity
      calc τ ^ (-α) = 2 ^ α * ((2 ^ α)⁻¹ * τ ^ (-α)) := by field_simp
        _ ≤ 2 ^ α * (r + τ) ^ (-α) := mul_le_mul_of_nonneg_left this h2p.le
    have hX : 0 ≤ M * I + M1 := by positivity
    calc τ ^ (-α) * (M * I + M1) ≤ 2 ^ α * (r + τ) ^ (-α) * (M * I + M1) :=
          mul_le_mul_of_nonneg_right hb hX
      _ = 2 ^ α * (M * I + M1) * (r + τ) ^ (-α) := by ring

end KineticRiesz.Impl.LaneC.LemFieldderAux
