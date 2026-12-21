module

public import KineticRiesz.Impl.LaneH.FieldOffSupport
public import KineticRiesz.Impl.LaneC.LemFieldderEuclid
public import KineticRiesz.LaneG.FailurePotential
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Lane H checked helper: lem:packet P26 (truncation of the field, source l.7621-7632)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P26: "put `K_η = 1_{|x|>η} K_s`. For a smooth compactly
supported test ψ, ... `|∫ K_η ψ - ∫ g_s ∇ψ| ≤ C η^{d-s} ‖∇ψ‖∞`".
* `trunc_estimate` (vector form, as in the source) and `trunc_estimate_dir` (directional form): one constant `C = C(d,s)`,
  every `C¹` compactly supported `ψ` with `‖Dψ‖ ≤ G` (C¹ is weaker than the source's smoothness), every `η > 0`.
Proof route (recorded for C; same estimate, no new hypothesis): the source integrates by parts on `{|x|>η}` and bounds the
sphere term `g_s(η)∫_{|x|=η}|ψ-ψ(0)|`. Here the integration by parts is done once on all of ℝ^d against the Lipschitz capped
potential `capPot = g_s(max(|x|,η))` (Mathlib `LipschitzWith.integral_lineDeriv_mul_eq`); its a.e. gradient is
`-1_{|x|>η}K_s`, so `∫ K_η ψ = ∫ capPot ∇ψ` exactly and no boundary term appears. The remaining error is
`∫_{|x|<η}(g_s - g_s(η))∇ψ`, bounded by the source's first term `∫_{|x|<η} g_s|∇ψ| = C η^{d-s}‖∇ψ‖∞` (scaling, staged
LaneC `lintegral_ball_rpow_scale`). Proof-internal; not a frozen statement. Consumer: P27/P28.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Metric Filter Topology KineticRiesz
open scoped NNReal ENNReal

variable {d : ℕ}

/-- The Riesz potential capped at radius `η`: `g_s(max(|x|, η))`. -/
@[expose] noncomputable def capPot (s η : ℝ) (x : Pos d) : ℝ := (max ‖x‖ η) ^ (-s) / s

theorem lipschitzOnWith_rpow_neg_div {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    LipschitzOnWith (η ^ (-s - 1)).toNNReal (fun r : ℝ => r ^ (-s) / s)
      (Ici η) := by
  refine (convex_Ici η).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun r => -s * r ^ (-s - 1) / s) ?_ ?_
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hη hr
    exact ((Real.hasDerivAt_rpow_const (p := -s) (Or.inl hr0.ne')).div_const s).hasDerivWithinAt
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hη hr
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (Real.rpow_pos_of_pos hη _).le,
      Real.norm_eq_abs,
      show -s * r ^ (-s - 1) / s = -(r ^ (-s - 1)) by field_simp, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    exact Real.rpow_le_rpow_of_nonpos hη hr (by linarith)

theorem lipschitzWith_capPot {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    LipschitzWith (η ^ (-s - 1)).toNNReal (capPot (d := d) s η) := by
  have h1 : LipschitzWith 1 (fun x : Pos d => max ‖x‖ η) := lipschitzWith_one_norm.max_const η
  have h2 := (lipschitzOnWith_rpow_neg_div hs hη).comp h1.lipschitzOnWith
    (s := univ) (fun x _ => (le_max_right _ _ : η ≤ max ‖x‖ η))
  have h3 := lipschitzOnWith_univ.1 h2
  rw [mul_one] at h3
  exact h3

theorem capPot_eventuallyEq_outer {s η : ℝ} (hs : 0 < s) {x : Pos d} (hx : η < ‖x‖) :
    capPot s η =ᶠ[𝓝 x] rieszPotential s := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  have hy' : η < ‖y‖ := hy
  simp only [capPot, rieszPotential, hs.ne', ite_false, max_eq_left hy'.le]

theorem capPot_eventuallyEq_inner {s η : ℝ} {x : Pos d} (hx : ‖x‖ < η) :
    capPot s η =ᶠ[𝓝 x] fun _ => η ^ (-s) / s := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  have hy' : ‖y‖ < η := hy
  simp only [capPot, max_eq_right hy'.le]

theorem ae_lineDeriv_capPot {s η : ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hη : 0 < η) (v : Pos d) :
    ∀ᵐ x : Pos d, lineDeriv ℝ (capPot s η) x v =
      -({x : Pos d | η < ‖x‖}.indicator (fun x => inner ℝ (rieszForce s x) v) x) := by
  have : Nontrivial (Pos d) := by
    have : 0 < Module.finrank ℝ (Pos d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have hsph : ∀ᵐ x : Pos d, x ∉ sphere (0 : Pos d) η :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 η)
  filter_upwards [hsph] with x hx
  rw [mem_sphere_zero_iff_norm] at hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [indicator_of_notMem (show x ∉ {x : Pos d | η < ‖x‖} from fun h' => by
      have h'' : η < ‖x‖ := h'; linarith), neg_zero]
    rw [(((hasFDerivAt_const (η ^ (-s) / s) x).congr_of_eventuallyEq
      (capPot_eventuallyEq_inner h)).hasLineDerivAt v).lineDeriv]
    simp
  · have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; linarith
    rw [indicator_of_mem (show x ∈ {x : Pos d | η < ‖x‖} from h),
      (((hasFDerivAt_rieszPotential s hx0).congr_of_eventuallyEq
        (capPot_eventuallyEq_outer hs h)).hasLineDerivAt v).lineDeriv]
    simp

/-- Integration by parts against the capped potential (Lipschitz, Rademacher file):
`∫ ψ ⟨1_{|x|>η} K_s(x), v⟩ = ∫ g_s(max(|x|,η)) Dψ(x) v`. -/
theorem integral_trunc_eq_capPot {s η : ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hη : 0 < η)
    {ψ : Pos d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : Pos d) :
    ∫ x, ψ x * {x : Pos d | η < ‖x‖}.indicator (fun x => inner ℝ (rieszForce s x) v) x =
      ∫ x, capPot s η x * fderiv ℝ ψ x v := by
  obtain ⟨Cψ, hψL⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc one_ne_zero
  have h := (lipschitzWith_capPot (d := d) hs hη).integral_lineDeriv_mul_eq
    (μ := (volume : Measure (Pos d))) hψL hψc v
  have hL : ∀ x, lineDeriv ℝ ψ x (-v) = -(fderiv ℝ ψ x v) := fun x => by
    rw [(hψ.differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg]
  simp only [hL] at h
  have hl : ∫ x, lineDeriv ℝ (capPot s η) x v * ψ x =
      -∫ x, ψ x * {x : Pos d | η < ‖x‖}.indicator (fun x => inner ℝ (rieszForce s x) v) x := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_lineDeriv_capPot hd hs hη v] with x hx
    rw [hx]; ring
  have hr : ∫ x, -fderiv ℝ ψ x v * capPot s η x = -∫ x, capPot s η x * fderiv ℝ ψ x v := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hl, hr] at h
  linarith

theorem integrable_capPot_mul {s η : ℝ} (hs : 0 < s) (hη : 0 < η) {ψ : Pos d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : Pos d) :
    Integrable (fun x => capPot s η x * fderiv ℝ ψ x v) := by
  have hc : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hψc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by show fderiv ℝ ψ x v = 0; rw [h0]; rfl)
  exact ((lipschitzWith_capPot (d := d) hs hη).continuous.mul hc).integrable_of_hasCompactSupport
    hcs.mul_left

theorem locallyIntegrable_rieszPotential' {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    LocallyIntegrable (rieszPotential (d := d) s) := by
  intro x
  refine ⟨ball (0 : Pos d) (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
  exact KineticRiesz.Impl.LaneG.Failure.integrableOn_ball_rieszPotential (Or.inl ⟨hs, hsd⟩) _

theorem abs_capPot_sub_le {s η : ℝ} (hs : 0 < s) (hη : 0 < η) {x : Pos d} (hx : x ≠ 0) :
    |capPot s η x - rieszPotential s x| ≤ (ball (0 : Pos d) η).indicator (rieszPotential s) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hR : rieszPotential s x = ‖x‖ ^ (-s) / s := by simp [rieszPotential, hs.ne']
  rcases lt_or_ge ‖x‖ η with h | h
  · rw [indicator_of_mem (mem_ball_zero_iff.2 h), hR]
    simp only [capPot, max_eq_right h.le]
    have h1 : η ^ (-s) ≤ ‖x‖ ^ (-s) := Real.rpow_le_rpow_of_nonpos hn h.le (by linarith)
    have h2 : 0 < η ^ (-s) / s := div_pos (Real.rpow_pos_of_pos hη _) hs
    rw [abs_of_nonpos (by rw [sub_nonpos]; exact div_le_div_of_nonneg_right h1 hs.le)]
    linarith
  · rw [indicator_of_notMem (fun hm => by rw [mem_ball_zero_iff] at hm; linarith), hR]
    simp [capPot, max_eq_left h]

theorem setIntegral_ball_rpow_scale {s η : ℝ} (hη : 0 < η) :
    ∫ x in ball (0 : Pos d) η, ‖x‖ ^ (-s) =
      η ^ ((d : ℝ) - s) * ∫ x in ball (0 : Pos d) 1, ‖x‖ ^ (-s) := by
  have hm : AEStronglyMeasurable (fun x : Pos d => ‖x‖ ^ (-s)) :=
    (measurable_norm.pow_const (-s)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hm.restrict,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hm.restrict,
    KineticRiesz.Impl.LaneC.LemFieldderAux.lintegral_ball_rpow_scale s hη,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_add hη, ← sub_eq_add_neg]

/-- P26 (source l.7621-7632), directional form: with `K_η = 1_{|x|>η} K_s`, for every `C¹`
compactly supported `ψ` with `‖Dψ‖ ≤ G`, every `η > 0` and every direction `v`,
`|∫ ψ ⟨K_η, v⟩ - ∫ g_s Dψ v| ≤ C η^{d-s} G |v|`, with `C` depending only on `d, s`. -/
theorem trunc_estimate_dir (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Pos d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∀ G : ℝ, (∀ x, ‖fderiv ℝ ψ x‖ ≤ G) → ∀ η : ℝ, 0 < η → ∀ v : Pos d,
        |(∫ x, ψ x * {x : Pos d | η < ‖x‖}.indicator (fun x => inner ℝ (rieszForce s x) v) x) -
          ∫ x, rieszPotential s x * fderiv ℝ ψ x v| ≤ C * η ^ ((d : ℝ) - s) * G * ‖v‖ := by
  set J : ℝ := ∫ x in ball (0 : Pos d) 1, ‖x‖ ^ (-s)
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_ball fun x _ => by positivity
  refine ⟨J / s, div_nonneg hJ hs.le, fun ψ hψ hψc G hG η hη v => ?_⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hc : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hψc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by show fderiv ℝ ψ x v = 0; rw [h0]; rfl)
  have hgi : Integrable fun x => rieszPotential s x * fderiv ℝ ψ x v := by
    simpa [smul_eq_mul] using
      (locallyIntegrable_rieszPotential' (d := d) hs hsd).integrable_smul_right_of_hasCompactSupport
        hc hcs
  have hgR : rieszPotential (d := d) s = fun x => ‖x‖ ^ (-s) / s := by
    funext x; simp [rieszPotential, hs.ne']
  have hbi : Integrable fun x => (ball (0 : Pos d) η).indicator (rieszPotential s) x * (G * ‖v‖) :=
    ((KineticRiesz.Impl.LaneG.Failure.integrableOn_ball_rieszPotential (Or.inl ⟨hs, hsd⟩)
      η).integrable_indicator measurableSet_ball).mul_const _
  have hne : ∀ᵐ x : Pos d, x ≠ 0 := by
    have : Nontrivial (Pos d) := by
      have : 0 < Module.finrank ℝ (Pos d) := by simp; omega
      exact Module.nontrivial_of_finrank_pos this
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := (volume : Measure (Pos d))) 0)] with x hx
    simpa using hx
  have hd1 : 1 ≤ d := by omega
  rw [integral_trunc_eq_capPot hd1 hs hη hψ hψc v,← integral_sub (integrable_capPot_mul hs hη hψ hψc v) hgi, ← Real.norm_eq_abs]
  have hle := norm_integral_le_of_norm_le
      (f := fun x => capPot s η x * fderiv ℝ ψ x v - rieszPotential s x * fderiv ℝ ψ x v) hbi (by
    filter_upwards [hne] with x hx
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_capPot_sub_le hs hη hx
    have h2 : |fderiv ℝ ψ x v| ≤ G * ‖v‖ :=
      ((fderiv ℝ ψ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hG x) (norm_nonneg v))
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
  refine hle.trans (le_of_eq ?_)
  rw [integral_mul_const, integral_indicator measurableSet_ball, hgR, integral_div,
    setIntegral_ball_rpow_scale hη]
  ring

theorem measurable_rieszForce' (s : ℝ) : Measurable (rieszForce (d := d) s) := by
  unfold rieszForce
  exact ((measurable_norm.pow_const (s + 2)).inv).smul measurable_id

theorem norm_rieszForce_le_of_lt {s η : ℝ} (hs : 0 < s) (hη : 0 < η) {x : Pos d} (hx : η < ‖x‖) :
    ‖rieszForce s x‖ ≤ η ^ (-s - 1) := by
  have hn : 0 < ‖x‖ := hη.trans hx
  rw [rieszForce, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hn _), ← div_eq_inv_mul,
    div_le_iff₀ (Real.rpow_pos_of_pos hn _)]
  calc ‖x‖ = ‖x‖ ^ (-s - 1) * ‖x‖ ^ (s + 2) := by
        rw [← Real.rpow_add hn, show -s - 1 + (s + 2) = (1 : ℝ) by ring, Real.rpow_one]
    _ ≤ η ^ (-s - 1) * ‖x‖ ^ (s + 2) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hη hx.le (by linarith))
          (Real.rpow_pos_of_pos hn _).le

/-- P26 (source l.7621-7632), vector form as in the source:
`|∫ K_η ψ - ∫ g_s ∇ψ| ≤ C η^{d-s} ‖∇ψ‖∞` with `K_η = 1_{|x|>η} K_s`, for every `C¹` compactly
supported `ψ` with `‖Dψ‖ ≤ G` and every `η > 0`; `C` depends only on `d, s`. -/
theorem trunc_estimate (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Pos d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∀ G : ℝ, (∀ x, ‖fderiv ℝ ψ x‖ ≤ G) → ∀ η : ℝ, 0 < η →
        ‖(∫ x, ψ x • {x : Pos d | η < ‖x‖}.indicator (rieszForce s) x) -
          ∫ x, rieszPotential s x • gradient ψ x‖ ≤ C * η ^ ((d : ℝ) - s) * G := by
  obtain ⟨C, hC0, hC⟩ := trunc_estimate_dir hd hs hsd
  refine ⟨C, hC0, fun ψ hψ hψc G hG η hη => ?_⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hmeasK : Measurable ({x : Pos d | η < ‖x‖}.indicator (rieszForce s)) :=
    (measurable_rieszForce' s).indicator (measurableSet_lt measurable_const measurable_norm)
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hKi : Integrable fun x => ψ x • {x : Pos d | η < ‖x‖}.indicator (rieszForce s) x := by
    refine (hψi.norm.mul_const (η ^ (-s - 1))).mono'
      (hψ.continuous.measurable.smul hmeasK).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    gcongr
    by_cases hx : η < ‖x‖
    · rw [indicator_of_mem (show x ∈ {x : Pos d | η < ‖x‖} from hx)]
      exact norm_rieszForce_le_of_lt hs hη hx
    · rw [indicator_of_notMem (show x ∉ {x : Pos d | η < ‖x‖} from hx), norm_zero]
      positivity
  have hgc : Continuous (gradient ψ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.comp
      (hψ.continuous_fderiv one_ne_zero)
  have hgcs : HasCompactSupport (gradient ψ) :=
    (hψc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by
      show gradient ψ x = 0
      unfold gradient; rw [h0, map_zero])
  have hLi : LocallyIntegrable (rieszPotential (d := d) s) := locallyIntegrable_rieszPotential' hs hsd
  have hgi : Integrable fun x => rieszPotential s x • gradient ψ x :=
    hLi.integrable_smul_right_of_hasCompactSupport hgc hgcs
  set w := (∫ x, ψ x • {x : Pos d | η < ‖x‖}.indicator (rieszForce s) x) -
    ∫ x, rieszPotential s x • gradient ψ x with hw
  have hinner : inner ℝ w w = (∫ x, ψ x * {x : Pos d | η < ‖x‖}.indicator
      (fun x => inner ℝ (rieszForce s x) w) x) - ∫ x, rieszPotential s x * fderiv ℝ ψ x w := by
    have e1 : inner ℝ (∫ x, ψ x • {x : Pos d | η < ‖x‖}.indicator (rieszForce s) x) w =
        ∫ x, ψ x * {x : Pos d | η < ‖x‖}.indicator (fun x => inner ℝ (rieszForce s x) w) x := by
      rw [real_inner_comm, ← integral_inner hKi w]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [inner_smul_right]
      by_cases hx : η < ‖x‖
      · rw [indicator_of_mem (show x ∈ {x : Pos d | η < ‖x‖} from hx),
          indicator_of_mem (show x ∈ {x : Pos d | η < ‖x‖} from hx), real_inner_comm]
      · rw [indicator_of_notMem (show x ∉ {x : Pos d | η < ‖x‖} from hx),
          indicator_of_notMem (show x ∉ {x : Pos d | η < ‖x‖} from hx), inner_zero_right]
    have e2 : inner ℝ (∫ x, rieszPotential s x • gradient ψ x) w =
        ∫ x, rieszPotential s x * fderiv ℝ ψ x w := by
      rw [real_inner_comm, ← integral_inner hgi w]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [inner_smul_right]
      rw [real_inner_comm]
      unfold gradient
      rw [InnerProductSpace.toDual_symm_apply]
    rw [hw, inner_sub_left, e1, e2]
  have hb := hC ψ hψ hψc G hG η hη w
  rw [← hinner, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hb
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; positivity
  · have : ‖w‖ * ‖w‖ ≤ (C * η ^ ((d : ℝ) - s) * G) * ‖w‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

end KineticRiesz.Impl.LaneH.Packet
