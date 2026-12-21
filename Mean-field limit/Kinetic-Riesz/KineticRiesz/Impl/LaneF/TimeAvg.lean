module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# lem:est, LE-16: the abstract two-time `L²` estimate (l.4180-4189)

For `X_u ≥ 0` with `E[X_u X_{u'}] ≤ K min(1, (b/|u-u'|)^p)` (`p > 1`), `E[(∫_0^τ X_u du)²] ≤ C_p K τ b`.
The two-time kernel is `kerMin p ((u'-u)/b)`, `kerMin p s = 1` for `|s| ≤ 1` and `|s|^{-p}` otherwise.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneF

/-- `min(1, |s|^{-p})`, written so that the value at `s = 0` is `1`. -/
@[expose] noncomputable def kerMin (p s : ℝ) : ℝ := if |s| ≤ 1 then 1 else |s| ^ (-p)

theorem kerMin_nonneg (p s : ℝ) : 0 ≤ kerMin p s := by
  unfold kerMin; split_ifs
  · norm_num
  · exact Real.rpow_nonneg (abs_nonneg _) _

theorem measurable_kerMin (p : ℝ) : Measurable (kerMin p) := by
  unfold kerMin
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    (by fun_prop)

theorem kerMin_le (p : ℝ) (hp : 0 ≤ p) (s : ℝ) : kerMin p s ≤ 2 ^ p * (1 + ‖s‖) ^ (-p) := by
  rw [Real.norm_eq_abs]
  have h1 : 0 < 1 + |s| := by positivity
  unfold kerMin
  split_ifs with hs
  · -- `1 ≤ 2^p (1+|s|)^{-p}` since `1 + |s| ≤ 2`
    rw [Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1 _), one_mul]
    exact Real.rpow_le_rpow h1.le (by linarith) hp
  · have hs' : 1 < |s| := lt_of_not_ge hs
    have hpos : 0 < |s| := by linarith
    rw [Real.rpow_neg hpos.le, Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀
      (Real.rpow_pos_of_pos h1 _), ← Real.inv_rpow hpos.le, ← Real.mul_rpow (by positivity) h1.le]
    apply Real.rpow_le_rpow (by positivity) _ hp
    rw [inv_mul_le_iff₀ hpos]
    linarith

theorem lintegral_kerMin_lt_top {p : ℝ} (hp : 1 < p) : ∫⁻ s, ENNReal.ofReal (kerMin p s) < ⊤ := by
  have hint : Integrable (fun s : ℝ => (2 : ℝ) ^ p * (1 + ‖s‖) ^ (-p)) :=
    (integrable_one_add_norm (by simpa using hp)).const_mul _
  calc ∫⁻ s, ENNReal.ofReal (kerMin p s) ≤ ∫⁻ s, ENNReal.ofReal (2 ^ p * (1 + ‖s‖) ^ (-p)) :=
        lintegral_mono (fun s => ENNReal.ofReal_le_ofReal (kerMin_le p (by linarith) s))
    _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall (fun s => by positivity))]
        exact ENNReal.ofReal_lt_top

/-- Scaling and translation: `∫ kerMin p ((u' - u)/b) du' = b ∫ kerMin p`. -/
theorem lintegral_kerMin_shift (p : ℝ) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    ∫⁻ u', ENNReal.ofReal (kerMin p ((u' - u) / b)) =
      ENNReal.ofReal b * ∫⁻ s, ENNReal.ofReal (kerMin p s) := by
  have hm : Measurable (fun s => ENNReal.ofReal (kerMin p s)) :=
    ENNReal.measurable_ofReal.comp (measurable_kerMin p)
  rw [lintegral_sub_right_eq_self (fun u' => ENNReal.ofReal (kerMin p (u' / b))) u]
  have hmap := Real.map_volume_mul_left (inv_ne_zero hb.ne')
  have : ∫⁻ u', ENNReal.ofReal (kerMin p (u' / b)) =
      ∫⁻ s, ENNReal.ofReal (kerMin p s) ∂(Measure.map (b⁻¹ * ·) volume) := by
    rw [lintegral_map hm (measurable_const_mul _)]
    simp only [div_eq_inv_mul]
  rw [this, hmap, lintegral_smul_measure, inv_inv, abs_of_pos hb, smul_eq_mul]

/-- Tonelli for the square of a time integral. -/
theorem lintegral_sq_setLIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (S : Set ℝ) (X : ℝ → Ω → ℝ≥0∞) (hX : Measurable (Function.uncurry X)) :
    ∫⁻ ω, (∫⁻ u in S, X u ω) ^ 2 ∂μ = ∫⁻ u in S, ∫⁻ u' in S, ∫⁻ ω, X u ω * X u' ω ∂μ := by
  have hXω : ∀ ω, Measurable (fun u => X u ω) := fun ω =>
    hX.comp (measurable_id.prodMk measurable_const)
  have h1 : ∀ ω, (∫⁻ u in S, X u ω) ^ 2 = ∫⁻ u in S, ∫⁻ u' in S, X u ω * X u' ω := by
    intro ω
    rw [sq, lintegral_lintegral_mul (hXω ω).aemeasurable (hXω ω).aemeasurable]
  simp_rw [h1]
  -- measurability of the triple integrand
  have hG : Measurable (fun p : (Ω × ℝ) × ℝ => X p.1.2 p.1.1 * X p.2 p.1.1) :=
    (hX.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
      (hX.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  have hF1 : Measurable (fun p : Ω × ℝ => ∫⁻ u' in S, X p.2 p.1 * X u' p.1) :=
    hG.lintegral_prod_right'
  rw [lintegral_lintegral_swap hF1.aemeasurable]
  congr 1; funext u
  have hG2 : Measurable (Function.uncurry fun (ω : Ω) (u' : ℝ) => X u ω * X u' ω) :=
    (hX.comp (measurable_const.prodMk measurable_fst)).mul
      (hX.comp (measurable_snd.prodMk measurable_fst))
  exact lintegral_lintegral_swap hG2.aemeasurable

/-- LE-16: the two-time `L²` estimate. If `E[X_u X_{u'}] ≤ K kerMin_p((u'-u)/b)` on `(0,τ]²`, then
`E[(∫_0^τ X_u du)²] ≤ K τ b ∫ kerMin_p` (l.4180-4189: `∫∫ min(1, b^p/|u-u'|^p) ≲ τ b`). -/
theorem lintegral_sq_timeInt_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (X : ℝ → Ω → ℝ≥0∞) (hX : Measurable (Function.uncurry X)) {τ b p : ℝ} (hb : 0 < b)
    (K : ℝ≥0∞)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂μ ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) τ, X u ω) ^ 2 ∂μ ≤
      K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal τ := by
  rw [lintegral_sq_setLIntegral μ _ X hX]
  calc ∫⁻ u in Ioc (0 : ℝ) τ, ∫⁻ u' in Ioc (0 : ℝ) τ, ∫⁻ ω, X u ω * X u' ω ∂μ
      ≤ ∫⁻ u in Ioc (0 : ℝ) τ, ∫⁻ u' in Ioc (0 : ℝ) τ,
          K * ENNReal.ofReal (kerMin p ((u' - u) / b)) := by
        refine setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_)
        exact setLIntegral_mono' measurableSet_Ioc (fun u' hu' => hK u hu u' hu')
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) τ, K * (ENNReal.ofReal b * ∫⁻ s, ENNReal.ofReal (kerMin p s)) := by
        refine setLIntegral_mono' measurableSet_Ioc (fun u _ => ?_)
        have hm : Measurable (fun u' : ℝ => ENNReal.ofReal (kerMin p ((u' - u) / b))) :=
          ENNReal.measurable_ofReal.comp ((measurable_kerMin p).comp
            ((measurable_id.sub_const u).div_const b))
        calc ∫⁻ u' in Ioc (0 : ℝ) τ, K * ENNReal.ofReal (kerMin p ((u' - u) / b))
            ≤ ∫⁻ u', K * ENNReal.ofReal (kerMin p ((u' - u) / b)) := setLIntegral_le_lintegral _ _
          _ = K * ∫⁻ u', ENNReal.ofReal (kerMin p ((u' - u) / b)) := lintegral_const_mul K hm
          _ = _ := by rw [lintegral_kerMin_shift p hb u]
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]; ring

end KineticRiesz.Impl.LaneF
