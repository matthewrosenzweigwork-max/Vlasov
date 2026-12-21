module
public import KineticRiesz.Ext.SF14.Window
public import KineticRiesz.Impl.LaneC.LemPairBpReal
public import KineticRiesz.Impl.LaneC.LemPairLp
public import KineticRiesz.Ext.SF14Center.Reg
public import KineticRiesz.Frozen.Shared.densMeas

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF
open KineticRiesz.Fluct KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.PairFlow
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {t : Icc (0:ℝ) T} {L : ℝ≥0} {h r : ℝ}

/-- Exponents in the single occupation-time summand. Here the radius parameter is twice
the scale; the trajectory indicator therefore uses a closed ball of radius four times the scale. -/
theorem derivative_scale {M s α Cw Q p : ℝ} (hp : 1 < p) (hr : 0 < r) (hr1 : r ≤ 1)
    (hh : 0 < h) (hm : 0 ≤ M) (hα : 1+s ≤ α) (hw : 0 ≤ Cw) (hq : 0 ≤ Q) :
    ((12 * (2*r)) ^ (p-1) * Cw * h * (Q * (2*r)^d) * (M * r^(-(2+s)) * h)^p) ^ (1/p) ≤
      (24 ^ (p-1) * Cw * Q * 2^d * M^p) ^ (1/p) *
        r ^ (((d:ℝ)-1)/p - α) * h ^ (1 + 1/p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have h24 : (12 * (2*r)) ^ (p-1) = 24^(p-1) * r^(p-1) := by
    rw [show 12 * (2*r) = 24 * r by ring, Real.mul_rpow (by norm_num) hr.le]
  have he : (12 * (2*r)) ^ (p-1) * Cw * h * (Q * (2*r)^d) * (M * r^(-(2+s)) * h)^p =
      (24 ^ (p-1) * Cw * Q * 2^d * M^p) * r ^ (p-1+d+(-(2+s))*p) * h ^ (1+p) *
        (1:ℝ)^(0:ℝ) := by
    rw [Real.rpow_zero, mul_one, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_mul hr.le,
      Real.rpow_add hh, Real.rpow_one, Real.rpow_natCast, h24, mul_pow,
      Real.mul_rpow (show 0 ≤ M * r^(-(2+s)) by positivity) hh.le,
      Real.mul_rpow hm (show 0 ≤ r^(-(2+s)) by positivity)]
    ring
  rw [he, rpow_monomial hr hh zero_lt_one (by positivity), Real.one_rpow, mul_one,
    show (1+p)/p = 1+1/p by field_simp; ring,
    show (p-1+(d:ℝ)+(-(2+s))*p)/p = ((d:ℝ)-1)/p - (1+s) by field_simp; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) (by positivity)) (by positivity)

/-- The score-free velocity derivative uses only the first summand of the checked pair
occupation bound. This gives a constant uniform in the endpoint, the scale and the window. -/
theorem derivative_estimate (hd : 2 ≤ d) {M s α : ℝ} (hm : 0 ≤ M) (hα : 1+s ≤ α)
    (Cw Me M1 : ℝ) {p : ℝ} (hp : p ∈ Ioo 1 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Pd r h : ℝ} {t : Icc (0:ℝ) T},
    Window K χ f Z L t h → Control K f Z L Cw Me M1 Pd t →
    IsProbabilityMeasure (densMeas (f t)) → 0 < r → r ≤ 1 →
    ∀ (B : Phase d → Phase d → Pos d) {L' : ℝ≥0}, LipschitzWith L' (Function.uncurry B) →
    (∀ z : Phase d × Phase d, ‖velPairFDeriv B z.1 z.2‖ₑ ≤
      ENNReal.ofReal (M * r^(-(2+s)) * h) * occ Z t h (2*r) z) →
    let μ := densMeas (f t)
    eLpNorm (Function.uncurry (velPairFDeriv B)) (ENNReal.ofReal p) (μ.prod μ) ≤
      ENNReal.ofReal (C * r ^ (((d:ℝ)-1)/p - α) * h ^ (1 + 1/p)) := by
  obtain ⟨A,hA⟩ := lp_three (d := d) (by omega)
  let Q := occQ d A (p-1) Me M1
  let C : ℝ := (24 ^ (p-1) * Cw * Q * 2^d * M^p) ^ (1/p)
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro Pd r h t W ctl hprob hr hr1 B L' hB hpt μ
  have hp0 : 0 < p := lt_trans zero_lt_one hp.1
  have hpd : p < d := lt_of_lt_of_le hp.2 (by exact_mod_cast hd)
  have hh := W.pos
  have hQ : 0 ≤ Q := occQ_nonneg A ctl.me ctl.m1
  have hw := ctl.cw
  have hC : 0 ≤ C := by unfold C; positivity
  let a := M * r^(-(2+s)) * h
  have ha : 0 ≤ a := by unfold a; positivity
  obtain ⟨wt,m,hwt,hg,hmeas,hmi,hmM,hm1,henv,hdom⟩ := ctl.env
  have hdr := fun (u : ℝ) (hu : u ∈ Icc (start t h) (t:ℝ)) =>
    ctl.drift u ⟨(le_max_right _ _).trans hu.1,hu.2⟩
  have mom (x : ℝ) (hx : 0 ≤ x) :
      ∫⁻ _ : Phase d, ENNReal.ofReal x ^ p ∂μ ≤ ENNReal.ofReal (x^p) := by
    rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_rpow_of_nonneg hx hp0.le]
  have key := hA W.cut W.path W.force (zero_lip W.cut K) (le_refl 2) W.pos
    (start_le t W.pos) (width t h) W.small (ρ := 2*r) (by positivity)
    hwt hg hmeas hmi hmM hm1 henv hdr ctl.cw hdom ctl.me ctl.m1
    (S₁ := fun _ => a) (S₂ := fun _ => 0) (S₃ := fun _ => 0)
    measurable_const measurable_const measurable_const hp.1.le hpd
    (by positivity) (by positivity) (by positivity) (mom a ha) (mom 0 le_rfl) (mom 0 le_rfl)
    (D := fun z => ‖velPairFDeriv B z.1 z.2‖ₑ)
    (fun z => by simp only [ENNReal.ofReal_zero, zero_mul, add_zero]; exact hpt z)
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hme := (KineticRiesz.Pro.Fluct.CenterVel.reg hB hμ).1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hme.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
    abs_of_nonneg hC]
  simp only [Real.zero_rpow hp0.ne', mul_zero, Real.zero_rpow (by positivity : (1:ℝ)/p ≠ 0),
    ENNReal.ofReal_zero, add_zero] at key
  exact key.trans (ENNReal.ofReal_le_ofReal (derivative_scale hp.1 hr hr1 hh hm hα hw hQ))

#check derivative_estimate
#print axioms derivative_estimate
end KineticRiesz.Pro.SF
