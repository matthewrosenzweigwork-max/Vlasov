import Mathlib
import TerminalFieldCoulomb.Comparison.OperatorBound
import TerminalFieldCoulomb.Comparison.KernelLp

/-!
# Integrals over `Phase` and over blocks `Phase^1`, `Phase^2` (inputs to `eq:allflux`)
-/

namespace TerminalFieldCoulomb.Comparison

open MeasureTheory
open scoped ENNReal

/-- `(1 + |v|²)^{-8}` as an `ℝ≥0∞`-valued weight in the velocity alone. -/
noncomputable def sigV (v : Space) : ℝ≥0∞ := ENNReal.ofReal (((1 + ‖v‖ ^ 2) ^ 8)⁻¹)

theorem measurable_sigV : Measurable sigV := by
  unfold sigV; exact ENNReal.measurable_ofReal.comp (by fun_prop)

theorem ofReal_sigmaW_le (z : Phase) : ENNReal.ofReal (sigmaW z) ≤ sigV z.vel := by
  unfold sigV sigmaW
  refine ENNReal.ofReal_le_ofReal ?_
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 8)
  rw [norm_sq_phase]; nlinarith [sq_nonneg ‖z.pos‖]

/-- The finite constant `∫ (1+|v|²)^{-8} dv`. -/
noncomputable def cSigma : ℝ≥0∞ := ∫⁻ v : Space, sigV v

theorem cSigma_lt_top : cSigma < ⊤ := by
  have hint : Integrable (fun v : Space => 2 ^ 8 * (1 + ‖v‖) ^ (-(16 : ℝ))) (volume : Measure Space) :=
    (integrable_one_add_norm (by simp [Space, finrank_euclideanSpace]; norm_num)).const_mul _
  have hle : ∀ v : Space, ((1 + ‖v‖ ^ 2) ^ 8)⁻¹ ≤ 2 ^ 8 * (1 + ‖v‖) ^ (-(16 : ℝ)) := by
    intro v
    have h1 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖v‖)]
    have hpos : 0 < 1 + ‖v‖ := by positivity
    have e : (1 + ‖v‖) ^ (-(16 : ℝ)) = 1 / (((1 + ‖v‖) ^ 2) ^ 8) := by
      rw [Real.rpow_neg hpos.le, ← pow_mul, one_div]
      norm_num
    rw [e]
    have h2 : ((1 + ‖v‖) ^ 2) ^ 8 ≤ 2 ^ 8 * (1 + ‖v‖ ^ 2) ^ 8 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 _
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold cSigma
  calc ∫⁻ v : Space, sigV v ≤ ∫⁻ v : Space, ENNReal.ofReal (2 ^ 8 * (1 + ‖v‖) ^ (-(16 : ℝ))) :=
        lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hle v)
    _ < ⊤ := hint.lintegral_lt_top

theorem lintegral_phase (F : Space → Space → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ z : Phase, F z.pos z.vel = ∫⁻ y : Space, ∫⁻ v : Space, F y v := by
  have h := (WithLp.volume_preserving_ofLp (U := Space) (V := Space)).lintegral_comp hF
  rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable] at h
  exact h

theorem lintegral_phase_mul (f g : Space → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ z : Phase, f z.pos * g z.vel = (∫⁻ y, f y) * ∫⁻ v, g v := by
  rw [lintegral_phase (fun y v => f y * g v) (by
    exact (hf.comp measurable_fst).mul (hg.comp measurable_snd))]
  simp_rw [lintegral_const_mul _ hg]
  rw [lintegral_mul_const _ hf]

theorem lintegral_fin_one (f : Phase → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ W : Fin 1 → Phase, f (W 0) = ∫⁻ z, f z := by
  have h := (volume_preserving_funUnique (Fin 1) Phase).lintegral_comp hf
  exact h

theorem lintegral_fin_two (f : Phase → Phase → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    ∫⁻ W : Fin 2 → Phase, f (W 0) (W 1) = ∫⁻ z, ∫⁻ z', f z z' := by
  have hm := volume_preserving_piFinTwo (fun _ : Fin 2 => Phase)
  have h := hm.lintegral_comp (f := fun p : Phase × Phase => f p.1 p.2) hf
  simp only [MeasurableEquiv.piFinTwo_apply] at h
  rw [h]
  rw [Measure.volume_eq_prod]
  exact lintegral_prod (fun p : Phase × Phase => f p.1 p.2) hf.aemeasurable

theorem rpow_inv_mul {p : ℝ} (hp : 0 < p) (c X : ℝ≥0∞) : (c ^ p * X) ^ (1 / p) = c * X ^ (1 / p) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Hölder constant of a one-block kernel dominated by `c · k(position)`. -/
theorem holderConst_conv1 {p : ℝ} (hp : 0 < p) (B : (Fin 1 → Phase) → E) (c : ℝ≥0∞)
    (k : Space → ℝ≥0∞) (hk : Measurable k) (hB : ∀ W, ‖B W‖ₑ ≤ c * k (W 0).pos) :
    holderConst p B ≤ c * ((∫⁻ y, k y ^ p) * cSigma) ^ (1 / p) := by
  unfold holderConst
  have hmeas : Measurable fun z : Phase => (c * k z.pos) ^ p * sigV z.vel :=
    (((measurable_const.mul (hk.comp measurable_pos))).pow_const p).mul
      (measurable_sigV.comp measurable_vel)
  have hcomp : ∀ z : Phase, (c * k z.pos) ^ p * sigV z.vel = c ^ p * (k z.pos ^ p * sigV z.vel) := by
    intro z
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc]
  calc (∫⁻ W : Fin 1 → Phase, ‖B W‖ₑ ^ p * ∏ l, ENNReal.ofReal (sigmaW (W l))) ^ (1 / p)
      ≤ (∫⁻ W : Fin 1 → Phase, (c * k (W 0).pos) ^ p * sigV (W 0).vel) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun W => ?_) (by positivity)
        simp only [Fin.prod_univ_one]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hB W) hp.le) (ofReal_sigmaW_le _)
    _ = (∫⁻ z : Phase, (c * k z.pos) ^ p * sigV z.vel) ^ (1 / p) := by
        rw [lintegral_fin_one (fun z : Phase => (c * k z.pos) ^ p * sigV z.vel) hmeas]
    _ = (c ^ p * ((∫⁻ y, k y ^ p) * cSigma)) ^ (1 / p) := by
        have hm1 : Measurable fun z : Phase => k z.pos ^ p * sigV z.vel :=
          ((hk.comp measurable_pos).pow_const p).mul (measurable_sigV.comp measurable_vel)
        simp_rw [hcomp]
        rw [lintegral_const_mul _ hm1,
          lintegral_phase_mul (fun y => k y ^ p) sigV (hk.pow_const p) measurable_sigV]
        rfl
    _ = _ := rpow_inv_mul hp _ _

/-- Hölder constant of a two-block kernel dominated by `c · g(z) · k(y - y')`. -/
theorem holderConst_conv2 {p : ℝ} (hp : 0 < p) (B : (Fin 2 → Phase) → E) (c : ℝ≥0∞)
    (g : Phase → ℝ≥0∞) (hg : Measurable g) (k : Space → ℝ≥0∞) (hk : Measurable k)
    (hB : ∀ W, ‖B W‖ₑ ≤ c * g (W 0) * k ((W 0).pos - (W 1).pos)) :
    holderConst p B ≤ c * (∫⁻ z, g z ^ p * ENNReal.ofReal (sigmaW z)) ^ (1 / p) *
      ((∫⁻ y, k y ^ p) * cSigma) ^ (1 / p) := by
  unfold holderConst
  have hkm : Measurable fun y : Space => k y ^ p := hk.pow_const p
  have hσ : Measurable fun z : Phase => ENNReal.ofReal (sigmaW z) :=
    ENNReal.measurable_ofReal.comp measurable_sigmaW
  set F : Phase → Phase → ℝ≥0∞ := fun z z' =>
    (c * g z * k (z.pos - z'.pos)) ^ p * (ENNReal.ofReal (sigmaW z) * ENNReal.ofReal (sigmaW z'))
    with hFdef
  have hFm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry
    have h1 : Measurable fun x : Phase × Phase => c * g x.1 * k (x.1.pos - x.2.pos) :=
      (measurable_const.mul (hg.comp measurable_fst)).mul
        (hk.comp ((measurable_pos.comp measurable_fst).sub (measurable_pos.comp measurable_snd)))
    exact (h1.pow_const p).mul ((hσ.comp measurable_fst).mul (hσ.comp measurable_snd))
  have hinner : ∀ z : Phase, ∫⁻ z' : Phase, F z z' ≤
      (c * g z) ^ p * ENNReal.ofReal (sigmaW z) * ((∫⁻ y, k y ^ p) * cSigma) := by
    intro z
    calc ∫⁻ z' : Phase, F z z'
        ≤ ∫⁻ z' : Phase, ((c * g z) ^ p * ENNReal.ofReal (sigmaW z)) *
            (k (z.pos - z'.pos) ^ p * sigV z'.vel) := by
          refine lintegral_mono fun z' => ?_
          simp only [hFdef]
          rw [ENNReal.mul_rpow_of_nonneg (c * g z) (k (z.pos - z'.pos)) hp.le]
          calc (c * g z) ^ p * k (z.pos - z'.pos) ^ p *
              (ENNReal.ofReal (sigmaW z) * ENNReal.ofReal (sigmaW z'))
              = ((c * g z) ^ p * ENNReal.ofReal (sigmaW z)) *
                (k (z.pos - z'.pos) ^ p * ENNReal.ofReal (sigmaW z')) := by ring
            _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (ofReal_sigmaW_le _))
      _ = ((c * g z) ^ p * ENNReal.ofReal (sigmaW z)) *
            ∫⁻ z' : Phase, k (z.pos - z'.pos) ^ p * sigV z'.vel := by
          rw [lintegral_const_mul]
          exact ((hkm.comp ((measurable_const).sub measurable_pos)).mul
            (measurable_sigV.comp measurable_vel))
      _ = _ := by
          congr 1
          rw [lintegral_phase_mul (fun y => k (z.pos - y) ^ p) sigV
            (hkm.comp (measurable_const.sub measurable_id)) measurable_sigV]
          congr 1
          exact lintegral_sub_left_eq_self (fun y : Space => k y ^ p) z.pos
  calc (∫⁻ W : Fin 2 → Phase, ‖B W‖ₑ ^ p * ∏ l, ENNReal.ofReal (sigmaW (W l))) ^ (1 / p)
      ≤ (∫⁻ W : Fin 2 → Phase, F (W 0) (W 1)) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun W => ?_) (by positivity)
        simp only [Fin.prod_univ_two, hFdef]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hB W) hp.le) le_rfl
    _ = (∫⁻ z : Phase, ∫⁻ z' : Phase, F z z') ^ (1 / p) := by rw [lintegral_fin_two F hFm]
    _ ≤ (∫⁻ z : Phase, (c * g z) ^ p * ENNReal.ofReal (sigmaW z) *
          ((∫⁻ y, k y ^ p) * cSigma)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono hinner) (by positivity)
    _ = (c ^ p * ((∫⁻ z : Phase, g z ^ p * ENNReal.ofReal (sigmaW z)) *
          ((∫⁻ y, k y ^ p) * cSigma))) ^ (1 / p) := by
        have hm2 : Measurable fun z : Phase => (c * g z) ^ p * ENNReal.ofReal (sigmaW z) :=
          ((measurable_const.mul hg).pow_const p).mul hσ
        have hm3 : Measurable fun z : Phase => g z ^ p * ENNReal.ofReal (sigmaW z) :=
          (hg.pow_const p).mul hσ
        have : ∀ z : Phase, (c * g z) ^ p * ENNReal.ofReal (sigmaW z) =
            c ^ p * (g z ^ p * ENNReal.ofReal (sigmaW z)) := by
          intro z; rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc]
        rw [lintegral_mul_const _ hm2]
        simp_rw [this]
        rw [lintegral_const_mul _ hm3, mul_assoc]
    _ = _ := by
        rw [rpow_inv_mul hp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring

end TerminalFieldCoulomb.Comparison
