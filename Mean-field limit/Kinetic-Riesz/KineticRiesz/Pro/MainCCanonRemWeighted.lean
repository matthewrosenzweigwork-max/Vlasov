module
public import KineticRiesz.Pro.MainCCanonRemScore

/-! Weighted Hölder inequality for a first-label contraction. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {D : Phase d × Phase d → Pos d × Pos d →L[ℝ] ℝ}
    {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {p : ℝ}

theorem first_weighted_aux (hp : 1 < p)
    {W : Phase d → ℝ≥0∞} (hW : Measurable W)
    {V : Phase d → Phase d → ℝ≥0∞} (hV : Measurable (Function.uncurry V))
    {A B : ℝ≥0∞} (hA : A ≠ ⊤)
    (h1 : ∫⁻ x, W x ∂μ ≤ A) (h2 : ∀ x, ∫⁻ z, V x z ^ p ∂μ ≤ B) :
    ∫⁻ z, (∫⁻ x, W x * V x z ∂μ)^p ∂μ ≤ A^p * B := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  let G := fun z => ∫⁻ x, W x * (V x z)^p ∂μ
  have hG : ∫⁻ z, G z ∂μ ≤ A * B := by
    unfold G
    rw [lintegral_lintegral_swap]
    · refine le_trans ?_ (mul_le_mul_left h1 B)
      rw [← lintegral_mul_const _ hW]
      refine lintegral_mono fun x => ?_
      have hmv : Measurable (V x) := hV.comp measurable_prodMk_left
      rw [lintegral_const_mul _ (hmv.pow_const p)]
      exact mul_le_mul_right (h2 x) _
    · exact ((hW.comp measurable_snd).mul ((hV.comp measurable_swap).pow_const _)).aemeasurable
  have hex : 0 < p-1 := by linarith
  have he : A^(p-1)*A = A^p := by
    simpa only [sub_add_cancel, ENNReal.rpow_one] using
      (ENNReal.rpow_add_of_nonneg (x:=A) _ _ hex.le zero_le_one).symm
  refine le_trans ?_ ((mul_le_mul_right hG (A^(p-1))).trans_eq ?_)
  · rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun z => ?_
    have hmv : Measurable (fun x => V x z) := hV.comp measurable_prodMk_right
    have hu : Measurable (fun _ : Phase d => (1:ℝ≥0∞)) := measurable_const
    have hx := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity W) hpq
      hmv.aemeasurable hu.aemeasurable
    erw [lintegral_withDensity_eq_lintegral_mul _ hW (hmv.mul hu),
      lintegral_withDensity_eq_lintegral_mul _ hW (hmv.pow_const p),
      lintegral_withDensity_eq_lintegral_mul _ hW (hu.pow_const p.conjExponent)] at hx
    simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow] at hx
    have he' : (1 / p.conjExponent) * p = p-1 := by
      rw [one_div]; calc
        _ = (1 - p⁻¹)*p := by rw [show p.conjExponent⁻¹ = 1 - p⁻¹ by linarith [hpq.inv_add_inv_eq_one]]
        _ = p-1 := by field_simp
    refine (ENNReal.rpow_le_rpow (hx.trans (mul_le_mul_right
      (ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1/p.conjExponent)) _)) hp0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      he',one_div_mul_cancel hp0.ne', ENNReal.rpow_one,mul_comm]
  · rw [← mul_assoc,he]

theorem scoreAccel_contract_raw (hp : 1 < p)
    (hK : Measurable K) (hf : Measurable (vlasovForce K (f t))) (hD : Measurable D)
    {A B : ℝ≥0∞} (hA : A ≠ ⊤)
    (h1 : ∀ y, ∫⁻ x, ‖D (x,y)‖ₑ ∂μ ≤ A)
    (h2 : ∀ x : Pos d, ∫⁻ z, ‖K (x-z.1) - vlasovForce K (f t) x‖ₑ ^ p ∂μ ≤ B) :
    eLpNorm (Function.uncurry (contract μ (scoreAccel K f D t)))
      (ENNReal.ofReal p) (μ.prod μ) ≤ A * B^(1/p) := by
  let J := contract μ (scoreAccel K f D t)
  have hm : Measurable (Function.uncurry J) :=
    (scoreAccel_meas hK hf hD).stronglyMeasurable.integral_prod_left'.measurable
  have hp0 := zero_lt_one.trans hp
  have hne := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le,lintegral_prod _ (hm.enorm.pow_const p).aemeasurable]
  have he : (A^p * B)^(1/p) = A * B^(1/p) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p),← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne',ENNReal.rpow_one]
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by positivity)) (le_of_eq he)
  have hb : (∫⁻ _ : Phase d, A^p * B ∂μ) = A^p * B := by simp
  refine le_trans ?_ hb.le
  refine lintegral_mono fun y => ?_
  let F := fun (x z : Phase d) => ‖K (x.1-z.1) - vlasovForce K (f t) x.1‖ₑ
  have hF : Measurable (Function.uncurry F) :=
    ((hK.comp (measurable_fst.fst.sub measurable_snd.fst)).sub (hf.comp measurable_fst.fst)).enorm
  have hW : Measurable (fun x => ‖D (x,y)‖ₑ) := (hD.comp (measurable_id.prodMk measurable_const)).enorm
  refine le_trans ?_ (first_weighted_aux hp hW hF hA (h1 y) (fun x => h2 x.1))
  refine lintegral_mono fun z => ENNReal.rpow_le_rpow
    ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)) hp0.le
  rw [← ofReal_norm, ← ofReal_norm]
  unfold F
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [scoreAccel,kick, Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using
    (D (x,y)).le_opNorm (K (x.1-z.1)-vlasovForce K (f t) x.1,0)

#print axioms scoreAccel_contract_raw
end KineticRiesz.Pro.MainC
