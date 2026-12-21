module
public import KineticRiesz.Pro.MainCEqualDefect
public import KineticRiesz.Pro.MainCRows
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

variable {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {V : Phase d → Phase d → ℝ}

theorem centered_sq {X : Phase d → ℝ} (hm : Measurable X) {A : ℝ} (hA : 0 ≤ A)
    (hx : eLpNorm X 2 μ ≤ ENNReal.ofReal A) :
    ∫⁻ x, ‖X x - ∫ y, X y ∂μ‖ₑ^2 ∂μ ≤ ENNReal.ofReal ((2*A)^2) := by
  have hG : Measurable (fun x => X x - ∫ y, X y ∂μ) := hm.sub measurable_const
  rw [Impl.LemMom.lintegral_sq_eq_eLpNorm _ _
    hG.aestronglyMeasurable,ENNReal.ofReal_pow (by positivity)]
  refine pow_le_pow_left' ?_ _
  change eLpNorm (X - fun _ => ∫ y, X y ∂μ) 2 μ ≤ _
  refine (eLpNorm_sub_le (by norm_num)).trans ?_
  rw [two_mul,ENNReal.ofReal_add hA hA]
  exact add_le_add hx ((const_mean hm.stronglyMeasurable).trans hx)

theorem projDiff_L2 (hN : 2 ≤ N) (hi : Integrable (Function.uncurry V) (μ.prod μ))
    (hm : Measurable (Function.uncurry V)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : eLpNorm (fun x => ∫ y, V x y ∂μ) 2 μ ≤ ENNReal.ofReal A)
    (hY : eLpNorm (fun y => ∫ x, V x y ∂μ) 2 μ ≤ ENNReal.ofReal B) :
    (∫⁻ Z, ‖sameDev μ (projDiff μ V) Z‖ₑ ∂sameProd μ N) ≤
      ENNReal.ofReal (((N:ℝ)-1)⁻¹ * Real.sqrt N * (2*A+2*B)) := by
  refine projDiff_bound hN hi hm (by positivity) (by positivity) ?_ ?_
  · have he : pairMean μ V = ∫ x, ∫ y, V x y ∂μ ∂μ := integral_prod _ hi
    unfold centeredFirst
    rw [he]
    exact centered_sq hm.stronglyMeasurable.integral_prod_right.measurable hA hX
  · have he : pairMean μ V = ∫ y, ∫ x, V x y ∂μ ∂μ := integral_prod_symm _ hi
    unfold centeredSecond
    rw [he]
    exact centered_sq hm.stronglyMeasurable.integral_prod_left.measurable hB hY

theorem partner_le {A : ℝ} (hA : ∀ y, ‖KR K χ R y‖ ≤ A) (z : Phase d × Phase d)
    (hd : DifferentiableAt ℝ U (t,z)) :
    ‖partnerDeriv K χ R U t z.1 z.2‖ₑ ≤ ENNReal.ofReal A * ‖velocity U t z‖ₑ := by
  let p := (KR K χ R (z.1.1-z.2.1),KR K χ R (z.2.1-z.1.1))
  have he : partnerDeriv K χ R U t z.1 z.2 = velocity U t z p := (velocity_apply hd p).symm
  rw [he,mul_comm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (((velocity U t z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (max_le (hA _) (hA _)) (norm_nonneg _)))

theorem variance (hN : 2 ≤ N) (hR : Continuous (KR K χ R))
    (hi : Integrable (Function.uncurry (partnerDeriv K χ R U t)) (μ.prod μ))
    (hd : ∀ᵐ z ∂μ.prod μ, DifferentiableAt ℝ U (t,z))
    {A M E : ℝ} (hA : ∀ y, ‖KR K χ R y‖ ≤ A) (hM : 0 ≤ M)
    {S : Phase d → ℝ} (hS : ∀ z, 0 ≤ S z) (hE : 0 ≤ E)
    (hs : eLpNorm S 2 μ ≤ ENNReal.ofReal E)
    (hw : ∀ z, (∫⁻ y, ‖velocity U t (y,z)‖ₑ ∂μ) ≤ ENNReal.ofReal M ∧
      (∫⁻ y, ‖velocity U t (z,y)‖ₑ ∂μ) ≤ ENNReal.ofReal (S z) * ENNReal.ofReal M) :
    (∫⁻ Z, ‖sameDev μ (projDiff μ (partnerDeriv K χ R U t)) Z‖ₑ ∂sameProd μ N) ≤
      ENNReal.ofReal (((N:ℝ)-1)⁻¹ * Real.sqrt N * (2*(A*M*E)+2*(A*M))) := by
  have hm := partnerDeriv_meas hR U t
  have hA0 := (norm_nonneg _).trans (hA 0)
  refine projDiff_L2 hN hi hm (by positivity) (by positivity) ?_ ?_
  · rw [ENNReal.ofReal_mul (show 0 ≤ A*M by positivity)]
    refine le_trans ?_ (mul_le_mul_right hs _)
    rw [← Real.enorm_eq_ofReal (show 0 ≤ A*M by positivity),← eLpNorm_const_smul]
    apply eLpNorm_mono_enorm_ae hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    filter_upwards [Measure.ae_ae_of_ae_prod hd] with z hz
    refine (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono_ae (hz.mono fun y hy => partner_le hA (z,y) hy)).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Pi.smul_apply,smul_eq_mul,enorm_mul,
      Real.enorm_eq_ofReal (show 0 ≤ A*M by positivity), Real.enorm_eq_ofReal (hS z),
      ENNReal.ofReal_mul hA0]
    exact (mul_le_mul_right (hw z).2 _).trans_eq (by ac_rfl)
  · have he : eLpNorm (fun _ : Phase d => A*M) 2 μ = ENNReal.ofReal (A*M) := by
      rw [eLpNorm_const _ (by norm_num) (NeZero.ne _),measure_univ,ENNReal.one_rpow,mul_one,
        Real.enorm_eq_ofReal (show 0 ≤ A*M by positivity)]
    rw [← he]
    apply eLpNorm_mono_enorm_ae hm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_swap_of_ae hd)] with z hz
    refine (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono_ae (hz.mono fun y hy => partner_le hA (y,z) hy)).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Real.enorm_eq_ofReal (show 0 ≤ A*M by positivity), ENNReal.ofReal_mul hA0]
    exact mul_le_mul_right (hw z).1 _

#print axioms variance
end KineticRiesz.Pro.MainC.Equal
