module
public import KineticRiesz.Pro.MainCCanonRemPoint
public import KineticRiesz.Pro.MainCJWeight

/-! The pair and single-label costs of the middle projection. -/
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
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.PropGradientAux

theorem weighted_mid_cost {g a w : Phase d → ℝ} [IsProbabilityMeasure (densMeas g)] {D A : ℝ} {B E F : ℝ≥0∞} (hE : E ≠ ⊤)
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hg : Measurable g) (hgn : ∀ x, 0 ≤ g x) (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x, 0 ≤ a x)
    (h0 : ∀ x, g x ≤ D*w x) (h1 : ∀ x, g x*a x ≤ D*w x)
    (h2 : ∀ x, g x*a x^2 ≤ D*w x)
    (hmass : ∫⁻ x, ENNReal.ofReal (w x) ≤ F)
    (hker : ∀ x : Pos d, ∫⁻ z, ‖K (x-z.1)-vlasovForce K g x‖ₑ^p ∂densMeas g ≤ E)
    (hrev : ∀ z : Phase d, ∫⁻ x : Phase d, ENNReal.ofReal (w x) *
      ‖K (x.1-z.1)-vlasovForce K g x.1‖ₑ ≤ B)
    {V : Phase d → Phase d → ℝ} (hm : Measurable (Function.uncurry V))
    (hV : ∀ x z, |V x z| ≤ A*(1+a x)*‖K (x.1-z.1)-vlasovForce K g x.1‖) :
    eLpNorm (Function.uncurry V) (ENNReal.ofReal p) ((densMeas g).prod (densMeas g)) ≤
      ENNReal.ofReal A * (ENNReal.ofReal (4*D) * (F*E))^(1/p) ∧
    ∀ z, ‖∫ x, V x z ∂densMeas g‖ₑ ≤ ENNReal.ofReal A * (ENNReal.ofReal (2*D) * B) := by
  have hp0 := zero_lt_one.trans hp
  have hV' (x z) : ‖V x z‖ₑ ≤ ENNReal.ofReal A * (ENNReal.ofReal (1+a x) *
      ‖K (x.1-z.1)-vlasovForce K g x.1‖ₑ) := by
    have hn := ha x
    rw [← ofReal_norm, ← ofReal_norm,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hA, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using hV x z)
  constructor
  · let μ := densMeas g
    have hne := (ENNReal.ofReal_pos.mpr hp0).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, lintegral_prod _ (hm.enorm.pow_const p).aemeasurable]
    have he : (ENNReal.ofReal A^p * (ENNReal.ofReal (4*D)*(F*E)))^(1/p) =
        ENNReal.ofReal A * (ENNReal.ofReal (4*D)*(F*E))^(1/p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p),← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne',ENNReal.rpow_one]
    refine (ENNReal.rpow_le_rpow ?_ (by positivity : 0 ≤ 1/p)).trans_eq he
    have hweight : ∫⁻ x, ENNReal.ofReal (1+a x)^p ∂μ ≤ ENNReal.ofReal (4*D)*F := by
      rw [show μ = densMeas g from rfl,densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _
        hg.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine le_trans ?_ (mul_le_mul_right hmass _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      have hax := ha x
      simp only [Pi.mul_apply]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
        ← ENNReal.ofReal_mul (hgn x), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (ha x)) hp2) (hgn x)).trans ?_
      rw [Real.rpow_two]
      nlinarith only [h0 x,h1 x,h2 x]
    refine le_trans ?_ (mul_le_mul_right ((mul_le_mul_left hweight E).trans_eq (mul_assoc _ _ _)) _)
    rw [← lintegral_mul_const' _ _ hE, ← lintegral_const_mul' _ _
      (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne]
    refine lintegral_mono fun x => ?_
    refine le_trans (lintegral_mono fun z => ENNReal.rpow_le_rpow (hV' x z) hp0.le) ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne,
      lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne]
    exact mul_le_mul_right (mul_le_mul_right (hker x.1) _) _
  · intro z
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono fun x => hV' x z) ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (le_trans ?_ (mul_le_mul_right (hrev z) _)) _
    rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _
      hg.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    simp only [Pi.mul_apply,← mul_assoc]
    rw [← ENNReal.ofReal_mul (hgn x), ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith only [h0 x,h1 x])) _

#print axioms weighted_mid_cost
end KineticRiesz.Pro.MainC
