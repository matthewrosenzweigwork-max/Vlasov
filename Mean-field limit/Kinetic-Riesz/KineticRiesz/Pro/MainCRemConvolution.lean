module
public import KineticRiesz.Pro.MainCRemPair
public import KineticRiesz.Pro.GradMeanMaps
public import KineticRiesz.Impl.LaneC.LemFieldderVelJac
public import KineticRiesz.Impl.LaneC.PropGradientPairs
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux


noncomputable section
open KineticRiesz.Pro.GradPair KineticRiesz.Pro.GradMean
local instance : NormedAddCommGroup (Mat d) := inferInstance
local instance : NormedSpace ℝ (Mat d) := inferInstance

def eval1 (v a : Pos d) : Mat d →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.comp
    ((innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ (Pos d) v))

def eval2 (v : Pos d) : Mat d →L[ℝ] Pos d →L[ℝ] ℝ :=
  (innerSL ℝ).comp (ContinuousLinearMap.apply ℝ (Pos d) v)

theorem eval1_apply (v a : Pos d) (D : Mat d) (z : ℝ) : eval1 v a D z = z * inner ℝ a (D v) := rfl

theorem eval2_apply (v : Pos d) (D : Mat d) (z : Pos d) : eval2 v D z = inner ℝ z (D v) :=
  real_inner_comm z (D v)

theorem eval1_norm (v a : Pos d) : ‖eval1 v a‖ ≤ ‖a‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun D =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [eval1_apply,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg a))) (norm_nonneg z)).trans_eq ?_
  ring

theorem eval2_norm (v : Pos d) : ‖eval2 v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun D =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [eval2_apply]
  refine ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg z))).trans_eq ?_
  ring

theorem rem_convolution (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e : ℝ} (hα : 1+s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b > 0, ∀ u ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ (x v a : Pos d),
      |∫ z, inner ℝ a (fderiv ℝ (Kr K χ r) (x - (flowAt Zf u t z).1) v) ∂densMeas (f t)| ≤
        C * r ^ rho d e * ‖a‖ * ‖v‖ ∧
      |∫ z, inner ℝ (midScore ψ b t f a₀ Zf z u)
        (fderiv ℝ (Kr K χ r) ((flowAt Zf u t z).1 - x) v) ∂densMeas (f t)| ≤
        C * r ^ rho d e * ‖v‖ := by
  obtain ⟨C,hC,hp⟩ := unshifted_uniform (G := ℝ) hψ hd hs hK2 hKb hr hw hf₀ ha₀ hT hsol hZ hχ hα
  refine ⟨C,hC,fun b hb u hu t ht r hr' x v a => ?_⟩
  have hfin : ∀ᵐ z ∂(volume : Measure (Phase d)), ENNReal.ofReal (f t z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hm := (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
  simp only [densMeas, integral_withDensity_eq_integral_toReal_smul hm hfin,
    ENNReal.toReal_ofReal (hsol.nonneg t ht _),smul_eq_mul]
  constructor
  · have hb' := ((hp b hb u hu t ht r hr' true).1 (eval1 v a)).1 x
    simp only [eval1_apply,oriented_sub,ite_true,Real.norm_eq_abs] at hb'
    refine hb'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (eval1_norm v a) hC)
      (Real.rpow_nonneg hr'.1.le _)).trans_eq ?_)
    ring
  · have hb' := ((hp b hb u hu t ht r hr' false).2 (eval2 v)).1 x
    simp only [eval2_apply,oriented_sub,Bool.false_eq_true,ite_false,real_inner_smul_left,
      Real.norm_eq_abs] at hb'
    refine hb'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (eval2_norm v) hC)
      (Real.rpow_nonneg hr'.1.le _)).trans_eq ?_)
    ring

#print axioms rem_convolution
end
end KineticRiesz.Pro.MainC
