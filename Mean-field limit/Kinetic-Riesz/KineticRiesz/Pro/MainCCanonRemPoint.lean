module
public import KineticRiesz.Pro.MainCCanonRemMiddle
public import KineticRiesz.Pro.MainCCanonRemSplit
public import KineticRiesz.Pro.MainCRemBound
public import KineticRiesz.Pro.MainCRemConvolution

/-! Integrate the middle variable of the position term against the
actual one-particle law. Spatial integration by parts in that variable
is supplied by rem_convolution for each of the two score placements. -/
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
theorem omitMid_posAccel_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e : ℝ} (hα : 1+s ≤ alpha d e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ b ∈ Ioc (0:ℝ) 1, ∀ h > 0,
      ∀ t ∈ Icc (0:ℝ) T, ∀ x z,
      |omitMid (densMeas (f t)) (posAccel K χ ψ r b h f a₀ Zf t) x z| ≤
        D * r ^ rho d e * h^2 * (1+(aAt a₀ Zf t x + b)⁻¹) * ‖(kick K (f t) x z).2‖ := by
  obtain ⟨D,hD,hav⟩ := rem_convolution hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hα
  obtain ⟨B,hB,hS⟩ := rem_midScore hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨C,hC,hV⟩ := rem_velJac hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨A,hA,hK⟩ := Kr_quant hd hs hK2 hKb hχ hα (by norm_num : (0:ℝ) < 1/2)
  refine ⟨D*(1+B)*C,by positivity,fun r hr' b hb h hh t ht x z => ?_⟩
  have hrp := hr'.1
  have hbp := hb.1
  have hsx : 0 ≤ (aAt a₀ Zf t x + b)⁻¹ :=
    inv_nonneg.mpr (add_nonneg (show 0 ≤ aAt a₀ Zf t x from (ha₀.2.1 _).1) hbp.le)
  have : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  obtain ⟨_,he,hSc⟩ := rem_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr'.1 hb.1 h t
  obtain ⟨_,hFc,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  let k := (kick K (f t) x z).2
  let V := fun u => velJacAt Zf u t x k
  let X := fun y u => (flowAt Zf u t y).1
  let S := fun y u => ψ (aAt a₀ Zf u (flowAt Zf u t y) / b) •
      velScore (f (projIcc 0 (T:ℝ) T.2 u)) (flowAt Zf u t y)
  let F := fun y u => inner ℝ (S x u) (fderiv ℝ (Kr K χ r) (X x u-X y u) (V u))
  let G := fun y u => inner ℝ (S y u) (fderiv ℝ (Kr K χ r) (X y u-X x u) (V u))
  have sub : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  have hX : Continuous (Function.uncurry X) :=
    (hFc.comp (continuous_snd.prodMk ((continuous_const (y:=t)).prodMk continuous_fst))).fst
  have hV' : Continuous V :=
    ((hJ.comp (continuous_id.prodMk (continuous_const (y := (t,x))))).clm_apply
      (continuous_const (y := ((0,k):Phase d)))).fst
  have hKr := (Kr_contDiff hχ hK2 hr'.1).continuous_fderiv (by decide)
  have hx : Continuous fun q : Phase d × ℝ => (x,q.2) := by fun_prop
  have hcF : Continuous (Function.uncurry F) :=
    (hSc.comp hx).inner ((hKr.comp ((hX.comp hx).sub hX)).clm_apply (hV'.comp continuous_snd))
  have hcG : Continuous (Function.uncurry G) :=
    hSc.inner ((hKr.comp (hX.sub (hX.comp hx))).clm_apply (hV'.comp continuous_snd))
  have hv (u : ℝ) (hu : u ∈ Icc (max (t-h) 0) t) : ‖V u‖ ≤ C*h*‖k‖ := by
    refine (hV u (sub hu) t ht x k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (norm_nonneg _))
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith [le_trans (le_max_left (t-h) 0) hu.1]
  have hfg (y : Phase d) (u : ℝ) (hu : u ∈ Icc (max (t-h) 0) t) (Y : Pos d) :
      ‖inner ℝ (S y u) (fderiv ℝ (Kr K χ r) Y (V u))‖ ≤
        B*b⁻¹ * (A*r^(-(alpha d e+1)) * (C*h*‖k‖)) := by
    rw [show S y u = midScore ψ b t f a₀ Zf y u from he y u (sub hu)]
    have hinv : (aAt a₀ Zf t y+b)⁻¹ ≤ b⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hb.1 (le_add_of_nonneg_left
        (show 0 ≤ aAt a₀ Zf t y from (ha₀.2.1 _).1))
    have hg := (hS b hb u (sub hu) t ht y).trans (mul_le_mul_of_nonneg_left hinv hB)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hg ?_ (norm_nonneg _) (by positivity))
    exact ((fderiv ℝ (Kr K χ r) Y).le_opNorm _).trans (mul_le_mul (hK r hr'.1 hr'.2 Y).2.1
      (hv u hu) (norm_nonneg _) (by positivity))
  have hM := averaged_mid_integral (μ:=densMeas (f t))
    (A:=D*r^rho d e*(B*(aAt a₀ Zf t x+b)⁻¹)*(C*h*‖k‖))
    (B:=D*r^rho d e*(C*h*‖k‖)) (by positivity) (by positivity) hh ht.1 hcF hcG
    (fun y u hu => ⟨hfg x u hu (X x u-X y u),hfg y u hu (X y u-X x u)⟩)
  have hI := hM (by
    intro u hu
    have hc := hav b hb.1 u (sub hu) t ht r hr' (X x u) (V u) (S x u)
    have hsu : ‖S x u‖ ≤ B*(aAt a₀ Zf t x+b)⁻¹ :=
      (congrArg norm (he x u (sub hu))).le.trans (hS b hb u (sub hu) t ht x)
    refine ⟨hc.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsu (by positivity))
      (hv u hu) (norm_nonneg _) (by positivity)),?_⟩
    have heG (y) : G y u = inner ℝ (midScore ψ b t f a₀ Zf y u)
        (fderiv ℝ (Kr K χ r) (X y u-X x u) (V u)) := by
      unfold G
      rw [show S y u = _ from he y u (sub hu)]
    simp_rw [heG]
    exact hc.2.trans (mul_le_mul_of_nonneg_left (hv u hu) (by positivity)))
  refine le_trans (le_of_eq ?_) (hI.trans ?_)
  · congr 1
    apply integral_congr_ae
    filter_upwards with y
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (max_le (by linarith) ht.1)] at hu
    unfold F G
    rw [show S y u = _ from he y u (sub hu),show S x u = _ from he x u (sub hu)]
    rfl
  · change _ ≤ D*(1+B)*C * r ^ rho d e * h^2 * (1+(aAt a₀ Zf t x + b)⁻¹) * ‖k‖
    have ha : 0 ≤ D*r^rho d e*C*h^2*‖k‖*(B+(aAt a₀ Zf t x+b)⁻¹) := by positivity
    linarith only [ha]

#print axioms omitMid_posAccel_bound
end KineticRiesz.Pro.MainC
