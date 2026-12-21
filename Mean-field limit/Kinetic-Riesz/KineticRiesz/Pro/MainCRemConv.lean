module
public import KineticRiesz.Pro.MainCRemPair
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


theorem rem_midScore (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hψ : IsScoreCutoff ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
    ∀ x, ‖midScore ψ b t f a₀ Zf x u‖ ≤ C * (aAt a₀ Zf t x + b)⁻¹ := by
  obtain ⟨C,hsb⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  refine ⟨max C 0,le_max_right _ _,fun b hb u hu t ht x => ?_⟩
  have hv := (hsb b hb u hu).2.1 (flowAt Zf u t x)
  unfold regSigma at hv
  rw [KineticRiesz.Impl.LaneC.PropGradientAux.aAt_flowAt hd hs hK2 hKb hr hw hsol hZ hu ht x] at hv
  have ha : 0 ≤ aAt a₀ Zf t x := (ha₀.2.1 _).1
  exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (add_nonneg ha hb.1.le)))

theorem rem_velJac (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, ∀ x v,
    ‖velJacAt Zf u t x v‖ ≤ C * |u-t| * ‖v‖ := by
  obtain ⟨C,hC,hv⟩ := flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  refine ⟨C,hC,fun u hu t ht x v => ((velJacAt Zf u t x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have h := (hv u hu t ht x x).1
  rw [blkL_apply] at h
  exact h

#print axioms rem_midScore
#print axioms rem_velJac
end KineticRiesz.Pro.MainC
