module
public import KineticRiesz.Pro.MainCRemPair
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


theorem rem_joint (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b) (h t : ℝ) :
    let S := fun x u => ψ (aAt a₀ Zf u (flowAt Zf u t x) / b) •
      velScore (f (projIcc 0 (T:ℝ) T.2 u)) (flowAt Zf u t x)
    let F := fun q : (Phase d × Phase d × Pos d) × ℝ =>
      remPos (Kr K χ r) S Zf h t q.1.1 q.1.2.1 q.1.2.2 q.2
    Continuous F ∧ (∀ x u, u ∈ Icc (0:ℝ) T → S x u = midScore ψ b t f a₀ Zf x u) ∧
    Continuous (fun p : Phase d × ℝ => S p.1 p.2) := by
  intro S F
  obtain ⟨_,hF,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hK := Kr_contDiff hχ hK2 hr₀
  have hR := regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb
  have hS : Continuous (fun p : Phase d × ℝ => S p.1 p.2) :=
    hR.comp (continuous_snd.prodMk (hF.comp
      (continuous_snd.prodMk ((continuous_const (y:=t)).prodMk continuous_fst))))
  have hX : Continuous (fun q : Phase d × ℝ => (flowAt Zf q.2 t q.1).1) :=
    (hF.comp (continuous_snd.prodMk ((continuous_const (y:=t)).prodMk continuous_fst))).fst
  have hV : Continuous (fun q : (Phase d × Phase d × Pos d) × ℝ =>
      velJacAt Zf q.2 t q.1.1 q.1.2.2) :=
    ((hJ.comp (continuous_snd.prodMk ((continuous_const (y:=t)).prodMk continuous_fst.fst))).clm_apply
      ((continuous_const (y := (0:Pos d))).prodMk continuous_fst.snd.snd)).fst
  have hA := hK.continuous_fderiv (by decide)
  have hL : Continuous fun q : (Phase d × Phase d × Pos d) × ℝ => 1-(t-q.2)/h := by fun_prop
  have hx : Continuous fun q : (Phase d × Phase d × Pos d) × ℝ => (q.1.1,q.2) := by fun_prop
  have hy : Continuous fun q : (Phase d × Phase d × Pos d) × ℝ => (q.1.2.1,q.2) := by fun_prop
  refine ⟨(hL.mul ((hS.comp hx).inner ((hA.comp ((hX.comp hx).sub (hX.comp hy))).clm_apply hV))).sub
    (hL.mul ((hS.comp hy).inner ((hA.comp ((hX.comp hy).sub (hX.comp hx))).clm_apply hV))),?_,hS⟩
  intro x u hu
  have he : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu)
  simp [S,midScore,he]

theorem rem_pos_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T) :
    Measurable (fun q : Phase d × Phase d × Phase d => posAccel K χ ψ r b h f a₀ Zf t q.1 q.2.1 q.2.2) := by
  obtain ⟨hc,he,_⟩ := rem_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb h t
  let S := fun x u => ψ (aAt a₀ Zf u (flowAt Zf u t x) / b) •
      velScore (f (projIcc 0 (T:ℝ) T.2 u)) (flowAt Zf u t x)
  let P := fun q : Phase d × Phase d × Pos d =>
      remPos (Kr K χ r) S Zf h t q.1 q.2.1 q.2.2
  have hc' : Continuous (Function.uncurry P) := hc
  have hm := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hc' (max (t-h) 0) t
  have hk := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  obtain ⟨_,_,hl,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hf := (hl t ht).continuous.measurable
  let G := fun q : Phase d × Phase d × Phase d => (q.1,q.2.1,(kick K (f t) q.1 q.2.2).2)
  have hg : Measurable G := by unfold G kick; fun_prop
  convert hm.measurable.comp hg using 1
  funext q
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (max_le (by linarith) ht.1)] at hu
  have h0 := Icc_subset_Icc (le_max_right _ _) ht.2 hu
  simp only [Function.comp_apply,G,P,S,remPos,he _ u h0]

#print axioms rem_pos_meas
end KineticRiesz.Pro.MainC
