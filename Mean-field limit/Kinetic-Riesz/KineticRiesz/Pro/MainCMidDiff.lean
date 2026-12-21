module
public import KineticRiesz.Pro.MainCMidSum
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

noncomputable def midScore (ψ : ℝ → ℝ) (b t : ℝ) (f : ℝ → Phase d → ℝ)
    (a₀ : Phase d → ℝ) (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (z : Phase d) (u : ℝ) : Pos d :=
  ψ (aAt a₀ Zf u (flowAt Zf u t z) / b) • velScore (f u) (flowAt Zf u t z)

noncomputable def gradTerm (g : Pos d → Pos d) (ξ : ℝ → ℝ)
    (S : Fin N → ℝ → Pos d) (X : Fin N → Fin N → ℝ → ℝ → Pos d)
    (V : Fin N → Fin N → ℝ → ℝ → Pos d) (a u : ℝ) (i j : Fin N) : ℝ :=
  midIntegrand g (ξ u) (S i u) (X i j u a) (X j i u a) (V j i u a) -
  midIntegrand g (ξ u) (S i u) (X i j u a) (X j i u a) (V i j u a)

theorem midW_diff (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b) (hu : 0 ≤ u₀) (hut : u₀ ≤ t) (ht : t ≤ T)
    (I J : Finset (Fin N)) (ξ : ℝ → ℝ) (hξ : ContinuousOn ξ (Icc u₀ t)) (Z : Config d N) :
    let U := fun i j => Ushift K χ r₀ M δ H α f Zf J Z i j t
    let X := fun i j u => shiftedX Zf t u (Z i) (U i j)
    let V := fun i j u => shiftedV Zf t u (Z i) (U i j)
    let S := fun i => midScore ψ b t f a₀ Zf (Z i)
    midW K χ ψ r₀ M δ H α r b h u₀ t 1 f a₀ Zf I J ξ Z -
      midW K χ ψ r₀ M δ H α r b h u₀ t 0 f a₀ Zf I J ξ Z =
      ∫ a in (0:ℝ)..1, pairAggr I (fun i j => ∫ u in u₀..t,
        gradTerm (Kr K χ r) ξ S X V a u i j) := by
  intro U X V S
  obtain ⟨hD,hF,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hK := Kr_contDiff hχ hK2 hr₀
  have hS (i) : ContinuousOn (S i) (Icc u₀ t) := by
    have hc : Continuous fun u : ℝ => flowAt Zf u t (Z i) :=
      hF.comp (continuous_id.prodMk (continuous_const (y := (t,Z i))))
    have hR := regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb
    refine (hR.comp (continuous_id.prodMk hc)).continuousOn.congr fun u hU => ?_
    have hum : u ∈ Icc (0:ℝ) T := ⟨hu.trans hU.1,hU.2.trans ht⟩
    have he : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hum)
    simp only [Function.comp_apply, id_eq, S, midScore, he]
  have hX (i j) : Continuous (fun p : ℝ × ℝ => X i j p.2 p.1) := by
    have hc : Continuous fun p : ℝ × ℝ => shifted (Z i) (U i j) p.1 := by
      unfold shifted; fun_prop
    exact (hF.comp (continuous_snd.prodMk (continuous_const.prodMk hc))).fst
  have hV (i j) : Continuous (fun p : ℝ × ℝ => V i j p.2 p.1) := by
    have hc : Continuous fun p : ℝ × ℝ => shifted (Z i) (U i j) p.1 := by
      unfold shifted; fun_prop
    have hj := hJ.comp (continuous_snd.prodMk ((continuous_const (y:=t)).prodMk hc))
    exact (hj.clm_apply (continuous_const (y:=((0,U i j) : Phase d)))).fst
  let W := fun (a u : ℝ) i j => ξ u * inner ℝ (S i u) (Kr K χ r (X i j u a - X j i u a))
  refine pairAggr_FTC hut I (W := W) (G := gradTerm (Kr K χ r) ξ S X V) ?_ ?_ ?_
  · intro a i j
    have hc (i j) : Continuous fun u => X i j u a :=
      (hX i j).comp (continuous_const.prodMk continuous_id)
    exact hξ.mul ((hS i).inner (hK.continuous.comp ((hc i j).sub (hc j i))).continuousOn)
  · intro i j
    let D := Icc (0:ℝ) 1 ×ˢ Icc u₀ t
    have hm : MapsTo (@Prod.snd ℝ ℝ) D (Icc u₀ t) := fun _ h => h.2
    have hg := (hK.continuous_fderiv (by decide)).comp ((hX i j).sub (hX j i))
    have hc (k l) := (hξ.comp continuous_snd.continuousOn hm).mul
      (((hS i).comp continuous_snd.continuousOn hm).inner
        (hg.clm_apply (hV k l)).continuousOn)
    exact (hc j i).sub (hc i j)
  · intro a u _ i j
    exact force_deriv (hK.differentiable (by decide))
      (shifted_deriv (hD u t) (Z i) (U i j) a)
      (shifted_deriv (hD u t) (Z j) (U j i) a) (ξ u) (S i u)

#print axioms midW_diff
end KineticRiesz.Pro.MainC
