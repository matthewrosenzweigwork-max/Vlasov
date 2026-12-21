module
public import KineticRiesz.Pro.MainCMidR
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


noncomputable def remPos (g : Pos d → Pos d) (S : Phase d → ℝ → Pos d)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (h t : ℝ) (x y : Phase d) (v : Pos d) (u : ℝ) : ℝ :=
  let X := (flowAt Zf u t x).1
  let Y := (flowAt Zf u t y).1
  let V := velJacAt Zf u t x v
  midIntegrand g (1-(t-u)/h) (S x u) X Y V -
  midIntegrand g (1-(t-u)/h) (S y u) Y X V

noncomputable def posAccel (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t : ℝ) (x y z : Phase d) : ℝ :=
  ∫ u in max (t-h) 0..t,
    remPos (Kr K χ r) (midScore ψ b t f a₀ Zf) Zf h t x y (kick K (f t) x z).2 u

noncomputable def scoreAccel (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (S : Phase d × Phase d → Pos d × Pos d →L[ℝ] ℝ) (t : ℝ) (x y z : Phase d) : ℝ :=
  S (x,y) ((kick K (f t) x z).2,0)

theorem aggr_univ (V : Fin N → Fin N → ℝ) :
    pairAggr Finset.univ V = ((N:ℝ)-1)⁻¹ *
      ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2), V q.1 q.2 := by
  rw [pairAggr,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Finset.sum_filter,ne_comm]

theorem aggr_expand (Z : Config d N) (V : Phase d → Phase d → Phase d → ℝ) :
    pairAggr Finset.univ (fun i j => ((N:ℝ)-1)⁻¹ * ∑ k ∈ Finset.univ.erase i, V (Z i) (Z j) (Z k)) =
      ((N:ℝ)-1)⁻¹ * ustat (fun x y => V x y y) Z + tripleStatistic V Z := by
  rw [aggr_univ,ustat,tripleStatistic,sq,←mul_assoc,←mul_add,←Finset.sum_add_distrib,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.add_sum_erase _ (fun k => V (Z q.1) (Z q.2) (Z k))
    (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hq).2.symm,Finset.mem_univ _⟩)]

theorem remPos_linear (g : Pos d → Pos d) (S : Phase d → ℝ → Pos d)
    (Z : Config d N) (i j : Fin N) (u : ℝ) :
    remPos g S Zf h t (Z i) (Z j) (DeltaK K (f t) Z i) u =
    ((N:ℝ)-1)⁻¹ * ∑ k ∈ Finset.univ.erase i,
      remPos g S Zf h t (Z i) (Z j) (kick K (f t) (Z i) (Z k)).2 u := by
  simp only [remPos,midIntegrand,DeltaK,kick,Finset.filter_ne',map_smul,map_sum,
    inner_smul_right,inner_sum]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem remPos_cont (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b) (h t : ℝ) :
    let X := fun x u => (flowAt Zf u t x).1
    let V := fun x v u => velJacAt Zf u t x v
    let S := midScore ψ b t f a₀ Zf
    let F := fun (x y z : Phase d) v u =>
      midIntegrand (Kr K χ r) (1-(t-u)/h) (S x u) (X x u) (X y u) (V z v u)
    (∀ x y z v, ContinuousOn (F x y z v) (Icc (0:ℝ) T)) ∧
    ∀ x y v, ContinuousOn (remPos (Kr K χ r) S Zf h t x y v) (Icc (0:ℝ) T) := by
  intro X V S F
  obtain ⟨_,hF,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hK := Kr_contDiff hχ hK2 hr₀
  have hS (x) : ContinuousOn (S x) (Icc (0:ℝ) T) := by
    have hc : Continuous fun u : ℝ => flowAt Zf u t x :=
      hF.comp (continuous_id.prodMk (continuous_const (y := (t,x))))
    have hR := regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb
    refine (hR.comp (continuous_id.prodMk hc)).continuousOn.congr fun u hu => ?_
    have he : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu)
    simp only [Function.comp_apply, id_eq, S, midScore, he]
  have hX (x) : Continuous (X x) :=
    (hF.comp (continuous_id.prodMk (continuous_const (y := (t,x))))).fst
  have hV (x v) : Continuous (V x v) := by
    have hj := hJ.comp (continuous_id.prodMk (continuous_const (y := (t,x))))
    exact (hj.clm_apply (continuous_const (y:=((0,v) : Phase d)))).fst
  have hc (x y z v) : ContinuousOn (F x y z v) (Icc (0:ℝ) T) :=
    (show Continuous (fun u : ℝ => 1-(t-u)/h) by fun_prop).continuousOn.mul
      ((hS x).inner (((hK.continuous_fderiv (by decide)).comp ((hX x).sub (hX y))).clm_apply
        (hV z v)).continuousOn)
  exact ⟨hc,fun x y v => (hc x y x v).sub (hc y x x v)⟩

#print axioms remPos_cont

theorem midR_expand (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T) (Z : Config d N) :
    let P := posAccel K χ ψ r b h f a₀ Zf t
    midR K χ ψ r b h f a₀ Zf t Z =
      ((N:ℝ)-1)⁻¹ * ustat (fun x y => P x y y) Z + tripleStatistic P Z := by
  intro P
  let l := max (t-h) 0
  have hl : l ≤ t := max_le (by linarith) ht.1
  have hi : Icc l t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  obtain ⟨h1,h2⟩ := remPos_cont hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb h t
  let S := midScore ψ b t f a₀ Zf
  let F := fun (i j k : Fin N) u => midIntegrand (Kr K χ r) (1-(t-u)/h) (S (Z i) u)
    (flowAt Zf u t (Z i)).1 (flowAt Zf u t (Z j)).1
    (velJacAt Zf u t (Z k) (DeltaK K (f t) Z k))
  have hF (i j k) : IntervalIntegrable (F i j k) volume l t :=
    ((h1 _ _ _ _).mono hi).intervalIntegrable_of_Icc hl
  have hrew : midR K χ ψ r b h f a₀ Zf t Z =
      pairAggr Finset.univ (fun i j => ∫ u in l..t, F i j i u - F j i i u) := by
    change pairAggr _ (fun i j => ∫ u in l..t, F i j i u - F i j j u) = _
    simp only [intervalIntegral.integral_sub (hF _ _ _) (hF _ _ _)]
    rw [pairAggr_sub,pairAggr_sub,pairAggr_swap _ (fun i j => ∫ u in l..t, F i j j u)]
  rw [hrew,← aggr_expand]
  congr 1
  funext i j
  change (∫ u in l..t, remPos (Kr K χ r) S Zf h t (Z i) (Z j) (DeltaK K (f t) Z i) u) = _
  simp_rw [remPos_linear]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · rfl
  intro k _
  exact ((h2 _ _ _).mono hi).intervalIntegrable_of_Icc hl

#print axioms midR_expand
end KineticRiesz.Pro.MainC
