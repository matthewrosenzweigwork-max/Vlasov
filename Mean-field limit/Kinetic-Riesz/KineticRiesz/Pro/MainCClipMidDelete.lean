module
public import KineticRiesz.Pro.MainCClipMidHits
public import KineticRiesz.Pro.MainCDeleteClip
public import KineticRiesz.Pro.MainCAlong
public import KineticRiesz.Pro.MainCProj
public import KineticRiesz.Impl.LaneC.PropGradientRemove

/-! The second shifted statistic after deleting a pair is independent of its two
coordinates. Before taking the weighted difference, isolate the three contributions
in lines 3027–3064, preserving the original normalization throughout. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneM.Grad
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ H α r b h t u s CK Ca e ζ l : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℝ → Phase d × Phase d → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem midW_unchanged (del : Finset (Fin N)) (x y : Config d N) (ξ : ℝ → ℝ) :
    let keep := Finset.univ \ del
    midW K χ ψ r₀ M δ H α r b h u t ζ f a₀ Zf keep keep ξ (zdMap del x y) =
      midW K χ ψ r₀ M δ H α r b h u t ζ f a₀ Zf keep keep ξ y := by
  intro keep
  have hz (k : Fin N) (hk : k ∈ keep) : zdMap del x y k = y k :=
    zdMap_of_notMem (Finset.mem_sdiff.mp hk).2 x y
  unfold midW
  congr 1
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.mp hj).1
  simp only [Xtilde_congr K χ r₀ M δ H α f Zf (src:=keep) (i:=i) (j:=j) (hz i hi)
    (fun k hk _ _ => hz k hk),
    Xtilde_congr K χ r₀ M δ H α f Zf (src:=keep) (i:=j) (j:=i) (hz j hj')
    (fun k hk _ _ => hz k hk),hz i hi]

theorem mid_unchanged (p : Tag N) (x y : Config d N) :
    mid K χ ψ r₀ M δ H α r b h f a₀ Zf (afterTag p) P t (zdMap (pairSet p) x y) =
      mid K χ ψ r₀ M δ H α r b h f a₀ Zf (afterTag p) P t y := by
  have hz (k : Fin N) (hk : k ∈ afterTag p) : zdMap (pairSet p) x y k = y k :=
    zdMap_of_notMem (Finset.mem_sdiff.mp hk).2 x y
  unfold mid afterTag
  rw [midW_unchanged,midW_unchanged]
  congr 2
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [hz i hi,hz j (Finset.mem_filter.mp hj).1]

theorem mid_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hr₀ : 0 < r₀) (hM : 0 < M)
    (hH : 0 < H) (hrp : 0 < r) (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hP : Measurable (P t)) (keep : Finset (Fin N)) :
    Measurable (mid K χ ψ r₀ M δ H α r b h f a₀ Zf keep P t) := by
  have hW (ζ : ℝ) := orderedField_meas (V := midTerm K χ ψ r₀ M δ H α r b h t ζ f a₀ Zf keep)
    (midTerm_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hM hH hrp hb hh ht keep) keep
  have hP' := orderedField_meas (V := fun Z i j => P t (Z i,Z j))
    (fun i j => hP.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))) keep
  have hW' (ζ : ℝ) : Measurable (midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t ζ f a₀ Zf
      keep keep (fun u => 1-(t-u)/h)) := by
    convert hW ζ using 1
    exact funext fun Z => (midTerm_sum _ _ Z).symm
  exact (measurable_const.mul hP').add ((hW' 1).sub (hW' 0))

theorem midW_zero (hut : max (t-h) 0 ≤ t)
    (hQ : ∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2))
    (keep src : Finset (Fin N)) (Z : Config d N) (l : ℝ) :
    midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t 0 f a₀ Zf keep src (fun u => 1-(t-u)/h) Z =
      ((N:ℝ)-1)⁻¹ * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
        B K χ ψ f (aAt a₀ Zf) r b l h false Q (t,Z i,Z j) := by
  unfold midW B pairB
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hut] at hu
  simp only [hQ _ u hu,pairG,Xtilde,zero_smul,sub_zero,Prod.mk.eta,Bool.false_eq_true,
    if_false,mul_one]
  rw [real_inner_comm]

def midProjectionTerm (N : ℕ) (μ : Measure (Phase d)) (U : Phase d → Phase d → ℝ)
    (Z : Config d N) (i j : Fin N) :=
  ((N:ℝ)-1)⁻¹ * (KineticRiesz.Impl.LaneB.LemStats.recenter μ U (Z i) (Z j) - U (Z i) (Z j))

theorem mid_decompose (hut : max (t-h) 0 ≤ t)
    (hQ : ∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2))
    (keep : Finset (Fin N)) (Z : Config d N) (l : ℝ) :
    let U := B K χ ψ f (aAt a₀ Zf) r b l h false Q
    let P := fun t p => project (fun t => densMeas (f t)) U (t,p)
    mid K χ ψ r₀ M δ H α r b h f a₀ Zf keep P t Z =
      orderedField (midProjectionTerm N (densMeas (f t)) (fun x y => U (t,x,y))) keep Z +
      midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t 1 f a₀ Zf keep keep (fun u => 1-(t-u)/h) Z := by
  intro U P
  rw [mid,midW_zero hut hQ keep keep Z l]
  simp only [orderedField,midProjectionTerm,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold P project U
  ring

#print axioms mid_unchanged
#print axioms mid_meas
#print axioms mid_decompose
end KineticRiesz.Pro.MainC
