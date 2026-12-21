module
public import KineticRiesz.Pro.MainPPull
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

theorem lower_lip (h : ℝ) :
    LipschitzWith 1 (fun p : ℝ × Config d N => max (p.1-h) 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul,Prod.dist_eq]
  refine le_trans ?_ (le_max_left _ _)
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x.1 h with hx|hx <;> rcases le_total y.1 h with hy|hy <;>
    simp only [max_def] <;> split_ifs <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (x.1-y.1),neg_le_abs (x.1-y.1)]

theorem primitive_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α h a : ℝ) (i j : Fin N) :
    LocallyLipschitz (primitive K χ ψ r₀ M δ α r b h f a₀ Zf a i j) := by
  have hp : Family (fun q : Unit × ℝ => fun p : ℝ × Config d N => (1-(p.1-q.2)/h)) :=
    ((Family.ofLocal (contDiff_fst (𝕜 := ℝ) (n := 1)).locallyLipschitz).sub
      (Family.const continuous_snd)).map
        (show ContDiff ℝ 1 (fun x : ℝ => 1-x/h) by fun_prop)
  have hs' := (source_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α h a i j).reindex
    (continuous_snd : Continuous (Prod.snd : Unit × ℝ → ℝ))
  have hI := (hp.prod hs').map (contDiff_fst.mul contDiff_snd)
  exact (hI.integral (Family.ofLocal (lower_lip h).locallyLipschitz)
    (Family.ofLocal (contDiff_fst (𝕜 := ℝ) (n := 1)).locallyLipschitz)).loc ()

theorem pull_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α h : ℝ) (i j : Fin N) :
    LocallyLipschitz fun p : ℝ × Config d N => primitive K χ ψ r₀ M δ α r b h f a₀ Zf 0 i j
      (p.1,fun k => flowAt Zf 0 p.1 (p.2 k)) :=
  (primitive_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α h 0 i j).comp (back_lip hd hK2 hs hKb hr hw hsol hZ N)


theorem sum_local {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LocallyLipschitz.const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1+p.2) by fun_prop).locallyLipschitz.comp
      ((hf i).prodMk ih)

theorem fine_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α : ℝ) (hh : 0 < h) (N : ℕ) :
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (fine K χ ψ r₀ M δ α r b h f a₀ Zf (N := N)) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set (Config d N))
  let g (i j : Fin N) := fun p : ℝ × Config d N => primitive K χ ψ r₀ M δ α r b h f a₀ Zf 0 i j
    (p.1,fun k => flowAt Zf 0 p.1 (p.2 k))
  let G := fun p => ((N:ℝ)-1)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), g i j p
  have hg (i j : Fin N) : LocallyLipschitz (g i j) := pull_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α h i j
  have hG : LocallyLipschitz G :=
    (show ContDiff ℝ 1 fun x : ℝ => ((N:ℝ)-1)⁻¹ * x by fun_prop).locallyLipschitz.comp
      (sum_local Finset.univ (fun i => sum_local (Finset.univ.filter (fun j => j ≠ i)) (hg i)))
  have he (p) (hp : p ∈ S) : fine K χ ψ r₀ M δ α r b h f a₀ Zf p = G p := by
    rw [fine_eq hh]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    have hf := primitive_eq hd hK2 hs hKb hr hw hsol hZ hf₀ χ ψ r₀ M δ α r b hh a₀
      (left_mem_Icc.2 T.2) hp.1 i j (fun k => flowAt Zf 0 p.1 (p.2 k))
    have hback (k) : flowAt Zf p.1 0 (flowAt Zf 0 p.1 (p.2 k)) = p.2 k :=
      (cocycle hd hK2 hs hKb hr hw hsol hZ hf₀ hp.1 (left_mem_Icc.2 T.2) hp.1 _).trans (hZ _ _).1
    rw [show (fun k => flowAt Zf p.1 0 (flowAt Zf 0 p.1 (p.2 k))) = p.2 from funext hback] at hf
    exact hf
  intro p hp
  obtain ⟨L,U,hU,hL⟩ := hG p
  refine ⟨L,U ∩ S,inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
    fun x hx y hy => ?_⟩
  rw [he x hx.2, he y hy.2]
  exact hL hx.1 hy.1

#print axioms fine_lip
end Fine
end KineticRiesz.Pro.MainC
