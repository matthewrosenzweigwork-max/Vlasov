module
public import KineticRiesz.Pro.MainPDef
public import KineticRiesz.Pro.MainCLip
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZero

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

theorem cocycle (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) {a : ℝ} (ha : a ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hu : u ∈ Icc (0:ℝ) T) (x : Phase d) :
    flowAt Zf u t (flowAt Zf t a x) = flowAt Zf u a x := by
  obtain ⟨y,rfl⟩ := (product_regular hd hK2 hs hKb hr hw hf₀ hsol).2.2 a ha x
  rw [flowAt_comp_phi hd hK2 hs hKb hr hw hsol hZ ht ha,
      flowAt_comp_phi hd hK2 hs hKb hr hw hsol hZ hu ht,flowAt_comp_phi hd hK2 hs hKb hr hw hsol hZ hu ha]

theorem pi_lip {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X]
    {g : Fin N → X → Y} (hg : ∀ i, LocallyLipschitz (g i)) :
    LocallyLipschitz fun x i => g i x := by
  intro p
  choose C hC using fun i => (hg i).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p 1)
  refine ⟨∑ i, C i,_,closedBall_mem_nhds p zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  exact ((hC i).dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (Finset.single_le_sum (f := C) (by intros; positivity)
      (Finset.mem_univ i))) dist_nonneg)

theorem back_pi {Y : Type*} [MetricSpace Y] [ProperSpace Y] {g : ℝ × Y → Y}
    (hg : LocallyLipschitz g) (N : ℕ) :
    LocallyLipschitz (fun p : ℝ × (Fin N → Y) => (p.1,fun i => g (p.1,p.2 i))) := by
  have ht : LipschitzWith 1 (Prod.fst : ℝ × (Fin N → Y) → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Prod.dist_eq]
  have hp (i : Fin N) : LipschitzWith 1 (fun p : ℝ × (Fin N → Y) => (p.1,p.2 i)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one,one_mul,Prod.dist_eq,Prod.dist_eq (x := x)]
    exact max_le_max le_rfl ((dist_pi_le_iff dist_nonneg).mp le_rfl i)
  have hl (i : Fin N) : LocallyLipschitz fun p : ℝ × (Fin N → Y) => g (p.1,p.2 i) :=
    hg.comp (hp i).locallyLipschitz
  exact ht.locallyLipschitz.prodMk (pi_lip (g := fun (i : Fin N) (p : ℝ × (Fin N → Y)) => g (p.1,p.2 i)) hl)

theorem back_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (N : ℕ) :
    LocallyLipschitz fun p : ℝ × Config d N => (p.1,fun i => flowAt Zf 0 p.1 (p.2 i)) := by
  obtain ⟨L,B,hL,hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (by have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith) hw hsol
  have hg := back_pi (inverse_lip hZ hL hB) N
  let a : Icc (0:ℝ) T := ⟨0,left_mem_Icc.2 T.2⟩
  have he : a = projIcc 0 (T:ℝ) T.2 (0:ℝ) := (projIcc_of_mem _ a.2).symm
  exact Eq.mp (congrArg (fun v : Icc (0:ℝ) T => LocallyLipschitz (fun p : ℝ × Config d N =>
    (p.1,fun i => Zf v (projIcc 0 (T:ℝ) T.2 p.1) (p.2 i)))) he) hg

#print axioms cocycle
#print axioms back_lip
end Fine
end KineticRiesz.Pro.MainC
