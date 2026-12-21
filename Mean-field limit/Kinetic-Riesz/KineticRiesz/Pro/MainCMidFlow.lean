module
public import KineticRiesz.Pro.MainCMidR
public import KineticRiesz.Pro.MainPSplit
public import KineticRiesz.Impl.LaneC.LemFieldderHit

/-! Joint local Lipschitz regularity of the displaced position, uniformly
in the internal time on compact sets. All times in the flow are clamped. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


theorem flowAt_cocycle (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (a v u : ℝ) (x : Phase d) :
    flowAt Zf u v (flowAt Zf v a x) = flowAt Zf u a x := by
  let c := projIcc 0 (T:ℝ) T.2
  have he (r : ℝ) : projIcc 0 (T:ℝ) T.2 (c r) = c r := projIcc_of_mem T.2 (c r).2
  simpa only [flowAt,he] using
    Fine.cocycle hd hK2 hs hKb hr hw hsol hZ hf₀ (c a).2 (c v).2 (c u).2 x

theorem forward_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (a : ℝ) :
    LocallyLipschitz fun p : ℝ × Phase d => flowAt Zf p.1 a p.2 := by
  obtain ⟨_,B,_,hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (by have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith) hw hsol
  obtain ⟨_,⟨L,hL⟩,_⟩ := flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  let g := fun p : ℝ × Phase d => flowAt Zf p.1 a p.2
  have hc : Continuous g := (flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  intro p
  obtain ⟨C,hC⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn hc.snd.continuousOn
  let A := |C| + B * (T + 1)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨⟨L + A, by positivity⟩, _,closedBall_mem_nhds p one_pos,
    LipschitzOnWith.of_dist_le_mul fun x _ y hy => ?_⟩
  have h1 : dist (g x) (flowAt Zf x.1 a y.2) ≤ L * dist x y :=
    ((hL x.1 a).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.dist_eq (x := x)]; exact le_max_right _ _) L.2)
  have h2 : dist (flowAt Zf x.1 a y.2) (g y) ≤ A * dist x y := by
    rw [← flowAt_cocycle hd hK2 hs hKb hr hw hsol hZ hf₀ a y.1 x.1 y.2,dist_eq_norm]
    refine (flow_disp_le hZ hB (projIcc 0 (T:ℝ) T.2 y.1) (g y)
      (projIcc 0 (T:ℝ) T.2 x.1)).trans ?_
    have ha : |(projIcc 0 (T:ℝ) T.2 x.1 : ℝ) - projIcc 0 (T:ℝ) T.2 y.1| ≤ |x.1-y.1| :=
      Set.abs_projIcc_sub_projIcc T.2
    refine mul_le_mul (add_le_add_left ((hC y hy).trans (le_abs_self _)) _) (ha.trans ?_)
      (abs_nonneg _) hA
    rw [← Real.dist_eq,Prod.dist_eq (x := x)]; exact le_max_left _ _
  change dist (g x) (g y) ≤ ((L:ℝ) + A) * dist x y
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add h1 h2)

#print axioms forward_lip
end KineticRiesz.Pro.MainC
