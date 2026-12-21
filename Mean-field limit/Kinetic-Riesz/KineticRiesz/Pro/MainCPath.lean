module
public import KineticRiesz.Pro.MainCWindow

/-! Overlapping pair windows and the continuity needed for the moving
time integral on a fixed pair path. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

theorem path_overlap {L LR : ℝ≥0} {R a b c t : ℝ}
    {P Q : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hF : ∀ u ∈ Ioc b c, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hP : IsPairPath K χ f N R a t P) (hQ : IsPairPath K χ f N R b c Q)
    (ha : a ≤ b) (hc : c ≤ t) (z : Phase d × Phase d) :
    ∀ u ∈ Icc b c, Q (P z c) u = P z u := by
  classical
  let P' := fun y => if y = P z c then P z else Q y
  have hP' : IsPairPath K χ f N R b c P' := by
    intro y
    unfold P'
    split_ifs with hy
    · subst y
      exact ⟨rfl, fun u hu => ((hP z).2 u (Icc_subset_Icc ha hc hu)).mono
        (Icc_subset_Icc ha hc)⟩
    · exact hQ y
  intro u hu
  simpa only [P', ite_eq_left rfl] using pairPath_unique hF hKR hN hP' hQ (P z c) u hu

theorem pairG_continuous_joint (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    {r b : ℝ} (hr₀ : 0 < r) (hb : 0 < b) (lam : ℝ) (c : Bool) :
    Continuous (fun z : ℝ × Phase d × Phase d =>
      pairG K χ ψ r b lam c (f (projIcc 0 (T : ℝ) T.2 z.1)) (aAt a₀ Z z.1) z.2.1 z.2.2) := by
  have hRS := regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb
  have hKr := Kr_continuous hχ hK2.continuousOn hr₀
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hZc := flowZero_continuous hZ hL hB
  obtain ⟨La₀, hLa₀⟩ := ha₀.1
  have hac : Continuous fun q : ℝ × Phase d => aAt a₀ Z q.1 q.2 := hLa₀.continuous.comp hZc
  have hp : Continuous fun z : ℝ × Phase d × Phase d => (z.1, z.2.1) := by fun_prop
  unfold pairG
  refine Continuous.mul ?_ ?_
  · exact (hKr.comp (by fun_prop)).inner (hRS.comp hp)
  · cases c
    · exact continuous_const
    · simp only [ite_true, mul_inv, inv_inv]
      exact continuous_const.sub (hχ.1.continuous.comp
        ((continuous_const.mul ((hac.comp hp).add continuous_const)).smul (by fun_prop)))

#print axioms path_overlap
#print axioms pairG_continuous_joint
end KineticRiesz.Pro.MainC
