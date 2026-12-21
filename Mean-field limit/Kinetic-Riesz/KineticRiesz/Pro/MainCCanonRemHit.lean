module
public import KineticRiesz.Pro.MainCCanonRemProjection
public import KineticRiesz.Impl.LaneC.LemPairScore
public import KineticRiesz.Impl.LaneC.PropGradientHilbertHit
public import KineticRiesz.Impl.LaneC.PropGradientPairs

/-! Uniform integral of the score derivative in the first label. -/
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
open Metric KineticRiesz.Impl.LaneC.PropGradientAux
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem score_D_hit (hd3 : d ≠ 2) (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hα : 1+s ≤ alpha d e) :
    ∃ D h₀ : ℝ, 0 ≤ D ∧ 0 < h₀ ∧ ∀ {N : ℕ} {c₀ r R b l h C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q →
      h ≤ h₀ → ∀ t ∈ Icc (0:ℝ) T, ∀ x y,
        ‖pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t) (x,y)‖ₑ ≤
        ENNReal.ofReal (D*r^(-alpha d e)) * ENNReal.ofReal ((aAt a₀ Zf t x+b)⁻¹ ^ 2) *
          ∫⁻ u in Icc (max (t-h) 0) t, (closedBall (0:Pos d) (2*r)).indicator 1
            ((flowAt Zf u t x).1 - (flowAt Zf u t y).1) := by
  obtain ⟨L,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨CL,hCL⟩ := regScore_local_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨A,hA,hK⟩ := Kr_quant hd hs hK2 hKb hχ hα (by norm_num : (0:ℝ) < 1/2)
  let h₀ : ℝ := 1 / (32*(L+1:ℝ))
  have hp : 0 < h₀ := by unfold h₀; positivity
  refine ⟨2*A*max CL 0,h₀,by positivity,hp,?_⟩
  intro N c₀ r R b l h C Cp Q hN hQ hsmall t ht x y
  have hb := hQ.hl.trans_le hQ.hlb
  have hh := hQ.hh
  have hrp := hQ.hr
  have hsub : Icc (max (t-h) 0) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  have hut := max_le (show t-h ≤ t by linarith) ht.1
  have hth : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have hF := fun u hu => hL u (hsub hu)
  have hk : LipschitzWith 0 (KR K χ R) := by
    rw [show KR K χ R = fun _ => 0 by funext y; simp [KR,hd3]]
    exact LipschitzWith.const _
  have hFm := fun u hu => hF u (Ioc_subset_Icc_self hu)
  have hP := pairPath_continuousOn hFm hk hN (hQ.path t ht)
  let S := fun (u:ℝ) (x:Phase d) => ψ (aAt a₀ Zf u x / b) • velScore (f (projIcc 0 (T:ℝ) T.2 u)) x
  have hR : Continuous (Function.uncurry S) :=
    regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb
  have he (u) (hu : u ∈ Icc (max (t-h) 0) t) (z) :
      S u z = ψ (aAt a₀ Zf u z / b) • velScore (f u) z := by
    have hp' : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 (hsub hu))
    simp only [S,hp']
  have hint := fun ζ vv => score_integrand_intervalIntegrable (ζ := ζ) (vv := vv) (h := h)
    hut hP (Kr_continuous hχ hK2.continuousOn hrp) hR he
  have hSl : ∀ u ∈ Icc (max (t-h) 0) t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (aAt a₀ Zf u z' / b) • velScore (f u) z' - ψ (aAt a₀ Zf u z / b) • velScore (f u) z‖ ≤
        max CL 0 * (aAt a₀ Zf u z + b)⁻¹ ^ 2 * ‖z' - z‖ := by
    intro u hu z z' hzz
    have h1 := (hCL b ⟨hb,hQ.hb1⟩ u (hsub hu) z z' hzz).1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _)) (norm_nonneg _))
  have hKind : ∀ y, ‖Kr K χ r y‖ ≤ A*r^(-alpha d e) * (closedBall (0 : Pos d) (2 * r)).indicator 1 y := by
    intro v
    by_cases hy : v ∈ closedBall (0 : Pos d) (2 * r)
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
      exact (hK r hrp hQ.hr1 v).1
    · rw [indicator_of_notMem hy, mul_zero, Kr_eq_zero_of_far hχ hrp v (by simpa using hy),norm_zero]
  have hh1 : h ≤ 1 := by linarith [hQ.hh1]
  have hsm : (L:ℝ)*h^2 ≤ 1 / 32 := by
    have hm := (le_div_iff₀ (show 0 < 32*((L:ℝ)+1) by positivity)).mp hsmall
    nlinarith [mul_le_mul_of_nonneg_left (show h^2 ≤ h by nlinarith) L.2]
  have hh' := scoreDeriv_enorm_le (hQ.path t ht) hF hk hN hut hth (by simpa using hsm)
    hh hh1 hb (by positivity : 0 ≤ A*r^(-alpha d e)) (le_max_right CL 0) hKind hSl hint (x,y)
  have heq := rem_is_unshifted hd3 hd hK2 hKb hr hw hsol hZ hN ht (hQ.path t ht)
  refine hh'.trans ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
  rw [heq _ u hu]
  simp only [aAt_flowAt hd hs hK2 hKb hr hw hsol hZ (hsub hu) ht]
  rw [← ENNReal.ofReal_mul (by positivity),mul_comm]
  apply le_of_eq
  congr 2
  ring

#print axioms score_D_hit
end KineticRiesz.Pro.MainC
