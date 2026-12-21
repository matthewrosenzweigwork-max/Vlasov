module
public import KineticRiesz.Pro.MainCCharacteristic
public import KineticRiesz.Pro.MainCProj

/-! Joint Lipschitz regularity of the unprojected primitive after
pullback to the initial measure. -/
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

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}

open KineticRiesz.Impl.LaneC.PairFlow

theorem pull_pairB_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b)
    (hN : 2 ≤ N) (hR : 0 < R) (hR1 : R ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hr1 : r ≤ 1/2) (hb1 : b ≤ 1) (hlam : 0 < lam) (cut : Bool)
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v)) :
    ∃ C : ℝ, PairBound T (along Φ (B K χ ψ f (aAt a₀ Z) r b lam h cut Q)) C := by
  obtain ⟨L, _, hL, _⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨CR, _, hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  let LR := (CR * R ^ (-(2+s))).toNNReal
  have hkr : LipschitzWith LR (KR K χ R) := hKR R hR hR1
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb lam cut
  obtain ⟨M,LG,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb
    hr1 hb1 hlam cut
  let E := ‖((N:ℝ)-1)⁻¹‖ * (CK * R ^ (-(1+s)))
  have hCK := kernelBounds_nonneg hd hKb
  have hE : 0 ≤ E := by unfold E; positivity
  have he (y : Pos d) : ‖((N:ℝ)-1)⁻¹ • KR K χ R y‖ ≤ E := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_KR_le hd hs hKb hχ hR hR1 y) (norm_nonneg _)
  let cp := Real.exp ((max 1 L : ℝ≥0) * (T:ℝ))
  have hcp : 0 < cp := Real.exp_pos _
  have hlip := pairLip_nonneg L LR LG hh
  refine ⟨_, pairBound_of_ordered (A := (M:ℝ) * h) (L := pairLip L LR LG h * cp)
    (D := 2 * (M:ℝ) + pairLip L LR LG h * (E * Real.exp (max 1 (L:ℝ) * T)))
    (by positivity) (by positivity) (by positivity) ?_ ?_ ?_⟩
  · intro t ht z
    exact (pairBA_bound hh ht (fun u hu => (hGL u hu).1) Q (Φ t z.1, Φ t z.2)).1
  · intro t ht v hv z
    have hlt : max (t-2*h) 0 ≤ t := max_le (by linarith) ht.1
    obtain ⟨P,hP,_⟩ := pairPath_existsUnique hd hs hK2 hKb hr hw hsol hχ hN hR hR1
      (le_max_right _ _) hlt ht.2 (by linarith [le_max_left (t-2*h) 0])
    exact pairB_characteristic_le hN hh ht hL hkr hG hQ hGL hP hsol hE he hv z.1 z.2
  · intro t ht z y
    have hΦ (p q : Phase d) : dist (Φ t p) (Φ t q) ≤ cp * dist p q := by
      rw [mul_comm]
      refine (KineticRiesz.LaneA.charFlow_dist_le hL hsol.flow_zero hsol.flow_ode p q ht).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg _))) dist_nonneg
    refine (pairB_phase_lip hN hh ht hL hkr hG hQ hGL (Φ t z.1, Φ t z.2)
      (Φ t y.1, Φ t y.2)).trans ?_
    rw [← dist_eq_norm, mul_assoc, Prod.dist_eq, Prod.dist_eq (x := z) (y := y), mul_max_of_nonneg _ _ hcp.le]
    exact mul_le_mul_of_nonneg_left (max_le_max (hΦ _ _) (hΦ _ _)) hlip

#print axioms pull_pairB_bound
end KineticRiesz.Pro.MainC
