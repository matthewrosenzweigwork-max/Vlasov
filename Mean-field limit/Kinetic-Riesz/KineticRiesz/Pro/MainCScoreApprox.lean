module
public import KineticRiesz.Pro.MainCScoreA
public import KineticRiesz.Pro.MainCScoreCut
public import KineticRiesz.Pro.MainCScoreFloor
public import KineticRiesz.Pro.MainCScoreOne
public import KineticRiesz.Pro.MainCScoreRate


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

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem speed_stat_bound {A x y : ℝ} (hA : 0 ≤ A) (hx : (N:ℝ) * x ≤ y)
    {v : ℝ≥0∞} (hv : v ≤ ENNReal.ofReal (A * x)) :
    (N:ℝ≥0∞) * (4 * v) ≤ ENNReal.ofReal (4 * A * y) := by
  refine (mul_le_mul_right (mul_le_mul_right hv _) _).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le_of_eq (show (N:ℝ) * (4 * (A*x)) = 4*A*((N:ℝ)*x) by ring)).trans
    (mul_le_mul_of_nonneg_left hx (by positivity)))

theorem score_approx (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ) (hβ : 0 ≤ beta e) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (N : ℕ), 2 ≤ N → ∀ r ∈ Ioc (0:ℝ) (1/2), (N:ℝ)^(-c₂) ≤ r →
    ∀ t ∈ Icc (0:ℝ) T, ∀ c : Bool,
      let G := pairG K χ ψ r (bb d e κ N r) (lam d e κ N r) c (f t) (aAt a₀ Z t)
      eLpNorm (fun P : Config d N => ustat (fluct (Kr K χ r) (f t)) P -
        ustat (scoreA K χ ψ e r f (aAt a₀ Z) T t) P -
        ustat (recenter (densMeas (f t)) G) P) 1 (prodLaw (f t) N) ≤
      ENNReal.ofReal (C * (N:ℝ)^(-δ)) := by
  obtain ⟨A,hA,hfl⟩ := score_floor hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow
  obtain ⟨B,hB,hsp⟩ := score_cut hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow
  obtain ⟨δ,hδ,hcost⟩ := score_rate hs hpow hβ
  refine ⟨4*A+4*B,δ,hδ,?_⟩
  intro N hN r hR hNr t ht c G
  obtain ⟨hl,hb,hb₀,hc,hf⟩ := hcost N hN r hR hNr
  let b₀ := r ^ beta e
  let b := bb d e κ N r
  let l := lam d e κ N r
  let G₀ := pairG K χ ψ r b₀ 1 false (f t) (aAt a₀ Z t)
  let G₁ := pairG K χ ψ r b 1 false (f t) (aAt a₀ Z t)
  let μ := densMeas (f t)
  let F := fun g => ustat (N := N) (recenter μ g)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hπ : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  have he : (fun P : Config d N => ustat (fluct (Kr K χ r) (f t)) P -
        ustat (scoreA K χ ψ e r f (aAt a₀ Z) T t) P - ustat (recenter μ G) P) =
      (F G₀ - F G₁) + (F G₁ - F G) := by
    have hU : ustat (N := N) (scoreA K χ ψ e r f (aAt a₀ Z) T t) =
        ustat (fluct (Kr K χ r) (f t)) - F G₀ := by
      unfold scoreA
      simp only [hπ]
      exact ustat_sub _ _
    rw [hU]
    funext P
    simp only [Pi.sub_apply,Pi.add_apply]
    change _ - F G P = _
    ring
  have hst {b l : ℝ} := pairG_bound_lip (b := b) (lam := l) hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hR.1
  obtain ⟨_,_,h₀⟩ := hst hb₀.1 hR.2 hb₀.2 (show (0:ℝ)<1 from one_pos) false
  obtain ⟨_,_,h₁⟩ := hst hb.1 hR.2 hb.2 (show (0:ℝ)<1 from one_pos) false
  obtain ⟨_,_,h₂⟩ := hst hb.1 hR.2 hb.2 hl.1 c
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [he,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
  · by_cases hbe : b = b₀
    · have heq : G₁ = G₀ := by unfold G₁ G₀; rw [hbe]
      simp [heq]
    refine (ustat_rec_one (μ := μ) hN (V := G₀) (W := G₁)
      (h₀ t ht).2.continuous.stronglyMeasurable (h₀ t ht).1
      (h₁ t ht).2.continuous.stronglyMeasurable (h₁ t ht).1).trans ?_
    have hx : (N:ℝ) * (r^rho d e * b^(3/2:ℝ)) ≤ (N:ℝ)^(-δ) := by
      rw [← mul_assoc]; exact hf hbe
    refine speed_stat_bound hA hx ?_
    rw [← mul_assoc]
    exact hfl r hR t ht b₀ hb₀ b hb (le_max_left _ _)
  · refine (ustat_rec_one (μ := μ) hN (V := G₁) (W := G)
      (h₁ t ht).2.continuous.stronglyMeasurable (h₁ t ht).1
      (h₂ t ht).2.continuous.stronglyMeasurable (h₂ t ht).1).trans ?_
    have hx : (N:ℝ) * (r^rho d e * l * l^(1/3:ℝ)) ≤ (N:ℝ)^(-δ) := by
      rw [← mul_assoc, ← mul_assoc]; exact hc
    refine speed_stat_bound hB hx ?_
    rw [← mul_assoc, ← mul_assoc]
    exact hsp r hR t ht b hb l hl (le_max_right _ _) c

#print axioms score_approx
end KineticRiesz.Pro.MainC
