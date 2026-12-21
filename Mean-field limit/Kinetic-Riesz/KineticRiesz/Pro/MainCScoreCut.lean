module
public import KineticRiesz.Pro.MainCScoreVelocity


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

theorem speed_cost {l b σ : ℝ} (hd : 2 ≤ d) (hl : l ∈ Ioc (0:ℝ) 1)
    (hb : l ^ (2/3:ℝ) ≤ b) (hσ : 0 < σ) (hs : σ ≤ b⁻¹) :
    (l*σ)^d ≤ l^(1/3:ℝ) * (l*σ) := by
  have hl0 := hl.1
  have hδ : l * σ ≤ l ^ (1/3:ℝ) := by
    calc l * σ ≤ l * (l ^ (2/3:ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (hs.trans (inv_anti₀ (Real.rpow_pos_of_pos hl0 _) hb)) hl0.le
      _ = _ := by
        rw [← Real.rpow_neg hl0.le,show (1/3:ℝ) = 1 + -(2/3) by norm_num, Real.rpow_add hl0,Real.rpow_one]
  have hδ1 := hδ.trans (Real.rpow_le_one hl0.le hl.2 (by norm_num))
  refine (pow_le_pow_of_le_one (mul_pos hl0 hσ).le hδ1 hd).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right hδ (by positivity)

theorem speed_point {a g : Phase d → ℝ} (hχ : IsRadialCutoff χ) (K : Pos d → Pos d)
    (ψ : ℝ → ℝ) (r b l : ℝ) (c : Bool) (z y : Phase d) :
    ‖pairG K χ ψ r b 1 false g a z y - pairG K χ ψ r b l c g a z y‖ₑ ≤
    ENNReal.ofReal ‖regScore ψ b a g z‖ * (‖Kr K χ r (z.1-y.1)‖ₑ *
      ENNReal.ofReal (χ ((l * regSigma b a z)⁻¹ • (z.2-y.2)))) := by
  cases c
  · simp [pairG]
  · simp only [pairG,Bool.false_eq_true,ite_false,ite_true,mul_one,regSigma,regScore,
      mul_sub,sub_sub_cancel]
    rw [← ofReal_norm, ← ofReal_norm,norm_mul,Real.norm_of_nonneg
      (radialCutoff_mem_Icc hχ _).1, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc, mul_comm ‖ψ _ • _‖]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _)
      (radialCutoff_mem_Icc hχ _).1)

theorem score_cut (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (_hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ l ∈ Ioc (0:ℝ) 1, l ^ (2/3:ℝ) ≤ b → ∀ c : Bool,
      let G := fun L c' => pairG K χ ψ r b L c' (f t) (aAt a₀ Z t)
      ∫⁻ p, ‖G 1 false p.1 p.2 - G l c p.1 p.2‖ₑ ∂(densMeas (f t)).prod (densMeas (f t)) ≤
        ENNReal.ofReal (C * r^(rho d e) * l * l^(1/3:ℝ)) := by
  obtain ⟨A,hA,hK⟩ := kr_avg_vel hd hK2 hs hKb hw hsol hχ hpow.hα
  obtain ⟨D,hD⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨_,M,_,hM,hF⟩ := score_facts hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨(1+M) * (max D 0 * A), by positivity, ?_⟩
  intro r hR t ht b hb l hl hlb c G
  have hr₀ := hR.1
  have hl₀ := hl.1
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg (v : ℝ) (hv : 0 < v) (c' : Bool) : Measurable (Function.uncurry (G v c')) := by
    obtain ⟨B,L,h⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
      hR.1 hb.1 hR.2 hb.2 hv c'
    exact (h t ht).2.continuous.measurable
  obtain ⟨_,ha,hf⟩ := hF t ht
  have hσ := (hf b hb 2 le_rfl).2
  have hmv : Measurable (fun p : Phase d × Phase d => G 1 false p.1 p.2 - G l c p.1 p.2) :=
    (hg 1 one_pos false).sub (hg l hl₀ c)
  rw [lintegral_prod _ hmv.enorm.aemeasurable,
      mul_assoc (1+M) _ (r^_),mul_assoc (1+M) _ l,mul_assoc (1+M), ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_left hσ _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  let S := regSigma b (aAt a₀ Z t) z
  have hS : 0 < S := ScoreBounds.regSigma_pos ha hb.1 z
  have hSb : S ≤ b⁻¹ := inv_anti₀ hb.1 (le_add_of_nonneg_left (ha z))
  refine (lintegral_mono (speed_point (a := aAt a₀ Z t) (g := f t) hχ K ψ r b l c z)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hs' : ‖regScore ψ b (aAt a₀ Z t) (f t) z‖ ≤ max D 0 * S :=
    ((hD b hb t ht).2.1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS.le)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hs') (hK r hR t ht z.1 z.2 (l*S)
    (mul_pos hl₀ hS))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  change _ ≤ S^2 * _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (speed_cost hd hl hlb hS hSb) (by positivity : 0 ≤ A * r ^ rho d e))
    (by positivity : 0 ≤ max D 0 * S)).trans ?_
  exact le_of_eq (by ring)

#print axioms score_cut
end KineticRiesz.Pro.MainC
