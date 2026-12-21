module
public import KineticRiesz.Pro.MainCEqualProject
public import KineticRiesz.Pro.MainCScoreScale

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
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


/- A shorter estimate for the signed partner mean in lines 1576–1586.
The squared regularized force costs only R^{−(1+s)} after averaging a
single endpoint, using one supremum and one integrable force factor. -/
def scoreForce (K : Pos d → Pos d) (g : Phase d → ℝ) (x y : Phase d) :=
  inner ℝ (K (x.1 - y.1)) (velScore g x)

theorem scoreForce_meas {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g) (hk : Measurable K) :
    Measurable (Function.uncurry (scoreForce K g)) :=
  (hk.comp ((measurable_fst.comp measurable_fst).sub
    (measurable_fst.comp measurable_snd))).inner ((score_meas hg).comp measurable_fst)

theorem scoreForce_norm_le {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hk : Measurable K) [IsProbabilityMeasure (densMeas g)]
    {A D x : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 < r)
    (hK : ∀ z : Pos d, ∫⁻ y, ‖K (z-y.1)‖ₑ ^ 2 ∂densMeas g ≤ ENNReal.ofReal (A * r^(-2*e)))
    (hσ : ∫⁻ z, ENNReal.ofReal (‖velScore g z‖ ^ 2) ∂densMeas g ≤ ENNReal.ofReal (D * r^x)) :
    eLpNorm (Function.uncurry (scoreForce K g)) 2 ((densMeas g).prod (densMeas g)) ≤
      ENNReal.ofReal (Real.sqrt (D*A) * r^(x/2 - e)) := by
  let V := fun p : Phase d × Phase d => inner ℝ (K (p.1.1-p.2.1)) (velScore g p.1)
  have hm : Measurable V := (hk.comp ((measurable_fst.comp measurable_fst).sub
    (measurable_fst.comp measurable_snd))).inner ((score_meas hg).comp measurable_fst)
  change eLpNorm V 2 _ ≤ _
  refine ennreal_le_of_sq_le_sq ?_
  rw [← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hm.aestronglyMeasurable,
    lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable,
    ← ENNReal.ofReal_pow (by positivity), mul_pow,Real.sq_sqrt (by positivity)]
  have he : D * A * (r ^ (x / 2 - e)) ^ 2 = D * r ^ x * (A * r ^ (-2*e)) := by
    rw [mul_mul_mul_comm D (r^x), ← Real.rpow_add hr, ← Real.rpow_mul_natCast hr.le]
    congr 2 <;> push_cast <;> ring
  rw [he, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_left hσ _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  refine le_trans ?_ (mul_le_mul_right (hK z.1) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  simp only [V]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),mul_comm,
    ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _)


theorem KR_score (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) :
    ∃ B ≥ (0:ℝ), ∀ R ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T,
      eLpNorm (Function.uncurry (scoreForce (KR K χ R) (f t))) 2
        ((densMeas (f t)).prod (densMeas (f t))) ≤
          ENNReal.ofReal (B * R ^ (-((1+s)/2))) := by
  have hsd := s_lt_of_eqRange hr
  obtain ⟨_,F,_,hF⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  obtain ⟨L,hL,hM₁⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ (p:=1) le_rfl
    (by linarith)
  obtain ⟨_,_,hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hCK := kernelBounds_nonneg hd hKb
  let A := CK * (L + F)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨C, _, hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨M, hM0, hM⟩ := shearWeight_mass_le hw
  set D := 1 + C^2 * M
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.sqrt (D*A),Real.sqrt_nonneg _,?_⟩
  intro R hR t ht
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) hμ
  have hm := score_moment hg hgp hw (hG t ht).2.2.2.1 (hM t)
  have hu : ∫⁻ z, ENNReal.ofReal (‖velScore (f t) z‖ ^ 2) ∂densMeas (f t) ≤
      ENNReal.ofReal (D * R^(0:ℝ)) := by
    rw [Real.rpow_zero,mul_one,ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one,ENNReal.ofReal_mul (sq_nonneg _)]
    exact le_trans (lintegral_mono fun z => le_add_left
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (score_le hg (hsol.nonneg t ht) z) _))) hm
  have hK₁ (x : Pos d) : ∫⁻ y, ‖K (x-y.1)‖ₑ ∂densMeas (f t) ≤ ENNReal.ofReal (L+F) := by
    refine (lintegral_mono fun (y : Phase d) =>
      (show ‖K (x-y.1)‖ₑ ≤ ‖K (x-y.1)-vlasovForce K (f t) x‖ₑ +
        ‖vlasovForce K (f t) x‖ₑ by
          simpa only [sub_add_cancel] using
            (enorm_add_le (K (x-y.1)-vlasovForce K (f t) x) (vlasovForce K (f t) x)))).trans ?_
    have hM := hM₁ t ht x
    simp only [ENNReal.rpow_one] at hM
    rw [lintegral_add_right _ measurable_const, lintegral_const,measure_univ,mul_one,
      ENNReal.ofReal_add hL (show 0 ≤ (F:ℝ) by positivity),← ofReal_norm]
    exact add_le_add hM (ENNReal.ofReal_le_ofReal (hF t ht x))
  have hK₂ (x : Pos d) : ∫⁻ y, ‖KR K χ R (x-y.1)‖ₑ ^ 2 ∂densMeas (f t) ≤
      ENNReal.ofReal (A * R^(-2*((1+s)/2))) := by
    have hR0 := hR.1
    unfold A
    rw [show -2*((1+s)/2) = -(1+s) by ring, mul_right_comm,
      ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right (hK₁ x) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    have he : ‖KR K χ R (x-y.1)‖ ≤ ‖K (x-y.1)‖ := by
      rw [KR]
      split
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg
          (sub_nonneg.mpr (radialCutoff_mem_Icc hχ _).2)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (sub_le_self _ (radialCutoff_mem_Icc hχ _).1)
      · exact norm_zero.trans_le (norm_nonneg _)
    rw [sq,← ofReal_norm,← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (norm_KR_le hd hs hKb hχ hR.1 hR.2 _))
      (ENNReal.ofReal_le_ofReal he)
  have h := scoreForce_norm_le hg (hKR R hR.1 hR.2).continuous.measurable hA hD hR.1 hK₂ hu
  rw [zero_div,zero_sub] at h
  exact h

#print axioms KR_score
end KineticRiesz.Pro.MainC.Equal
