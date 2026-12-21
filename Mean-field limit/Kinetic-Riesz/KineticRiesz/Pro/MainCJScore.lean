module
public import KineticRiesz.Pro.MainCJWeight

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

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

theorem score_sigma {a g w : Phase d → ℝ} (hW : ∀ x, 0 < w x) (hn : ∀ x, 0 ≤ g x)
    (ha : IsLengthWitness w g a C)
    (hG : ∀ z, ‖fderiv ℝ g z‖ ≤ C * Real.sqrt (w z) * Real.sqrt (g z))
    (hσ : ∀ z, g z * sigmaOf a g z ^ 2 ≤ C * w z)
    (hb : 0 < b) (x z : Phase d) :
    g x * (‖fluct K g x z‖ * (1 + regSigma b a x)) ≤
      (C^2 + |C|) * (w x * ‖K (x.1-z.1) - vlasovForce K g x.1‖) := by
  have hW' := hW x
  rcases (hn x).eq_or_lt with he|hpos
  · rw [← he,zero_mul]; positivity
  have hax := (ha.2.2.1 x).2 hpos
  let σ := (a x)⁻¹
  let q := ‖fderiv ℝ g x‖ / g x
  let v := K (x.1-z.1) - vlasovForce K g x.1
  have hσ' : g x * σ ^ 2 ≤ |C| * w x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C) hW'.le)
    simpa [sigmaOf,hpos,σ] using hσ x
  have hq : q^2 * g x ≤ C^2 * w x := score_weight (norm_nonneg _) hpos.le hW'.le (hG x)
  have hq' : q * (1 + regSigma b a x) * g x ≤ (C^2 + |C|) * w x := by
    have h1 : 1 ≤ σ := one_le_inv₀ hax |>.mpr (ha.2.1 x).2
    have h2 : regSigma b a x ≤ σ := inv_anti₀ hax (by linarith)
    have h3 : q * (1 + regSigma b a x) ≤ q * (σ+σ) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (div_nonneg (norm_nonneg _) hpos.le)
    have h4 : q * (σ+σ) ≤ q^2 + σ^2 := by nlinarith [sq_nonneg (q-σ)]
    refine (mul_le_mul_of_nonneg_right (h3.trans h4) hpos.le).trans ?_
    rw [add_mul,add_mul, mul_comm (σ^2)]
    exact add_le_add hq hσ'
  have hfl : ‖fluct K g x z‖ ≤ q * ‖v‖ := by
    rw [fluct, norm_div, Real.norm_of_nonneg hpos.le]
    unfold q
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using
      (fderiv ℝ g x).le_opNorm ((0 : Pos d), v)
  have hσb : 0 ≤ 1 + regSigma b a x := by unfold regSigma; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfl hσb) hpos.le).trans ?_
  calc g x * (q * ‖v‖ * (1 + regSigma b a x)) =
      q * (1 + regSigma b a x) * g x * ‖v‖ := by ring
    _ ≤ (C^2 + |C|) * w x * ‖v‖ := mul_le_mul_of_nonneg_right hq' (norm_nonneg _)
    _ = _ := mul_assoc _ _ _

theorem score_sigma_total (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ b > 0, ∀ z : Phase d,
      ∫⁻ x, ‖fluct K (f t) x z‖ₑ * ENNReal.ofReal (1 + regSigma b (aAt a₀ Z t) x)
        ∂densMeas (f t) ≤ D := by
  obtain ⟨D,hD,hF⟩ := force_weight_reverse hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨C,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨ENNReal.ofReal (C^2 + |C|) * D, by finiteness,fun t ht b hb z => ?_⟩
  obtain ⟨_,ha,_,hg,hσ,_⟩ := hG t ht
  rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine le_trans ?_ (mul_le_mul_right (hF t ht z) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (hsol.nonneg t ht x),← ENNReal.ofReal_mul (show 0 ≤ shearWeight w t x from (hw.1 _).le),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (score_sigma (fun _ => hw.1 _) (hsol.nonneg t ht) ha hg hσ hb x z)

#print axioms score_sigma_total
end KineticRiesz.Pro.MainC
