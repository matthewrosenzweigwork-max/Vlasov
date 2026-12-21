module
public import KineticRiesz.Pro.MainCWindowRows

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

theorem weakJ_meas (hF : Measurable (Function.uncurry (fluct K (f t))))
    (hU : Measurable (fun p => U (t,p))) [IsProbabilityMeasure (densMeas (f t))] :
    Measurable (Function.uncurry (weakJ K f U t)) := by
  let F := fun x (p : Phase d × Phase d) => fluct K (f t) x p.2 * symPair U t x p.1
  have h : Measurable (Function.uncurry F) :=
    (hF.comp (measurable_fst.prodMk measurable_snd.snd)).mul
      ((hU.comp (measurable_fst.prodMk measurable_snd.fst)).add
        (hU.comp (measurable_snd.fst.prodMk measurable_fst)))
  exact (h.stronglyMeasurable.integral_prod_left (μ := densMeas (f t))).measurable.neg

theorem weakJ_row {D E : ℝ≥0∞} (hE : E ≠ ⊤)
    (hF : Measurable (Function.uncurry (fluct K (f t))))
    (hU : Measurable (fun p => U (t,p))) [IsProbabilityMeasure (densMeas (f t))]
    {a' : Phase d → ℝ} (ha : Measurable a')
    (hrow : ∀ x, eLpNorm (fun y => U (t,x,y)) 2 (densMeas (f t)) +
      eLpNorm (fun y => U (t,y,x)) 2 (densMeas (f t)) ≤
        ENNReal.ofReal (1 + regSigma b a' x) * E)
    (z : Phase d) (hD : ∫⁻ x, ‖fluct K (f t) x z‖ₑ * ENNReal.ofReal (1 + regSigma b a' x)
        ∂densMeas (f t) ≤ D) :
    eLpNorm (fun y => weakJ K f U t y z) 2 (densMeas (f t)) ≤ D * E := by
  let F := fun x y => fluct K (f t) x z * symPair U t x y
  let μ := densMeas (f t)
  let M := fun x => ‖fluct K (f t) x z‖ₑ * ENNReal.ofReal (1+regSigma b a' x)
  have hMm : Measurable M := (hF.comp measurable_prodMk_right).enorm.mul
    (measurable_const.add (ha.add measurable_const).inv).ennreal_ofReal
  have hm : Measurable (Function.uncurry F) :=
    (hF.comp (measurable_fst.prodMk measurable_const)).mul (hU.add (hU.comp measurable_swap))
  have h (x) : eLpNorm (F x) 2 μ ≤ M x * E := by
    change eLpNorm (fluct K (f t) x z • symPair U t x) 2 μ ≤ _
    rw [eLpNorm_const_smul]
    unfold M
    rw [mul_assoc]
    exact mul_le_mul_right ((eLpNorm_add_le (by norm_num)).trans (hrow x)) _
  change eLpNorm (-(fun y => ∫ x, F x y ∂μ)) 2 μ ≤ _
  rw [eLpNorm_neg]
  refine (minkowski_two (ν := μ) hm (hMm.mul measurable_const) h).trans ?_
  simp only [Pi.mul_apply]
  rw [lintegral_mul_const' _ _ hE]
  exact mul_le_mul_left hD _


theorem square_of_rows {D : ℝ≥0∞} {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {V : E → E → ℝ}
    (hm : Measurable (Function.uncurry V))
    (h : ∀ z, eLpNorm (fun y => V y z) 2 μ ≤ D) :
    eLpNorm (Function.uncurry V) 2 (μ.prod μ) ≤ D := by
  refine ennreal_le_of_sq_le_sq ?_
  rw [← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hm.aestronglyMeasurable,
    lintegral_prod_symm _ (hm.enorm.pow_const 2).aemeasurable]
  refine le_trans (lintegral_mono (g := fun _ : E => D^2) fun z => ?_) ?_
  · have h' := pow_le_pow_left' (h z) 2
    have hz : Measurable (fun y => V y z) := hm.comp measurable_prodMk_right
    rw [← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hz.aestronglyMeasurable] at h'
    exact h'
  · rw [lintegral_const,measure_univ,mul_one]

#print axioms weakJ_row
#print axioms square_of_rows
end KineticRiesz.Pro.MainC
