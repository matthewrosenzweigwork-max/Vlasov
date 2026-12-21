module
public import KineticRiesz.Pro.MainCJActual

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

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {G : ℕ → E → E → ℝ} {G' : E → E → ℝ}

theorem weakJ_limit (hF : Measurable (Function.uncurry (fluct K (f t))))
    [IsProbabilityMeasure (densMeas (f t))]
    {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hscore : ∀ z, ∫⁻ x, ‖fluct K (f t) x z‖ₑ ∂densMeas (f t) ≤ D)
    {V : ℕ → ℝ × Phase d × Phase d → ℝ}
    (hm : ∀ᶠ n in atTop, Measurable (fun p => V n (t,p)) ∧ ∀ p, |V n (t,p)| ≤ C)
    (hl : ∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)),
      Tendsto (fun n => V n (t,p)) atTop (𝓝 (U (t,p)))) :
    let J := fun n => weakJ K f (V n) t
    let J' := weakJ K f U t
    (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ p : Phase d × Phase d, |J n p.1 p.2| ≤ C') ∧
    (∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)),
      Tendsto (fun n => J n p.1 p.2) atTop (𝓝 (J' p.1 p.2))) := by
  intro J J'
  let F := fun z x => fluct K (f t) x z
  let g := fun n y z x => F z x * symPair (V n) t x y
  let B := fun z x => ‖F z x‖ * (C+C)
  have hC : 0 ≤ C := by
    obtain ⟨_,_,h⟩ := hm.exists
    exact (abs_nonneg _).trans (h 0)
  have hFm (z) : Measurable (F z) := hF.comp measurable_prodMk_right
  have hFi (z) : Integrable (F z) (densMeas (f t)) :=
    ⟨(hFm z).aestronglyMeasurable,(hscore z).trans_lt hD.lt_top⟩
  have hgb : ∀ᶠ n in atTop, ∀ y z x, ‖g n y z x‖ ≤ B z x := by
    filter_upwards [hm] with n hn
    intro y z x
    unfold g B
    rw [norm_mul,Real.norm_eq_abs (symPair _ _ _ _)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (hn.2 _) (hn.2 _))) (norm_nonneg _)
  constructor
  · refine ⟨D.toReal * (C+C),?_⟩
    filter_upwards [hgb] with n hn
    rintro ⟨y,z⟩
    change |-(∫ x, g n y z x ∂densMeas (f t))| ≤ _
    rw [abs_neg,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := (hFi z).norm.mul_const (C+C)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
      (Eventually.of_forall (hn y z))).trans ?_
    rw [integral_mul_const,integral_norm_eq_lintegral_enorm (hFm z).aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hD (hscore z)) (by positivity)
  · have hls := (Measure.measurePreserving_swap (μ := densMeas (f t))
      (ν := densMeas (f t))).quasiMeasurePreserving.ae hl
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hl),
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hls)] with p hy hy'
    refine Tendsto.neg (tendsto_integral_filter_of_dominated_convergence (B p.2) (F :=
      fun n => g n p.1 p.2) ?_ ?_ ((hFi p.2).norm.mul_const (C+C)) ?_)
    · filter_upwards [hm] with n hn
      have hm1 : Measurable (fun x => V n (t,x,p.1)) := hn.1.comp measurable_prodMk_right
      have hm2 : Measurable (fun x => V n (t,p.1,x)) := hn.1.comp measurable_prodMk_left
      exact ((hFm p.2).mul (hm1.add hm2)).aestronglyMeasurable
    · exact hgb.mono fun n hn => Eventually.of_forall (hn _ _)
    · filter_upwards [hy,hy'] with x hx hx'
      exact (hx'.add hx).const_mul _

#print axioms weakJ_limit
end KineticRiesz.Pro.MainC
