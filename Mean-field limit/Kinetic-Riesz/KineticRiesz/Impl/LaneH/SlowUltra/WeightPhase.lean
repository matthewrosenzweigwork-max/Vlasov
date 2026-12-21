module
public import KineticRiesz.Impl.LaneH.SlowUltra.WeightLog
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveRadial
public import KineticRiesz.Frozen.Shared.phaseEuclidEquiv
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open KineticRiesz MeasureTheory Set
open scoped ContDiff
variable {d : ℕ}

def phaseFlat (d : ℕ) : Phase d ≃L[ℝ] Pos (d+d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.trans
    (phaseEuclidEquiv d).toContinuousLinearEquiv

def phaseWeight (d : ℕ) : Phase d → ℝ := radialWeight ∘ phaseFlat d

theorem phaseWeight_pos (z : Phase d) : 0 < phaseWeight d z := Real.exp_pos _

theorem phaseWeight_smooth : ContDiff ℝ ∞ (phaseWeight d) :=
  radialWeight_smooth.comp (phaseFlat d).contDiff

theorem norm_iterated_fderiv_comp_linear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : F → G} (hp : ContDiff ℝ ∞ p) (L : E →L[ℝ] F) (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (p ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ n p (L z)‖ * ‖L‖^n := by
  rw [L.iteratedFDeriv_comp_right hp z (by simp)]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n p (L z)).norm_compContinuousLinearMap_le (fun _ => L)

theorem phaseWeight_isAdmissible : IsAdmissibleWeight (phaseWeight d) := by
  have hw := phaseWeight_smooth (d := d)
  have hpos := phaseWeight_pos (d := d)
  refine ⟨hpos,hw.of_le (by simp),?_,?_⟩
  · let L := (phaseFlat d).toContinuousLinearMap
    refine ⟨‖L‖+3*‖L‖^2,fun z => ?_⟩
    obtain ⟨h1,h2⟩ := radialWeight_differential (L z)
    have h2' : ‖iteratedFDeriv ℝ 2 radialWeight (L z)‖ ≤ 3 * radialWeight (L z) := by
      rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
      exact h2
    have hL1 := norm_iterated_fderiv_comp_linear radialWeight_smooth L 1 z
    rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_one,pow_one] at hL1
    have hL2 := norm_iterated_fderiv_comp_linear radialWeight_smooth L 2 z
    change ‖fderiv ℝ (radialWeight ∘ L) z‖ + ‖iteratedFDeriv ℝ 2 (radialWeight ∘ L) z‖ ≤
      (‖L‖+3*‖L‖^2)*radialWeight (L z)
    exact (add_le_add (hL1.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
      (hL2.trans (mul_le_mul_of_nonneg_right h2' (sq_nonneg _)))).trans_eq (by ring)
  · obtain ⟨F,hF⟩ := positiveRadial_raw_schwartz (d := d+d)
    let V := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (phaseFlat d) F
    have hV : ⇑V = phaseWeight d := by
      funext z
      exact congrFun hF ((phaseFlat d) z)
    rw [← hV]
    have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
    have hInt := (V.integrable (μ := volume)).add (V.integrable_pow_mul volume 2)
    refine hInt.mono' ((continuous_const.add (continuous_snd.norm.pow 2)).mul
      V.continuous).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hv : 0 ≤ V z := by rw [congrFun hV z]; exact (hpos z).le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hv)]
    have hb : ‖z.2‖^2 ≤ ‖z‖^2 := by gcongr; exact norm_snd_le _
    change (1+‖z.2‖^2)*V z ≤ V z + ‖z‖^2*‖V z‖
    rw [Real.norm_of_nonneg hv]
    nlinarith [mul_le_mul_of_nonneg_right hb hv]

end KineticRiesz.Impl.LaneH.SlowUltra
