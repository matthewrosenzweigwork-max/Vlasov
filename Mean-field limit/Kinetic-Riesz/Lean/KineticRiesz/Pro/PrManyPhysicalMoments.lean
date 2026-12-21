module
public import KineticRiesz.Pro.PrManyTrimBias
public import KineticRiesz.Pro.ThMainIID
public import KineticRiesz.Impl.LaneF.RestorePotential

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Metric
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal

variable {d : ℕ}

def cappedPairMoment (s p D : ℝ) (z : Pos d) : ℝ :=
  if ‖z‖ ≤ D then |rieszPotential s z|^p else 0

theorem cappedPairMoment_measurable (s p D : ℝ) :
    Measurable (cappedPairMoment (d := d) s p D) := by
  unfold cappedPairMoment
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    ((restore_measurable_rieszPotential s).abs.pow_const p) measurable_const

/-- A fixed physical moment strictly above one. For the logarithm we use
|log r| ≤ r⁻¹ near zero. It suffices that p<d in that case; the same choice works for
all Riesz orders s<d−1. No boundedness assumption on the physical potential. -/
theorem cappedPairMoment_ball (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d:ℝ)-1) (D : ℝ) :
    let p := 1+(2+s)⁻¹
    (∫⁻ z in ball (0 : Pos d) 1, ENNReal.ofReal (cappedPairMoment s p D z)) ≠ ⊤ := by
  let p := 1+(2+s)⁻¹
  change (∫⁻ z in ball (0 : Pos d) 1, ENNReal.ofReal (cappedPairMoment s p D z)) ≠ ⊤
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  rcases hs0.eq_or_lt with h | h
  · subst s
    have hpd : p < d := by norm_num [p]; linarith
    refine restore_ball_ne_top_of_bound hd (cappedPairMoment_measurable 0 p D) (C := 1) hpd ?_
    intro z hz hz1
    unfold cappedPairMoment
    split_ifs
    · rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),rieszPotential,if_pos rfl,abs_neg,one_mul]
      refine (Real.rpow_le_rpow (abs_nonneg _) (restore_abs_log_le_inv (norm_pos_iff.2 hz) hz1.le)
        hp0).trans_eq ?_
      rw [← Real.rpow_mul (norm_nonneg _)]
      ring_nf
    · simp [Real.rpow_nonneg (norm_nonneg z)]
  · have hsp : s*p < d := by
      have h' : s / (2+s) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      unfold p
      linarith only [show s*(1+(2+s)⁻¹) = s+s/(2+s) by ring, h',hsd]
    refine restore_ball_ne_top_of_bound hd (cappedPairMoment_measurable s p D)
      (C := s⁻¹^p) hsp ?_
    intro z hz hz1
    unfold cappedPairMoment
    split_ifs
    · rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      have hW : rieszPotential s z = s⁻¹*‖z‖^(-s) := by
        rw [rieszPotential,if_neg h.ne',div_eq_mul_inv,mul_comm]
      rw [hW, abs_of_nonneg (by positivity),Real.mul_rpow (inv_nonneg.2 h.le)
        (Real.rpow_nonneg (norm_nonneg _) _), ←Real.rpow_mul (norm_nonneg _)]
      ring_nf <;> exact le_rfl
    · rw [abs_zero]
      positivity

theorem cappedPairMoment_far {s p D : ℝ} (hs0 : 0 ≤ s) (hp : 0 ≤ p)
    (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Pos d, 1 ≤ ‖z‖ → cappedPairMoment s p D z ≤ C := by
  rcases hs0.eq_or_lt with hh | hh
  · subst s
    refine ⟨(Real.log D)^p,Real.rpow_nonneg (Real.log_nonneg hD) _,?_⟩
    intro z hz
    unfold cappedPairMoment
    split_ifs with h
    · rw [rieszPotential,if_pos rfl,abs_neg,abs_of_nonneg (Real.log_nonneg hz)]
      exact Real.rpow_le_rpow (Real.log_nonneg hz)
        (Real.log_le_log (zero_lt_one.trans_le hz) h) hp
    · exact Real.rpow_nonneg (Real.log_nonneg hD) _
  · refine ⟨(s⁻¹)^p,Real.rpow_nonneg (inv_nonneg.2 hh.le) _,?_⟩
    intro z hz
    unfold cappedPairMoment
    split_ifs
    · rw [rieszPotential,if_neg hh.ne',abs_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hp
      have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) hz
        (neg_nonpos.2 hh.le)
      rw [Real.one_rpow] at h
      rw [← one_div]
      exact (div_le_div_iff_of_pos_right hh).2 h
    · exact Real.rpow_nonneg (inv_nonneg.2 hh.le) _

/-- The sole moment required for the actual inter-grid physical tails. The
domination of the perturbed pair by μ⊗μ is handled separately. -/
theorem physical_pair_moment (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    {μ : Phase d → ℝ} (hμ : IsProbDensity μ) (hc : Continuous μ) (hcc : HasCompactSupport μ) :
    let p := 1+(2+s)⁻¹
    (∫⁻ z : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (z.1.1-z.2.1)|^p)
      ∂((densMeas μ).prod (densMeas μ))) ≠ ⊤ := by
  let p := 1+(2+s)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let P := densMeas μ
  have hP : IsProbabilityMeasure P := restore_densMeas_isProb hμ
  obtain ⟨M,hM,hρ⟩ := spatialDensityL_bdd_of_cc hc hcc
  obtain ⟨R,hR'⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Phase d)).1
    hcc.isCompact.isBounded
  let D := max 1 (2*R)
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨C,hC,hfar⟩ := cappedPairMoment_far hs0 hp hD
  have hdom : ENNReal.ofReal 1 • P ≤ densMeas μ := by simp [P]
  have h := restore_pair_pos hμ hM (ae_of_all _ hρ) (cappedPairMoment_measurable s p D) hfar (γ := 1) P hdom
  simp only [ENNReal.ofReal_one,one_mul] at h
  have hfin :
      M * (∫⁻ z in ball (0 : Pos d) 1, ENNReal.ofReal (cappedPairMoment s p D z)) +
        ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hM (cappedPairMoment_ball hd hs0 hsd D),ENNReal.ofReal_ne_top⟩
  change (∫⁻ z : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (z.1.1-z.2.1)|^p)
      ∂(P.prod P)) ≠ ⊤
  have hPa : ∀ᵐ z ∂P, z ∈ tsupport μ := by
    unfold P densMeas
    rw [ae_withDensity_iff hc.measurable.ennreal_ofReal]
    exact ae_of_all _ fun z hz => not_not.mp fun hzs => hz (by
      rw [image_eq_zero_of_notMem_tsupport hzs,ENNReal.ofReal_zero])
  have hpair : ∀ᵐ z : Phase d × Phase d ∂(P.prod P), ‖z.1.1-z.2.1‖ ≤ D := by
    have ht : MeasurableSet (tsupport μ) := hcc.isCompact.isClosed.measurableSet
    have hx : ∀ᵐ z : Phase d × Phase d ∂(P.prod P), z.1 ∈ tsupport μ :=
      (Measure.ae_prod_iff_ae_ae (ht.preimage measurable_fst)).2
        (hPa.mono fun _ h => ae_of_all _ fun _ => h)
    have hy : ∀ᵐ z : Phase d × Phase d ∂(P.prod P), z.2 ∈ tsupport μ :=
      (Measure.ae_prod_iff_ae_ae (ht.preimage measurable_snd)).2
        (ae_of_all _ fun _ => hPa)
    filter_upwards [hx,hy] with z hz1 hz2
    have h1 : ‖z.1‖ ≤ R := by simpa [Metric.mem_closedBall] using hR' hz1
    have h2 : ‖z.2‖ ≤ R := by simpa [Metric.mem_closedBall] using hR' hz2
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add ((norm_fst_le _).trans h1) ((norm_fst_le _).trans h2)).trans
      (by dsimp [D]; linarith [le_max_right (1:ℝ) (2*R)])
  have heq : ∀ᵐ z : Phase d × Phase d ∂(P.prod P),
      ENNReal.ofReal (|rieszPotential s (z.1.1-z.2.1)|^p) =
      ENNReal.ofReal (cappedPairMoment s p D (z.1.1-z.2.1)) :=
    hpair.mono (fun z hz => by rw [cappedPairMoment,if_pos hz])
  rw [lintegral_congr_ae heq]
  exact ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hfin))

end KineticRiesz.Pro.PrMany
