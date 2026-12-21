module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughLog
public import KineticRiesz.Impl.LaneE.X5cMu
public import KineticRiesz.Impl.LaneF.RestoreEnergy
public import KineticRiesz.Impl.LaneF.RestorePotential
public import KineticRiesz.LaneG.FailurePotential

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneE.X5d KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Re-express the actual two-labelled density integral using the product
measure of the same phase law. No density changes at a diagonal. -/
theorem potential_prod_real {s : ℝ} (hs : 0 < s) {f : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hfm : Measurable f) :
    (∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f q.1 * f q.2)) =
      (∫⁻ q : Phase d × Phase d, ENNReal.ofReal (rieszPotential s (q.1.1 - q.2.1))
        ∂((densMeas f).prod (densMeas f))).toReal := by
  have hV := restore_measurable_rieszPotential (d := d) s
  have hVm : Measurable (fun q : Phase d × Phase d => rieszPotential s (q.1.1 - q.2.1)) :=
    hV.comp (by fun_prop)
  have hV0 (q : Phase d × Phase d) : 0 ≤ rieszPotential s (q.1.1 - q.2.1) := by
    have h := restore_rieszPotential_neg_pos (d := d) hs q.1 q.2
    exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.1 (le_antisymm (by simpa only [add_zero] using h) bot_le))
  have hGm := hVm.mul (hfm.comp measurable_fst |>.mul (hfm.comp measurable_snd))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun q => mul_nonneg (hV0 q) (mul_nonneg (hf0 _) (hf0 _))))
    hGm.aestronglyMeasurable]
  unfold densMeas
  rw [prod_withDensity hfm.ennreal_ofReal hfm.ennreal_ofReal]
  have hm : Measurable (fun z : Phase d × Phase d => ENNReal.ofReal (f z.1) * ENNReal.ofReal (f z.2)) :=
    (hfm.comp measurable_fst).ennreal_ofReal.mul (hfm.comp measurable_snd).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hVm.ennreal_ofReal, ← Measure.volume_eq_prod]
  congr 1
  refine lintegral_congr fun q => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hV0 q), ENNReal.ofReal_mul (hf0 q.1), mul_comm
    (ENNReal.ofReal (rieszPotential s (q.1.1 - q.2.1)))]

/-- One common slab bound and one common energy bound for every normalized
minorant dominated by twice the original nonnegative representative. -/
theorem uniform_energy_of_minorants {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {g : Phase d → ℝ} (hp : IsProbDensity g) (hS : slabHeight g < ⊤)
    (hk : Integrable (fun z : Phase d => ‖z.2‖ ^ 2 * g z)) :
    ∃ S E : ℝ, ∀ F : Phase d → ℝ, IsProbDensity F → Measurable F →
      (∀ z, F z ≤ 2 * g z) →
      slabHeight F ≤ ENNReal.ofReal S ∧
      (∫ z, ‖z.2‖ ^ 2 * F z) + (∫ q : Phase d × Phase d,
        rieszPotential s (q.1.1 - q.2.1) * (F q.1 * F q.2)) ≤ E := by
  let ρmax := densPConstE g 1 0
  have hρtop : ρmax ≠ ⊤ := densPConstE_ne_top hS 1 0
  have hρ : ∀ᵐ x : Pos d, spatialDensityL g x ≤ ρmax :=
    ae_of_all _ (fun x => lintegral_slice_le (c := 1) (P := 0) zero_le_one
      (fun z => by rw [one_mul]) (Ψ := id) (fun z => by simp) x)
  obtain ⟨C,hC⟩ := restore_rieszPotential_far (d := d) hs.le one_pos
  let CI := ρmax * (∫⁻ u in ball (0 : Pos d) 1, ENNReal.ofReal (rieszPotential s u)) +
    ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal C
  have hCItop : CI ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hρtop (rieszPotential_ball_ne_top (Or.inl ⟨hs,hsd⟩)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  let S := (ENNReal.ofReal 2 * slabHeight g).toReal
  have hS' : ENNReal.ofReal S = ENNReal.ofReal 2 * slabHeight g :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.ne)
  refine ⟨S, 2 * (∫ z, ‖z.2‖ ^ 2 * g z) + 2 * CI.toReal, fun F hF hFm hFg => ?_⟩
  constructor
  · have hh := KineticRiesz.Impl.LaneE.X5c.slabSup_div_le (u := fun z => F z / 2) (a := (1 / 2 : ℝ)) le_rfl
      (fun z => div_nonneg (hF.1 z) (by norm_num))
      (fun z => (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa [mul_comm] using hFg z))
    have ee (z : Phase d) : (F z / 2) / (1 / 2 : ℝ) = F z := by ring
    simp only [ee] at hh
    rw [hS', slabHeight, slabHeight]
    exact hh
  · have hν : IsProbabilityMeasure (densMeas F) := restore_densMeas_isProb hF
    have hDom : ENNReal.ofReal (1 / 2 : ℝ) • densMeas F ≤ densMeas g := by
      unfold densMeas
      rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      refine withDensity_mono ?_
      filter_upwards with z
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hFg z])
    have hE := restore_pair_pos hp hρtop hρ (restore_measurable_rieszPotential s) hC (densMeas F) hDom
    have hE' : (∫⁻ q : Phase d × Phase d, ENNReal.ofReal (rieszPotential s (q.1.1 - q.2.1))
        ∂((densMeas F).prod (densMeas F))) ≤ ENNReal.ofReal 2 * CI := by
      have hh := mul_le_mul_of_nonneg_left hE (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal 2 from zero_le)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
      norm_num at hh ⊢
      exact hh
    have hfinite := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCItop) hE'
    have hkF : Integrable (fun z : Phase d => ‖z.2‖ ^ 2 * F z) :=
      (hk.const_mul 2).mono' ((measurable_snd.norm.pow_const 2).mul hFm).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hF.1 z))]
          nlinarith [mul_le_mul_of_nonneg_left (hFg z) (sq_nonneg ‖z.2‖)])
    have hkin : (∫ z, ‖z.2‖ ^ 2 * F z) ≤ 2 * (∫ z, ‖z.2‖ ^ 2 * g z) := by
      rw [← integral_const_mul]
      exact integral_mono hkF (hk.const_mul 2) (fun z => by
        nlinarith [mul_le_mul_of_nonneg_left (hFg z) (sq_nonneg ‖z.2‖)])
    rw [potential_prod_real hs hF.1 hFm]
    refine add_le_add hkin ?_
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCItop) hE'

end KineticRiesz.Impl.LaneF.ContinuumUltra
