module
public import KineticRiesz.Pro.PrManyMeanAndTail
public import KineticRiesz.LaneG.FailureEnergy

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal
variable {d q : ℕ} {hq : 2*q ≤ d} {c s : ℝ} {μ h : Phase d → ℝ}

theorem pairEnergy_repr (hμ : IsProbDensity μ) (hm : Measurable μ)
    (hfin : VlasovEnergyFinite s μ) :
    let F := fun p : Phase d × Phase d => rieszPotential s (p.1.1-p.2.1)
    Integrable F ((densMeas μ).prod (densMeas μ)) ∧
      vlasovEnergy s μ = (∫ z, (1/2:ℝ)*‖z.2‖^2 ∂densMeas μ) +
        (∫ p, F p ∂((densMeas μ).prod (densMeas μ)))/2 := by
  dsimp only
  let ν := densMeas μ
  let F := fun p : Phase d × Phase d => rieszPotential s (p.1.1-p.2.1)
  have hWm := restore_measurable_rieszPotential (d := d) s
  have hFm : Measurable F :=
    hWm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hIpos : interactionPos s μ = ∫⁻ p, ENNReal.ofReal (F p) ∂(ν.prod ν) := by
    rw [lintegral_pair_densMeas hm (G := fun z : Pos d × Pos d =>
      ENNReal.ofReal (rieszPotential s (z.1-z.2)))
      (ENNReal.measurable_ofReal.comp (hWm.comp (measurable_fst.sub measurable_snd)))]
    rfl
  have hIneg : interactionNeg s μ = ∫⁻ p, ENNReal.ofReal (-F p) ∂(ν.prod ν) := by
    rw [lintegral_pair_densMeas hm (G := fun z : Pos d × Pos d =>
      ENNReal.ofReal (-rieszPotential s (z.1-z.2)))
      (ENNReal.measurable_ofReal.comp (hWm.comp (measurable_fst.sub measurable_snd)).neg)]
    rfl
  have hFi : Integrable F (ν.prod ν) := by
    refine ⟨hFm.aestronglyMeasurable,?_⟩
    apply lt_of_le_of_lt _ (ENNReal.add_lt_top.2 ⟨hfin.2.1,hfin.2.2⟩)
    rw [hIpos,hIneg,←lintegral_add_left hFm.ennreal_ofReal]
    apply lintegral_mono
    intro p
    dsimp only
    rw [Real.enorm_eq_ofReal_abs]
    exact restore_ofReal_abs_le _
  have hI : ∫ p, F p ∂(ν.prod ν) = (interactionPos s μ).toReal - (interactionNeg s μ).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFi,hIpos,hIneg]
  have hkm : Measurable (fun z : Phase d => ‖z.2‖^2) := measurable_snd.norm.pow_const 2
  have hK : ∫ z, ‖z.2‖^2 ∂ν = (kineticPart μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
      hkm.aestronglyMeasurable,restore_kinetic_eq hμ]
  exact ⟨hFi,by rw [vlasovEnergy,integral_const_mul,hK,hI]; ring⟩

theorem signed_reference_bias (hμ : IsProbDensity μ) (hm : Measurable μ)
    (hfin : VlasovEnergyFinite s μ) {M p : ℝ} (hM : 0 < M) (hp : 1 ≤ p)
    (hkin : ∀ᵐ z ∂densMeas μ, (1/2:ℝ)*‖z.2‖^2 ≤ M)
    (hmom : (∫⁻ z : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (z.1.1-z.2.1)|^p)
      ∂((densMeas μ).prod (densMeas μ))) ≠ ⊤) :
    let V := fun w : Phase d × Phase d => clip M (rieszPotential s (w.1.1-w.2.1))
    |((∫ z, clippedKinetic M z ∂densMeas μ) +
      (∫ w, V w ∂((densMeas μ).prod (densMeas μ)))/2) - vlasovEnergy s μ| ≤
      M^(1-p) * (∫⁻ z : Phase d × Phase d, ENNReal.ofReal
        (|rieszPotential s (z.1.1-z.2.1)|^p) ∂((densMeas μ).prod (densMeas μ))).toReal / 2 := by
  obtain ⟨hF,hE⟩ := pairEnergy_repr hμ hm hfin
  dsimp only
  rw [hE]
  let D := (densMeas μ).prod (densMeas μ)
  let F := fun w : Phase d × Phase d => rieszPotential s (w.1.1-w.2.1)
  let V := clip M ∘ F
  have hprob : IsProbabilityMeasure (densMeas μ) := restore_densMeas_isProb hμ
  have hFme : Measurable F := (restore_measurable_rieszPotential s).comp
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hVm : Measurable V := (show Measurable (clip M) from measurable_const.max
    (measurable_const.min measurable_id)).comp hFme
  have hVi : Integrable V D := Integrable.of_bound hVm.aestronglyMeasurable M
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,V,Function.comp_apply] using clip_bound hM.le (F z))
  have hK : (∫ z, clippedKinetic M z ∂densMeas μ) = ∫ z, (1/2:ℝ)*‖z.2‖^2 ∂densMeas μ :=
    integral_congr_ae (hkin.mono (fun z hz => clip_eq_of_abs_le
      (by simpa only [abs_of_nonneg (by positivity :
        0 ≤ (1/2:ℝ)*‖z.2‖^2)] using hz)))
  have hi : Integrable (fun z => |F z|^p) D := by
    refine ⟨(hFme.abs.pow_const p).aestronglyMeasurable,?_⟩
    have hen (z : Phase d × Phase d) :
        ‖|F z|^p‖ₑ = ENNReal.ofReal (|F z|^p) := by
      rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    change (∫⁻ z, ‖|F z|^p‖ₑ ∂D) < ⊤
    simp_rw [hen]
    exact hmom.lt_top
  have hip (z : Phase d × Phase d) : 0 ≤ |F z|^p := Real.rpow_nonneg (abs_nonneg _) _
  have hu :=
    integral_mono ((hVi.sub hF).abs) (hi.const_mul (M^(1-p)))
      (fun z => by simpa only [abs_sub_comm,V,F,Function.comp_apply,Pi.sub_apply] using clip_error_rpow hM hp (x := F z))
  rw [integral_const_mul,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hip)
    (hFme.abs.pow_const p).aestronglyMeasurable] at hu
  rw [hK,add_sub_add_left_eq_sub,←sub_div]
  change |((∫ w, V w ∂D)-(∫ w, F w ∂D))/2| ≤ _
  rw [←integral_sub hVi hF,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right ((abs_integral_le_integral_abs).trans hu) (by norm_num)

/-- Uniform deterministic bound on kinetic clipping once the reference bump
and the actual selected noisy vertices are both in one fixed compact ball. -/
theorem kinetic_no_clip (B : ℝ) (hB : 0 ≤ B) {M : ℝ} (hM : B^2/2 ≤ M) (z : Phase d)
    (hz : ‖z‖ ≤ B) : clippedKinetic M z = (1/2:ℝ)*‖z.2‖^2 := by
  apply clip_eq_of_abs_le
  rw [abs_of_nonneg (by positivity)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans hz) 2
  linarith

end KineticRiesz.Pro.PrMany
