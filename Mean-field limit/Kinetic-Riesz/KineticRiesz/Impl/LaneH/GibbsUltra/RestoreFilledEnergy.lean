module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRestorePi
public import KineticRiesz.Impl.LaneH.GibbsUltra.MeanKinetic
public import KineticRiesz.LaneG.FailureRestoreKL
public import KineticRiesz.LaneG.FailureAssemblyEnergy
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF
open KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal
variable {d : ℕ}

/-- The correcting component's filled interaction cost tends to zero with its
original mixing weight, uniformly in population, observation and raw law.
Only the existing compact reference bounds are used. -/
theorem restore_filledPotential_small {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < d)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfc : Continuous f) (hfK : HasCompactSupport f)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → γ < 1 →
      ∀ (N : ℕ) (hN : 1 ≤ N) (Q : Measure (Config d N)) [IsProbabilityMeasure Q],
      (ENNReal.ofReal (1-γ) • Q).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas f →
      ∀ (D : Phase d → Phase d), Measurable D →
      let P := prodLaw f N
      let T := fun (Z : Config d N) i => D (Z i)
      let V := fun Z : Config d N => ENNReal.ofReal (particlePotential s Z)
      (∫⁻ Z, V Z ∂fillLaw P T (restoreQ hN f (ENNReal.ofReal (1-γ) • Q) γ)) ≤
        (∫⁻ Z, V Z ∂fillLaw P T Q) + ε := by
  have hd₁ : 1 ≤ d := by omega
  obtain ⟨Mρ,hMρ,hρ⟩ := spatialDensityL_bdd_of_cc hfc hfK
  have hkin : (∫⁻ z, ENNReal.ofReal (‖z.2‖^2) ∂densMeas f) ≠ ∞ := by
    rw [restore_kinetic_eq hf]
    exact kineticPart_ne_top_of_cc hfc hfK
  obtain ⟨γ₀,hγ₀,hSmall⟩ := restore_energy_small hd₁ hf hMρ (ae_of_all _ hρ) hkin
    (restore_measurable_rieszPotential s) (rieszPotential_ball_ne_top (Or.inl ⟨hs,hsd⟩))
    (fun R hR => restore_rieszPotential_far hs.le hR) (G := fun _ => 0) measurable_const (by simp)
    (fun z w => restore_rieszPotential_neg_pos hs z w) 0 hε
  refine ⟨γ₀,hγ₀,fun γ hγ hγ₂ hγ₁ N hN Q _ hdom D hD => ?_⟩
  intro P T V
  have := LaneE.densMeas_isProbabilityMeasure hf
  have hP : IsProbabilityMeasure P := LaneE.prodLaw_isProbabilityMeasure hf N
  have hT : Measurable T := Measurable.of_eval fun i => hD.comp (measurable_pi_apply i)
  let S := ENNReal.ofReal (1-γ) • Q
  let r := restoreR hN f S γ
  have hS : S univ = ENNReal.ofReal (1-γ) := by
    rw [show S = ENNReal.ofReal (1-γ) • Q from rfl,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  have hr : IsProbabilityMeasure r := restore_restoreR_isProb hN hf hγ hγ₁ hS hdom
  have rAc : r ≪ densMeas f := restore_ac_of_le_smul (restore_restoreR_le hN f S γ)
  let R := fillLaw (densMeas f) D r
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_fillLaw hD (rAc.map hD)
  have hRle : ENNReal.ofReal γ • R ≤ densMeas f := by
    have he := restore_smul_restoreR_le hN f S hγ
    have hh := fillLaw_le_smul hD (show ENNReal.ofReal γ • r ≤ 1 • densMeas f from by simpa only [one_smul] using he)
    rw [fillLaw_smul _ _ hD ENNReal.ofReal_ne_top,one_smul] at hh
    exact hh
  have hQsum : fillLaw P T (restoreQ hN f S γ) =
      ENNReal.ofReal (1-γ) • fillLaw P T Q + ENNReal.ofReal γ • Measure.pi (fun _ : Fin N => R) := by
    have hsF : IsFiniteMeasure S := restore_isFinite_of_univ hS
    have hCor : IsFiniteMeasure (ENNReal.ofReal γ • Measure.pi (fun _ : Fin N => r)) := ⟨by
      rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
      exact ENNReal.ofReal_lt_top⟩
    change fillLaw P T (S + ENNReal.ofReal γ • Measure.pi (fun _ : Fin N => r)) = _
    rw [fillLaw_add _ _ _ hT,show S = ENNReal.ofReal (1-γ) • Q from rfl,
      fillLaw_smul _ _ hT ENNReal.ofReal_ne_top,fillLaw_smul _ _ hT ENNReal.ofReal_ne_top]
    exact congrArg (fun m => _ + ENNReal.ofReal γ • m) (fillLaw_pi_constant (densMeas f) r hD rAc N)
  have hV := ENNReal.measurable_ofReal.comp (measurable_particlePotential (d := d) (N := N) s)
  have hVsmall : ENNReal.ofReal γ * ∫⁻ Z, V Z ∂(Measure.pi fun _ : Fin N => R) ≤ ε := by
    refine le_trans ?_ (hSmall γ hγ hγ₂ N R hR hRle)
    gcongr with Z
    unfold V
    apply ENNReal.ofReal_le_ofReal
    have hp := particlePotential_nonneg hs Z
    have hk := particleKinetic_nonneg Z
    exact (le_add_of_nonneg_left hk).trans (by
      simpa only [particleKinetic,particlePotential,sub_zero] using
        le_abs_self (particleKinetic Z + particlePotential s Z))
  rw [hQsum,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul]
  have h1γ : ENNReal.ofReal (1-γ) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  exact add_le_add (mul_le_of_le_one_left' h1γ) hVsmall

end KineticRiesz.Impl.LaneH.GibbsUltra
