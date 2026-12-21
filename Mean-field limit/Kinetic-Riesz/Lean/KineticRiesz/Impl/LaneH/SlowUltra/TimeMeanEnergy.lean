module
public import KineticRiesz.LaneG.FailureTimeGen
public import KineticRiesz.Impl.LaneH.SlowUltra.ParticleMoment

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneE.Criterion
open scoped NNReal ENNReal
variable {d N : ℕ}

theorem integral_eqTwoLaw_le_integral (hN : 0 < N) (S : Pos d ≃ₗᵢ[ℝ] Pos d) (μ : Measure (Config d N))
    [IsProbabilityMeasure μ]
    {Φm Φp : Config d N → Config d N} (hΦm : AEMeasurable Φm μ) (hΦp : AEMeasurable Φp μ)
    (Ψ : Config d N → Config d N)
    (hΨ : ∀ Z (σ : Equiv.Perm (Fin N)), Ψ (Z ∘ σ) = Ψ Z ∘ σ) {φ : Pos d → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    {b : Config d N → ℝ} (hbi : Integrable b μ) (hb : ∀ᵐ Z ∂μ, 0 ≤ b Z)
    (hpt : ∀ᵐ Z ∂μ, (2 : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j, φ (Ψ (Φm Z) j).1 +
        (N : ℝ)⁻¹ * ∑ j, φ (Ψ (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) j).1) ≤ b Z)
    (i : Fin N) :
    ∫ Z, φ (Ψ Z i).1 ∂(eqTwoLaw S μ Φm Φp) ≤ ∫ Z, b Z ∂μ := by
  have hB := integral_nonneg_of_ae hb
  by_cases hm : AEStronglyMeasurable (fun Z => φ (Ψ Z i).1) (eqTwoLaw S μ Φm Φp)
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun Z => hφ0 _) hm]
    refine ENNReal.toReal_le_of_le_ofReal hB ?_
    refine (lintegral_eqTwoLaw_le hN S μ hΦm hΦp Ψ hΨ (fun z => ENNReal.ofReal (φ z.1)) i).trans ?_
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (b z) ∂μ := by
          refine lintegral_mono_ae (hpt.mono fun Z hZ => ?_)
          rw [ennreal_branch_avg_eq hN _ _ (fun j => hφ0 _) (fun j => hφ0 _)]
          exact ENNReal.ofReal_le_ofReal hZ
      _ = ENNReal.ofReal (∫ z, b z ∂μ) := by
        exact (ofReal_integral_eq_lintegral_ofReal hbi hb).symm
  · rw [integral_undef fun h => hm h.aestronglyMeasurable]
    exact hB

theorem time_bound_eqTwoLaw_mean_energy {s h : ℝ} {L : NNReal} (hs : 0 < s)
    (hsd : s < d) (hh : 0 ≤ h) (hN : 0 < N)
    (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ Z ∂μ, NoCollision Z) (hE : Integrable (particleEnergy s) μ)
    (S : Pos d ≃ₗᵢ[ℝ] Pos d)
    {φ : Pos d → ℝ} (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (S x) ≤ 1)
    (hL : LipschitzWith L φ) :
    (∀ᵐ Z ∂(eqTwoLaw S μ (exactFlowAt (odeField s 1) (-h) h (-h))
        (exactFlowAt (odeField s 1) (-h) h h)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s 1) 1 Z timeOne)
        (eqTwoLaw S μ (exactFlowAt (odeField s 1) (-h) h (-h))
          (exactFlowAt (odeField s 1) (-h) h h)) ∧
      ∀ i : Fin N, ∫ Z, φ ((particlePath (odeField s 1) 1 Z timeOne) i).1
          ∂(eqTwoLaw S μ (exactFlowAt (odeField s 1) (-h) h (-h))
            (exactFlowAt (odeField s 1) (-h) h h)) ≤
        1 / 2 + L * h * (1 + 2*(∫ Z, particleEnergy s Z ∂μ)) := by
  have hs0 : 0 ≤ s := hs.le
  set F := odeField (d := d) (N := N) s 1
  set Φm := exactFlowAt F (-h) h (-h)
  set Φp := exactFlowAt F (-h) h h
  set P := eqTwoLaw S μ Φm Φp
  obtain ⟨Φ, -, hΦm, hΦeq, -⟩ := failure_liouville_I2 d N s 1 h (Or.inl ⟨hs,hsd⟩) one_pos hh
  -- the branch maps agree with the global flow and with the measurable I2 flow
  have hbr : ∀ Z : Config d N, NoCollision Z → ∃ w : ℝ → Config d N, w 0 = Z ∧
      (∀ t, NoCollision (w t) ∧ HasDerivAt w (F (w t)) t) ∧
      Φm Z = w (-h) ∧ Φp Z = w h ∧ Φm Z = Φ (-h) Z ∧ Φp Z = Φ h Z := by
    intro Z hZ
    obtain ⟨w, hw0, hw⟩ := exists_global_flow hs0 one_pos hZ
    have hwI : IsCFSolutionIcc F (-h) h Z w :=
      ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
    have hm := exactFlowAt_eq hs0 hh hw0 hw (show -h ∈ Icc (-h) h from ⟨le_rfl, by linarith⟩)
    have hp := exactFlowAt_eq hs0 hh hw0 hw (show h ∈ Icc (-h) h from ⟨by linarith, le_rfl⟩)
    refine ⟨w, hw0, hw, hm, hp, ?_, ?_⟩
    · rw [show Φm Z = _ from hm, hΦeq Z w hwI (-h) ⟨le_rfl, by linarith⟩]
    · rw [show Φp Z = _ from hp, hΦeq Z w hwI h ⟨by linarith, le_rfl⟩]
  have hAEm : AEMeasurable Φm μ :=
    (hΦm (-h)).aemeasurable.congr (hμ.mono fun Z hZ => (hbr Z hZ).choose_spec.2.2.2.2.1.symm)
  have hAEp : AEMeasurable Φp μ :=
    (hΦm h).aemeasurable.congr (hμ.mono fun Z hZ => (hbr Z hZ).choose_spec.2.2.2.2.2.symm)
  -- a.e. collision-free under P
  have hU : MeasurableSet {Z : Config d N | NoCollision Z} := (isOpen_noCollision d N).measurableSet
  have hPU : ∀ᵐ Z ∂P, Z ∈ {Z : Config d N | NoCollision Z} := by
    refine eqTwoLaw_ae_mem S μ hAEm hAEp hU (fun Z σ => noCollision_comp_perm σ) ?_ ?_
    · filter_upwards [hμ] with Z hZ
      obtain ⟨w, -, hw, hm, -⟩ := hbr Z hZ
      show NoCollision (Φm Z)
      rw [hm]; exact (hw _).1
    · filter_upwards [hμ] with Z hZ
      obtain ⟨w, -, hw, -, hp, -⟩ := hbr Z hZ
      show NoCollision (fun l => ((S (Φp Z l).1), S (Φp Z l).2))
      rw [hp]; exact noCollision_linIso S (hw _).1
  refine ⟨hPU.mono fun Z hZ => survivesUniquelyOn_lam hs0 one_pos hZ, ?_, fun i => ?_⟩
  · have h1 := (continuousOn_particlePath_lam (d := d) (N := N) hs0 one_pos).aemeasurable (μ := P) hU
    rwa [Measure.restrict_eq_self_of_ae_mem hPU] at h1
  · have hΨ : ∀ (Z : Config d N) (σ : Equiv.Perm (Fin N)),
        particlePath F 1 (Z ∘ σ) timeOne = particlePath F 1 Z timeOne ∘ σ := fun Z σ =>
      particlePath_comp_perm (pairField_equivariant (1 / N) (rieszForce s)) 1 Z σ timeOne
    let b := fun Z : Config d N => 1 / 2 + (L : ℝ) * h * (1 + 2 * particleEnergy s Z)
    have hBi : Integrable b μ := (integrable_const _).add
      (((integrable_const _).add (hE.const_mul _)).const_mul _)
    have hE₀ : ∀ Z : Config d N, 0 ≤ particleEnergy s Z := fun Z => particleEnergy_nonnegative hs Z
    have hB : ∀ᵐ Z ∂μ, 0 ≤ b Z := ae_of_all _ fun Z => by
      have := hE₀ Z
      dsimp [b]
      positivity
    have hBint : (∫ Z, b Z ∂μ) = 1 / 2 + (L:ℝ)*h*(1 + 2*(∫ Z, particleEnergy s Z ∂μ)) := by
      let a := (L:ℝ)*h
      have he (Z : Config d N) : b Z = (1/2+a) + (a*2)*particleEnergy s Z := by dsimp [b,a]; ring
      simp_rw [he]
      have hi : Integrable (fun Z => (a*2)*particleEnergy s Z) μ := hE.const_mul _
      rw [integral_add (integrable_const (1/2+a)) hi,integral_const_mul]
      simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
      dsimp [a]; ring
    rw [← hBint]
    refine integral_eqTwoLaw_le_integral hN S μ hAEm hAEp (fun Z => particlePath F 1 Z timeOne) hΨ
      (fun x => (hφb x).1) hBi hB ?_ i
    filter_upwards [hμ] with Z hZ
    obtain ⟨w, hw0, hw, hm, hp, -⟩ := hbr Z hZ
    have ex : particlePath F 1 (Φm Z) timeOne = w (1 + -h) := by
      rw [hm]; exact particlePath_shift hs0 hw (-h) timeOne
    have ey : particlePath F 1 (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) timeOne =
        fun l => (S (w (1 + h) l).1, S (w (1 + h) l).2) := by
      rw [hp]; exact particlePath_linIso_shift S hs0 hw h timeOne
    simp only [ex, ey]
    refine (eqTime_pointwise hN S hφS hL (fun j => (w (1 + -h) j).1)
      (fun j => (w (1 + h) j).1)).trans ?_
    have hdisp := sum_disp_le hs one_pos hw (a := 1 + -h) (b := 1 + h) (by linarith)
    rw [hw0] at hdisp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [groupEnergy_eq_normalized hN] at hdisp
    have hEs := hE₀ Z
    have hsq : Real.sqrt (2 * (N:ℝ) * ((N:ℝ) * particleEnergy s Z)) ≤
        (N:ℝ)*(1+2*particleEnergy s Z) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hhE : 2*particleEnergy s Z ≤ (1+2*particleEnergy s Z)^2 := by
          nlinarith [sq_nonneg (particleEnergy s Z)]
        have hhN := mul_le_mul_of_nonneg_left hhE (sq_nonneg (N:ℝ))
        nlinarith
    have hsum : (N : ℝ)⁻¹ * ∑ j, ‖(w (1 + h) j).1 - (w (1 + -h) j).1‖ ≤
        (N : ℝ)⁻¹ * (2 * h * ((N:ℝ)*(1+2*particleEnergy s Z))) := by
      refine mul_le_mul_of_nonneg_left (hdisp.trans ?_) (inv_nonneg.2 hNr.le)
      have he : (1 + h) - (1 + -h) = 2 * h := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    calc
      _ ≤ 1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * (2 * h * ((N:ℝ)*(1+2*particleEnergy s Z)))) := by
        gcongr
      _ = b Z := by dsimp [b]; field_simp

end KineticRiesz.Impl.LaneH.SlowUltra
