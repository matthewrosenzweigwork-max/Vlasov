module
public import KineticRiesz.Impl.LaneH.SlowUltra.TimeMeanEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointIdentification
public import KineticRiesz.Impl.LaneH.SlowUltra.ParticleMoment

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneE.Criterion
open scoped NNReal ENNReal
variable {d N : ℕ}

theorem time_bound_eqTwoLaw_at_mean_energy {s h T : ℝ} {L : NNReal} (hs : 0 < s)
    (hsd : s < d) (hh : 0 ≤ h) (hT : 0 ≤ T) (hN : 0 < N)
    (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ Z ∂μ, NoCollision Z) (hE : Integrable (particleEnergy s) μ)
    (S : Pos d ≃ₗᵢ[ℝ] Pos d)
    {φ : Pos d → ℝ} (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (S x) ≤ 1)
    (hL : LipschitzWith L φ) :
    (∀ᵐ Z ∂(eqTwoLaw S μ (exactFlowAt (odeField s 1) (-h) h (-h))
        (exactFlowAt (odeField s 1) (-h) h h)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s 1) T Z ⟨T,hT,le_rfl⟩)
        (eqTwoLaw S μ (exactFlowAt (odeField s 1) (-h) h (-h))
          (exactFlowAt (odeField s 1) (-h) h h)) ∧
      ∀ i : Fin N, ∫ Z, φ ((particlePath (odeField s 1) T Z ⟨T,hT,le_rfl⟩) i).1
          ∂(eqTwoLaw S μ (exactFlowAt (odeField s 1) (-h) h (-h))
            (exactFlowAt (odeField s 1) (-h) h h)) ≤
        1 / 2 + L * h * (1 + 2*(∫ Z, particleEnergy s Z ∂μ)) := by
  have hs0 : 0 ≤ s := hs.le
  let t : Icc (0:ℝ) T := ⟨T,hT,le_rfl⟩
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
  refine ⟨hPU.mono fun Z hZ => ?_, ?_, fun i => ?_⟩
  · obtain ⟨w,hw0,hw⟩ := exists_global_flow hs0 one_pos hZ
    have hsol : IsCFSolution F T Z w := ⟨hw0,fun r _ => (hw r).1,fun r _ => (hw r).2.hasDerivWithinAt⟩
    exact ⟨w,hsol,fun w' hw' => isCFSolution_eqOn_lam hs0 hsol hw'⟩
  · obtain ⟨C,_,hC⟩ := kernelBounds_rieszForce (d := d) hs0
    have hK : ContDiffOn ℝ 2 (rieszForce (d := d) s) {0}ᶜ := (contDiffOn_rieszForce s).of_le (by simp)
    exact ((measurable_particlePath (N := N) (1/(N:ℝ)) hK hC hs0 hT).2 t).aemeasurable
  · have hΨ : ∀ (Z : Config d N) (σ : Equiv.Perm (Fin N)),
        particlePath F T (Z ∘ σ) t = particlePath F T Z t ∘ σ := fun Z σ =>
      particlePath_comp_perm (pairField_equivariant (1 / N) (rieszForce s)) T Z σ t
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
    refine integral_eqTwoLaw_le_integral hN S μ hAEm hAEp (fun Z => particlePath F T Z t) hΨ
      (fun x => (hφb x).1) hBi hB ?_ i
    filter_upwards [hμ] with Z hZ
    obtain ⟨w, hw0, hw, hm, hp, -⟩ := hbr Z hZ
    have ex : particlePath F T (Φm Z) t = w (T + -h) := by
      rw [hm,← endFlow_eq_particlePath hs0 t (hw (-h)).1]
      exact endFlow_of_global hs0 hw T (-h)
    have ey : particlePath F T (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) t =
        fun l => (S (w (T + h) l).1, S (w (T + h) l).2) := by
      rw [hp,← endFlow_eq_particlePath hs0 t (noCollision_linIso S (hw h).1)]
      exact endFlow_of_global hs0 (linIso_flow S hw) T h
    simp only [ex, ey]
    refine (eqTime_pointwise hN S hφS hL (fun j => (w (T + -h) j).1)
      (fun j => (w (T + h) j).1)).trans ?_
    have hdisp := sum_disp_le hs one_pos hw (a := T + -h) (b := T + h) (by linarith)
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
    have hsum : (N : ℝ)⁻¹ * ∑ j, ‖(w (T + h) j).1 - (w (T + -h) j).1‖ ≤
        (N : ℝ)⁻¹ * (2 * h * ((N:ℝ)*(1+2*particleEnergy s Z))) := by
      refine mul_le_mul_of_nonneg_left (hdisp.trans ?_) (inv_nonneg.2 hNr.le)
      have he : (T + h) - (T + -h) = 2 * h := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    calc
      _ ≤ 1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * (2 * h * ((N:ℝ)*(1+2*particleEnergy s Z)))) := by
        gcongr
      _ = b Z := by dsimp [b]; field_simp

end KineticRiesz.Impl.LaneH.SlowUltra
