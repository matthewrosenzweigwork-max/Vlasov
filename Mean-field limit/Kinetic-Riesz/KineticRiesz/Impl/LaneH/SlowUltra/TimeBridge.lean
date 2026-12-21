module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactBranchTime
public import KineticRiesz.Impl.LaneH.SlowUltra.TimeStretch
public import KineticRiesz.Impl.LaneH.SlowUltra.MixObservation
public import KineticRiesz.Impl.LaneH.SlowUltra.Product
public import KineticRiesz.LaneG.GroupOrbit
public import KineticRiesz.Impl.LaneE.CriterionSurv
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.LaneG.Scaling
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

theorem phaseScale_symm_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (z : Phase d) :
    (phaseScale d ha hb).symm z = (a⁻¹ • z.1,b⁻¹ • z.2) := by
  apply (phaseScale d ha hb).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,phaseScale_apply,smul_smul,smul_smul,
    mul_inv_cancel₀ ha,mul_inv_cancel₀ hb,one_smul,one_smul]
  
theorem phaseStretch_comp {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (g : Phase d → ℝ) :
    pushDens (phaseScale d ha.ne' ha.ne') (pushDens (stretchV d hT) g) =
      pushDens (phaseScale d ha.ne' (mul_pos ha hT).ne') g := by
  funext z
  rw [pushDens_phaseScale_apply ha,stretch_density_apply hT,
    pushDens,det_phaseScale_two,abs_of_pos (by positivity),phaseScale_symm_two]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_smul,mul_inv]
  rw [mul_comm T⁻¹ a⁻¹,two_mul,pow_add,mul_pow,mul_inv,mul_inv]
  ring_nf

/-- Rescale one exact physical law at time T to the original unit-coupling
equation at time one, preserving the actual observable after scaling. -/
theorem unit_time_smoothSol {s T a : ℝ} (hs : 0 < s) (hsd : s < d) (hT : 0 < T)
    (ha : 0 < a) (hr : T^2 * a^(s+2) = 1) {g : Phase d → ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsSmoothRieszSol s 1 g 0 T F) :
    IsSmoothRieszSol s 1 (pushDens (phaseScale d ha.ne' (mul_pos ha hT).ne') g) 0 1
      (fun t => pushDens (phaseScale d ha.ne' (mul_pos ha hT).ne') (F (T*t))) := by
  have hV := stretch_velocity_time hT hF
  rw [one_mul] at hV
  have h' := isSmoothRieszSol_pushDens (Or.inl ⟨hs,hsd⟩) ha (by simpa using hr) hV
  simpa only [phaseStretch_comp ha hT] using h'

theorem unit_time_particle {s T a : ℝ} (hs : 0 < s) (hT : 0 < T) (ha : 0 < a)
    (hr : T^2 * a^(s+2) = 1) {N : ℕ} {Z : Config d N} (hZ : NoCollision Z) :
    phaseAtOne s (scaleMap a (a*T) Z) =
      scaleMap a (a*T) (particlePath (odeField s 1) T Z ⟨T,hT.le,le_rfl⟩) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  have hc : (0 : ℝ) < 1/(N:ℝ) := by positivity
  obtain ⟨z,h0,hz⟩ := KineticRiesz.LaneG.exists_groupOrbit hs hc Z hZ
  have hsol : IsCFSolution (odeField s 1) T Z z :=
    ⟨h0,fun t _ => hz.1 t,fun t _ => (hz.2 t).hasDerivWithinAt⟩
  have hsolve := isCFSolution_scale hT ha (by simpa using hr) hsol
  obtain ⟨C,-,hC⟩ := kernelBounds_rieszForce (d := d) hs.le
  have hK : ContDiffOn ℝ 2 (rieszForce (d := d) s) {0}ᶜ := (contDiffOn_rieszForce s).of_le (by simp)
  have e₀ := particlePath_eq_of_isCFSolution (1/(N:ℝ)) hK hC hs.le hsol ⟨T,hT.le,le_rfl⟩
  have e₁ := particlePath_eq_of_isCFSolution (1/(N:ℝ)) hK hC hs.le hsolve KineticRiesz.LaneG.timeOne
  change phaseAtOne s _ = _ at e₁
  change particlePath (odeField s 1) T Z ⟨T,hT.le,le_rfl⟩ = z T at e₀
  rw [e₁,e₀]
  simp only [KineticRiesz.LaneG.timeOne,mul_one]

theorem unit_time_test_map {s T a : ℝ} (hs : 0 < s) (hT : 0 < T) (ha : 0 < a)
    (hr : T^2 * a^(s+2) = 1) {N : ℕ} {Q : Measure (Config d N)}
    (hQ : ∀ᵐ Z ∂Q, NoCollision Z)
    (φ : Phase d → ℝ) :
    (∫ Z, particleTestAt s zero_le_one (fun z => φ ((phaseScale d ha.ne' (mul_pos ha hT).ne').symm z)) N Z
      ∂(Q.map (scaleMap a (a*T)))) =
      ∫ Z, particleTestAt s hT.le φ N Z ∂Q := by
  let D := (configScale d N ha.ne' (mul_pos ha hT).ne').toHomeomorph.toMeasurableEquiv
  have hDM : MeasurableEmbedding (scaleMap (d := d) (N := N) a (a*T)) := D.measurableEmbedding
  rw [hDM.integral_map]
  refine integral_congr_ae (hQ.mono fun Z hZ => ?_)
  by_cases hN : 0 < N
  · simp only [particleTestAt,dite_eq_left hN]
    change φ ((phaseScale d ha.ne' (mul_pos ha hT).ne').symm (phaseAtOne s (scaleMap a (a*T) Z) ⟨0,hN⟩)) = _
    rw [unit_time_particle hs hT ha hr hZ]
    change φ ((phaseScale d ha.ne' (mul_pos ha hT).ne').symm (phaseScale d ha.ne' (mul_pos ha hT).ne' _)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  · simp only [particleTestAt,dite_eq_right hN]

theorem continuum_test_pushDens (D : Phase d ≃L[ℝ] Phase d) {g φ : Phase d → ℝ}
    (hg : Measurable g) (hgn : ∀ z, 0 ≤ g z) :
    (∫ z, φ (D.symm z) * pushDens D g z) = ∫ z, φ z * g z := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  let Dm := D.toHomeomorph.toMeasurableEquiv
  have hGm : Measurable (pushDens D g) := measurable_const.mul (hg.comp D.symm.continuous.measurable)
  have hGn : ∀ z, 0 ≤ pushDens D g z := fun z => mul_nonneg (abs_nonneg _) (hgn _)
  have conv (f ψ : Phase d → ℝ) (hf : Measurable f) (hfn : ∀ z, 0 ≤ f z) :
      (∫ z, ψ z * f z) = ∫ z, ψ z ∂(KineticRiesz.LaneG.densLaw f) := by
    rw [KineticRiesz.LaneG.densLaw,
      integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hfn _),smul_eq_mul,mul_comm]
  rw [conv _ _ hGm hGn,conv _ _ hg hgn,densLaw_pushDens D hg]
  have hEmb : MeasurableEmbedding D := Dm.measurableEmbedding
  rw [hEmb.integral_map]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

end KineticRiesz.Impl.LaneH.SlowUltra
