module
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointIdentification
public import KineticRiesz.Impl.LaneH.SlowUltra.ParticleMoment
public import KineticRiesz.LaneG.FailureE1

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal
variable {d N : ℕ}

theorem groupEnergy_comp_perm (s c : ℝ) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    groupEnergy s c (Z ∘ σ) = groupEnergy s c Z := by
  unfold groupEnergy
  congr 1
  · exact Finset.sum_equiv σ (by simp) (by simp [Function.comp_apply])
  · congr 1
    refine Finset.sum_equiv σ (by simp) fun i _ => ?_
    refine Finset.sum_equiv σ (fun j => ?_) (by simp [Function.comp_apply])
    simp

theorem particleEnergy_comp_perm (s : ℝ) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    particleEnergy s (Z ∘ σ) = particleEnergy s Z := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact congrArg (particleEnergy s) (Subsingleton.elim _ _)
  · apply (mul_right_inj' (show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne')).1
    rw [← groupEnergy_eq_normalized hN,← groupEnergy_eq_normalized hN,groupEnergy_comp_perm]

theorem particleEnergy_isometry (s : ℝ) (Z : Config d N) (S : Pos d ≃ₗᵢ[ℝ] Pos d) :
    particleEnergy s (fun i => (S (Z i).1,S (Z i).2)) = particleEnergy s Z := by
  unfold particleEnergy
  simp only [S.norm_map,← map_sub,rieszPotential]

theorem particleEnergy_endpoint {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (Z : Config d N) :
    particleEnergy s (endFlow d N s t Z) = particleEnergy s Z := by
  by_cases hZ : NoCollision Z
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact congrArg (particleEnergy s) (Subsingleton.elim _ _)
    · obtain ⟨w,h0,hw⟩ := exists_global_flow hs one_pos hZ
      have he := endFlow_of_global hs hw t 0
      rw [h0,add_zero] at he
      rw [he,← h0]
      apply (mul_right_inj' (show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne')).1
      rw [← groupEnergy_eq_normalized hN,← groupEnergy_eq_normalized hN,groupEnergy_flow hw t]
  · rw [endFlow_eq_self_of_collision hZ]

theorem lintegral_eqTwoLaw_energy {s h : ℝ} (hs : 0 < s) (hsd : s < d)
    (S : Pos d ≃ₗᵢ[ℝ] Pos d) (P : Measure (Config d N)) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ Z, G (particleEnergy s Z) ∂(eqTwoLaw S P (endFlow d N s (-h)) (endFlow d N s h))) =
      ∫⁻ Z, G (particleEnergy s Z) ∂P := by
  let f := fun Z : Config d N => G (particleEnergy s Z)
  have hf : Measurable f := hG.comp (particleEnergy_measurable s N)
  have hi (σ : Equiv.Perm (Fin N)) (Z : Config d N) : f (Z ∘ σ) = f Z := by
    dsimp only [f]; rw [particleEnergy_comp_perm]
  change ∫⁻ Z, f Z ∂_ = ∫⁻ Z, f Z ∂_
  unfold eqTwoLaw
  rw [lintegral_symmLaw hf hi,mixLaw,lintegral_smul_measure,lintegral_add_measure,
      lintegral_map hf (endFlow_measurable (Or.inl ⟨hs,hsd⟩) (-h))]
  have hp : Measurable (fun Z : Config d N => fun i => (S (endFlow d N s h Z i).1, S (endFlow d N s h Z i).2)) :=
    ((KineticRiesz.Impl.LaneG.FailEnt.measurePreserving_phaseMap (N := N) S).measurable).comp
      (endFlow_measurable (Or.inl ⟨hs,hsd⟩) h)
  rw [lintegral_map hf hp]
  simp only [f,particleEnergy_isometry,particleEnergy_endpoint hs.le,smul_eq_mul]
  rw [← two_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

end KineticRiesz.Impl.LaneH.SlowUltra
