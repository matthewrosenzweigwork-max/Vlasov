module
public import KineticRiesz.Impl.LaneH.SlowUltra.ShiftedLaw
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveTime

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff NNReal
variable {d N : ℕ}

theorem measurable_shared_shift (d N : ℕ) :
    Measurable (fun p : Config d N × Phase d => shiftConfig p.2 p.1) :=
  measurable_pi_iff.2 (fun i => ((measurable_pi_apply i).comp measurable_fst).add measurable_snd)

theorem sharedShiftLaw_noCollision {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ Z ∂P, NoCollision Z) (R : Measure (Phase d)) [IsProbabilityMeasure R] :
    ∀ᵐ Z ∂sharedShiftLaw P R, NoCollision Z := by
  rw [sharedShiftLaw,ae_map_iff (measurable_shared_shift d N).aemeasurable]
  · exact (QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst : QuasiMeasurePreserving Prod.fst (P.prod R) P) hP).mono
      (fun p hp => noCollision_shiftConfig hp p.2)
  · exact (KineticRiesz.LaneG.isOpen_noCollision d N).measurableSet

theorem sharedShiftLaw_energy_upper {s e r K V : ℝ} (hr : 0 ≤ r) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] (R : Measure (Phase d)) [IsProbabilityMeasure R]
    (hR : ∀ᵐ u ∂R, ‖u‖ ≤ r) (hVcap : ∀ᵐ Z ∂P, ∀ j : Fin N, ‖(Z j).2‖ ≤ V)
    (hE : (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-e| ∂P) ≤ ENNReal.ofReal K) :
    (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-e| ∂sharedShiftLaw P R) ≤
      ENNReal.ofReal (K+(V*r+r^2/2)) := by
  have hEmeas : Measurable (fun Z : Config d N => ENNReal.ofReal |particleEnergy s Z-e|) :=
    ((particleEnergy_measurable s N).sub_const _).abs.ennreal_ofReal
  have hFmeas : Measurable (fun p : Config d N × Phase d => ENNReal.ofReal |particleEnergy s p.1-e|) :=
    hEmeas.comp measurable_fst
  let C := V*r+r^2/2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  unfold sharedShiftLaw
  rw [lintegral_map hEmeas (measurable_shared_shift d N)]
  have hAE : ∀ᵐ p ∂P.prod R, ENNReal.ofReal |particleEnergy s (shiftConfig p.2 p.1)-e| ≤
      ENNReal.ofReal |particleEnergy s p.1-e| + ENNReal.ofReal C := by
    filter_upwards [QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst : QuasiMeasurePreserving Prod.fst (P.prod R) P) hVcap,
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd : QuasiMeasurePreserving Prod.snd (P.prod R) R) hR] with p hp hpu
    rw [← ENNReal.ofReal_add (abs_nonneg _) hC]
    apply ENNReal.ofReal_le_ofReal
    have he : ‖p.2.2‖ ≤ r := (norm_snd_le _).trans hpu
    have hE := particleEnergy_shift_bound (s:=s) p.2 hV hp
    have h' := (abs_sub_le (particleEnergy s (shiftConfig p.2 p.1)) (particleEnergy s p.1) e).trans
      (add_le_add_left hE _)
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left he hV,
      mul_le_mul he he (norm_nonneg _) hr]
  refine (lintegral_mono_ae hAE).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,lintegral_prod _ hFmeas.aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
  refine (add_le_add_left hE _).trans ?_
  exact le_of_eq (ENNReal.ofReal_add hK hC).symm

theorem sharedShiftLaw_terminal_test {s T r : ℝ} (hs : 0 < s) (hsd : s < d)
    (hT : 0 ≤ T) (_hr : 0 ≤ r)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] (R : Measure (Phase d)) [IsProbabilityMeasure R]
    (hR : ∀ᵐ u ∂R, ‖u‖ ≤ r) (hNC : ∀ᵐ Z ∂P, NoCollision Z)
    {φ : Pos d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L φ) (hB : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (i : Fin N) :
    (∫ Z, φ ((particlePath (odeField s 1) T Z ⟨T,hT,le_rfl⟩) i).1 ∂sharedShiftLaw P R) ≤
      (∫ Z, φ ((particlePath (odeField s 1) T Z ⟨T,hT,le_rfl⟩) i).1 ∂P) +
        (L:ℝ)*(1+T)*r := by
  have hS : IsProbabilityMeasure (sharedShiftLaw P R) := by
    unfold sharedShiftLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_shared_shift d N).aemeasurable).2 inferInstance
  let v : Config d N → ℝ := fun Z => φ (endFlow d N s T Z i).1
  have hv : Measurable v := hL.continuous.measurable.comp
    (measurable_fst.comp ((measurable_pi_apply i).comp (endFlow_measurable (Or.inl ⟨hs,hsd⟩) _)))
  have hI (Q : Measure (Config d N)) [IsProbabilityMeasure Q] : Integrable v Q :=
    Integrable.of_bound hv.aestronglyMeasurable 1 (ae_of_all _ fun Z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hB _).1]
      exact (hB _).2)
  have heq (Q : Measure (Config d N)) (hQ : ∀ᵐ Z ∂Q, NoCollision Z) :
      (∫ Z, φ ((particlePath (odeField s 1) T Z ⟨T,hT,le_rfl⟩) i).1 ∂Q) = ∫ Z, v Z ∂Q := by
    apply integral_congr_ae
    filter_upwards [hQ] with Z hZ
    unfold v
    rw [endFlow_eq_particlePath hs.le ⟨T,hT,le_rfl⟩ hZ]
  rw [heq _ (sharedShiftLaw_noCollision hNC R),heq _ hNC]
  let c := (L:ℝ)*(1+T)*r
  rw [sharedShiftLaw_eq_integral P R hv (hI _)]
  have hi (u : Phase d) : Integrable (fun Z => v (shiftConfig u Z)) P :=
    Integrable.of_bound (hv.comp (measurePreserving_shiftConfig u).measurable).aestronglyMeasurable 1
      (ae_of_all _ fun Z => by rw [Real.norm_eq_abs,abs_of_nonneg (hB _).1]; exact (hB _).2)
  have hu' : ∀ᵐ u ∂R, (∫ Z, v (shiftConfig u Z) ∂P) ≤ (∫ Z, v Z ∂P)+c := by
    filter_upwards [hR] with u hu
    have hvpt : ∀ᵐ Z ∂P, v (shiftConfig u Z) ≤ v Z+c := by
      filter_upwards [hNC] with Z hZ
      unfold v
      rw [endFlow_shiftConfig hs.le u hZ]
      have hh := hL.dist_le_mul (endFlow d N s T Z i).1 (shiftConfig (shiftAlong T u) (endFlow d N s T Z) i).1
      rw [Real.dist_eq,abs_sub_comm] at hh
      have hX : dist (endFlow d N s T Z i).1 (shiftConfig (shiftAlong T u) (endFlow d N s T Z) i).1 ≤ (1+T)*r := by
        rw [dist_comm,dist_eq_norm]
        change ‖(endFlow d N s T Z i).1 + (u.1+T • u.2)-(endFlow d N s T Z i).1‖ ≤ _
        rw [add_sub_cancel_left]
        have hF : ‖u.1‖ ≤ r := (norm_fst_le _).trans hu
        have hS : ‖u.2‖ ≤ r := (norm_snd_le _).trans hu
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hT]
        linarith [mul_le_mul_of_nonneg_left hS hT]
      have hvv := (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left hX L.coe_nonneg))
      dsimp only [c]
      linarith
    have hh := integral_mono_ae (hi u) ((hI P).add (integrable_const c)) hvpt
    change (∫ Z, v (shiftConfig u Z) ∂P) ≤ ∫ Z, v Z + c ∂P at hh
    rw [integral_add (hI P) (integrable_const c),integral_const,probReal_univ,one_smul] at hh
    exact hh
  have hU : Integrable (fun u => ∫ Z, v (shiftConfig u Z) ∂P) R := by
    have hM : AEStronglyMeasurable (fun p : Config d N × Phase d => v (shiftConfig p.2 p.1)) (P.prod R) :=
      (hv.comp (measurable_shared_shift d N)).aestronglyMeasurable
    have ht : Integrable (fun p : Config d N × Phase d => v (shiftConfig p.2 p.1)) (P.prod R) :=
      Integrable.of_bound hM 1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (hB _).1]; exact (hB _).2)
    exact ht.integral_prod_right
  have hh := integral_mono_ae hU (integrable_const _) hu'
  rwa [integral_const,probReal_univ,one_smul] at hh

end KineticRiesz.Impl.LaneH.SlowUltra
