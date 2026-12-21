module

public import KineticRiesz.Impl.LaneA.LemEstConj
public import KineticRiesz.Impl.LaneA.ThClassCube
public import KineticRiesz.Impl.LaneA.ThClassKernelMoment

/-! Centering the angular kernel gives the ordinary Riesz field for a
rotation-invariant reference density. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneE.X5a
open ThClassStrip ThClassCube
variable {d q : ℕ}

lemma integral_rotated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (hq : 2 * q ≤ d) (g : Phase d → E) (hgm : Measurable g) (hgi : Integrable g) :
    ∫ z, (∫ α in tbox q, g (rotME q hq α z)) =
      (2 * Real.pi) ^ q • ∫ z, g z := by
  let F := fun w : (Fin q → ℝ) × Phase d => g (rotME q hq w.1 w.2)
  have hrot : Measurable (fun w : (Fin q → ℝ) × Phase d => rotME q hq w.1 w.2) := by
    simp only [rotME_apply, phaseRotation]
    have hm := (ThClass.continuous_planeRotation_joint q hq).measurable
    have ha : Measurable (fun w : (Fin q → ℝ) × Phase d => (w.1, w.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hb : Measurable (fun w : (Fin q → ℝ) × Phase d => (w.1, w.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have ha' := hm.comp ha
    have hb' := hm.comp hb
    exact ha'.prodMk hb'
  have hF : Measurable F := hgm.comp hrot
  have hc : IsCompact (tbox q) := by
    rw [tbox, Set.pi_univ_Icc]; exact isCompact_Icc
  let : IsFiniteMeasure (volume.restrict (tbox q)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hc.measure_lt_top⟩
  have hFi : Integrable F ((volume.restrict (tbox q)).prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨ae_of_all _ fun α =>
      (measurePreserving_rotME q hq α).integrable_comp_of_integrable hgi, ?_⟩
    have heq (α) : (∫ z, ‖F (α, z)‖) = ∫ z, ‖g z‖ :=
      (measurePreserving_rotME q hq α).integral_comp' (fun z => ‖g z‖)
    simp_rw [heq]
    exact integrable_const _
  rw [← integral_integral_swap (f := fun α z => g (rotME q hq α z)) hFi]
  have heq (α) : (∫ z, g (rotME q hq α z)) = ∫ z, g z :=
    (measurePreserving_rotME q hq α).integral_comp' g
  simp_rw [heq]
  rw [setIntegral_const, volume_real_tbox]

theorem angular_mean (hd : 1 ≤ d) (hq : 2 * q ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (hsd : s + 1 < d) {f : Phase d → ℝ} (hf : Measurable f)
    (hinv : ∀ α z, f (phaseRotation q hq α z) = f z) {M V : ℝ} (hm : ∀ y, |f y| ≤ M)
    (hv : ∀ y, f y ≠ 0 → ‖y‖ ≤ V) (x : Pos d) :
    ∫ y, angAvgForce s q hq x y.1 ∂densMeas f =
      ∫ y, rieszForce s (x - y.1) ∂densMeas f := by
  let g := fun z : Phase d => max (f z) 0 • rieszForce s (x - z.1)
  have hgm : Measurable g := (hf.max measurable_const).smul
    ((measurable_rieszForce s).comp (measurable_const.sub measurable_fst))
  have hgi : Integrable g := integrable_phase_kernel hd hs hsd (hf.max measurable_const)
    (A := M) (R := V) (fun z => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hm z)) ((abs_nonneg _).trans (hm z)))
    (fun z hz => hv _ fun h => hz (by simp [h])) x
  have heq (y : Phase d) : max (f y) 0 • angAvgForce s q hq x y.1 =
      ((2 * Real.pi) ^ q)⁻¹ • ∫ α in tbox q, g (rotME q hq α y) := by
    simp only [g, rotME_apply, hinv]
    simp only [angAvgForce, phaseRotation, tbox]
    rw [integral_smul, smul_comm]
  rw [integral_densMeas_kernel hf]
  unfold densMeas
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', heq]
  rw [integral_smul, integral_rotated hq g hgm hgi, inv_smul_smul₀ (by positivity)]

end KineticRiesz.Pro.Class
