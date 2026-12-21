module

public import KineticRiesz.Impl.LaneE.X5cBootZero
public import KineticRiesz.Impl.LaneE.X5cTimeLip
public import KineticRiesz.Impl.LaneE.X5cBootAux

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Filter Metric Topology
open KineticRiesz KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal
variable {d : ℕ}

noncomputable def unitConst (d : ℕ) (s : ℝ) (R : ℝ≥0) (Λ : ℝ) : ℝ :=
  (Λ + 0) * innerC d s 1 +
    (0 + interpConst d (Λ + 0) * (1 + 1 ^ ((1 : ℝ) / (d + 1)))) * outerC d s 1 +
    8 * superB d s R 1 / 1

/-- The X5c initial unit-scale bound, with the inverse flow at the actual time
rather than time zero. Its constant depends on a bound for the transported
velocity-slice seminorm, not on the size of the compact support. -/
theorem unit_at_time (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hsd2 : (d : ℝ) - 2 < s) {R L B : ℝ≥0} {ΛF : ℝ≥0∞} (hΛF : ΛF ≠ ⊤)
    {Λρ : ℝ} (hΛρ : 0 ≤ Λρ) {μ : Phase d → ℝ} {T : ℝ}
    {Φ : ℝ → Phase d → Phase d} (h : IsRieszCharSol s μ T Φ)
    (hμ0 : ∀ z, 0 ≤ μ z) (hμi : Integrable μ) (hμm : Measurable μ)
    (hM : (volume.withDensity fun z => ENNReal.ofReal (μ z)) univ ≤ ((1 : ℝ≥0) : ℝ≥0∞))
    (hsupμ : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (μ z)) < ⊤)
    (hlipμ : (∑' ν, KineticRiesz.Impl.IntFlow.slabLip μ ν) ≤ ΛF)
    (hR : ∀ u ∈ Icc (0 : ℝ) T, (pushDensity μ Φ u).map Prod.fst ≤ (R : ℝ≥0∞) • volume)
    (hL : ∀ u ∈ Icc (0 : ℝ) T,
      LipschitzWith L (rieszField s ((pushDensity μ Φ u).map Prod.fst)))
    (hB : ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖rieszField s ((pushDensity μ Φ u).map Prod.fst) y‖ ≤ B)
    (hBmax : (B : ℝ) ≤ superB d s R 1)
    (hΛbound : lipVBound d ΛF L B T ≤ Λρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x x' : Pos d) (hxx : ‖x - x'‖ ≤ 1) :
    ‖rieszField s ((pushDensity μ Φ t).map Prod.fst) x -
      rieszField s ((pushDensity μ Φ t).map Prod.fst) x'‖ ≤
      (unitConst d s R Λρ).toNNReal * ‖x - x'‖ := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  have hsd2' : (d : ℝ) < s + 2 := by linarith
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h y
  obtain ⟨Ψ, _, hΨ, _⟩ := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hL hB hmeas
    h.field_integrable h.flow_eq t ht
  have hmapeq := LaneA.pushDensity_map_fst_eq hL hB hmeas h.field_integrable h.flow_eq ht hΨ
    hμm hμ0 hμi
  set ρ : Pos d → ℝ := fun y => ∫ v, μ (Ψ (y, v)) with hρdef
  have hlipρ : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ y - ρ y'| ≤ Λρ * ‖y - y'‖ := fun y y' hyy => by
    have h1 := X5d.abs_slice_sub_le_lipV hμ0 (ae_eq_refl μ) hsupμ (hlipμ.trans_lt hΛF.lt_top) hL hB
      h.field_integrable h.flow_eq ht hΨ hyy
    have h2 := (lipVConst_le_lipVBound hΛF hlipμ L B T).trans hΛbound
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => integral_nonneg fun v => hμ0 _
  have hρc : Continuous ρ := X5d.continuous_of_unitLip hlipρ
  have hρR : ∀ y, ρ y ≤ R := fun y =>
    N6.le_of_withDensity_le hρc (by rw [← hmapeq]; exact hR t ht) y
  have hU : volume.withDensity (fun y => ENNReal.ofReal (ρ y)) univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [← hmapeq]
    exact X5d.pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h ht).measurable hM
  have hρi : Integrable ρ := X5d.integrable_of_withDensity_univ hρ0 hρc.measurable hU
  have hL1 : ∫ y, |ρ y - (fun _ : Pos d => (0 : ℝ)) y| ≤ 1 := by
    have e : (fun y => |ρ y - (fun _ : Pos d => (0 : ℝ)) y|) = ρ := by
      funext y; simp only [sub_zero, abs_of_nonneg (hρ0 y)]
    rw [e, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hρ0)
      hρc.measurable.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hU
    simpa using hU
  have hQ : ∀ z, ‖rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) z -
      rieszField s (volume.withDensity fun y => ENNReal.ofReal ((fun _ : Pos d => (0 : ℝ)) y)) z‖ ≤
        superB d s R 1 := fun z => by
    rw [X5c.rieszField_zero_dens, sub_zero, ← hmapeq]
    exact (hB t ht z).trans hBmax
  have hmain := superder_core hd1 hs0 hs1 hsd2' (ρ := ρ) (ρ' := fun _ => 0) (ρ'' := ρ) hρ0
    (fun _ => le_rfl) hρc.measurable measurable_const hρi (integrable_zero _ _ _) hρR
    (fun _ => R.2) hΛρ le_rfl hlipρ hlipρ (fun y y' _ => by simp) (G := 0) (fun y => by simp)
    (hρi.sub (integrable_zero _ _ _)) hL1 hQ one_pos hxx
  rw [X5c.rieszField_zero_dens, X5c.rieszField_zero_dens, sub_zero, sub_zero] at hmain
  rw [hmapeq]
  exact hmain.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (unitConst d s R Λρ)) (norm_nonneg _))

/-- Fixed numerical upper bound for the transported density seminorm, valid
whenever the force and Gronwall time increments do not exceed their bounds. -/
theorem lipVBound_short {Λ : ℝ≥0∞} {L B : ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hb : (B : ℝ) * T ≤ 1) (he : Real.exp ((max 1 L : ℝ≥0) * T) ≤ 2) :
    lipVBound d Λ L B T ≤
      2 * (Λ.toReal * (volume (closedBall (0 : Pos d) (Real.sqrt (∑ _i : Fin d, (4 : ℝ) ^ 2)))).toReal) := by
  unfold lipVBound
  refine mul_le_mul he (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) (by positivity) (by norm_num)
  refine ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono (closedBall_subset_closedBall ?_))
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

end KineticRiesz.Impl.LaneF.ContinuumUltra
