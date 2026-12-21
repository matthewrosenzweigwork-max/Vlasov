module

public import KineticRiesz.Pro.ThMainTrack

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF KineticRiesz.LaneG MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneA.ThClassPathMeas

theorem pos_deriv {d : ℕ} {s T : ℝ} {f : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ) (z : Phase d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => (Φ u z).1) (Φ t z).2 (Icc 0 T) t := by
  let v := fun u : ℝ => (Φ (projIcc 0 T hT.le u) z).2
  have hc : Continuous v := (hΦ.flow_continuous.comp_continuous
    ((continuous_subtype_val.comp (continuous_projIcc : Continuous (projIcc 0 T hT.le))).prodMk (continuous_const (y := z)))
    (fun u => ⟨(projIcc 0 T hT.le u).property, mem_univ z⟩)).snd
  have hv (u : ℝ) (hu : u ∈ Icc 0 T) : v u = (Φ u z).2 := by
    simp [v, projIcc_of_mem hT.le hu]
  have he (u : ℝ) (hu : u ∈ Icc 0 T) : (Φ u z).1 = z.1 + ∫ a in (0:ℝ)..u, v a := by
    rw [Impl.IntFlow.eq_fst hΦ.field_integrable hΦ.flow_eq z hu]
    refine congrArg (z.1 + ·) (intervalIntegral.integral_congr fun a ha => ?_)
    rw [uIcc_of_le hu.1] at ha
    exact (hv a ⟨ha.1,ha.2.trans hu.2⟩).symm
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [← hv t ht]
  exact (hd.const_add z.1).hasDerivWithinAt.congr (fun u hu => he u hu) (he t ht)

private theorem cont_smul (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := by infer_instance

theorem position_le {d N : ℕ} {s T : ℝ} {f : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hs : 0 ≤ s) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ) (hN : 0 < N)
    (Z : Config d N) (hZ : NoCollision Z) {B : ℝ}
    (hB : ∀ t : Icc (0:ℝ) T, (N : ℝ)⁻¹ * ∑ i,
      ‖(particlePath (odeField s 1) T Z t i).2 - (Φ t (Z i)).2‖ ^ 2 ≤ B)
    (t : Icc (0:ℝ) T) : (N:ℝ)⁻¹ * ∑ i,
      (‖(particlePath (odeField s 1) T Z t i).1 - (Φ t (Z i)).1‖ ^ 2 +
      ‖(particlePath (odeField s 1) T Z t i).2 - (Φ t (Z i)).2‖ ^ 2) ≤ (1+T^2) * B := by
  have hc : (0:ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨w, hw0, hw⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d N)
    (contDiffOn_pairField_riesz (1 / (N : ℝ)) s) (x₀ := Z) hZ (fun U _ => by
      obtain ⟨K, hK, hKU, hb⟩ := apriori_unif hs hc (groupEnergy s (1 / (N : ℝ)) Z)
        ‖Impl.LaneG.Failure.posPart Z‖ U
      exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol =>
        hb γ a b h1 h2 h3 h4 (by rw [h5]) (by rw [h5]) hsol⟩)
  have hw' : IsCFSolution (odeField s 1) T Z w :=
    ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
  obtain ⟨CK, -, hK⟩ := kernelBounds_rieszForce (d := d) hs
  have hp (t : Icc (0:ℝ) T) : particlePath (odeField s 1) T Z t = w t := particlePath_eq_of_isCFSolution
    (1 / (N : ℝ)) (contDiffOn_rieszForce s) hK hs hw' t
  letI := cont_smul (PiLp 2 (fun _ : Fin N => Pos d))
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => Pos d)).symm.toContinuousLinearMap
  let X := fun u => L (fun i => (w u i).1 - (Φ u (Z i)).1)
  let V := fun u => L (fun i => (w u i).2 - (Φ u (Z i)).2)
  have hder : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt X (V u) (Icc 0 T) u := by
    intro u hu
    refine L.hasFDerivAt.comp_hasDerivWithinAt u (f := fun a i => (w a i).1 - (Φ a (Z i)).1)
      (f' := fun i => (w u i).2 - (Φ u (Z i)).2) (hasDerivWithinAt_pi.2 fun i => ?_)
    exact ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u
      (hasDerivWithinAt_pi.1 (hw'.2.2 u hu) i)).sub (pos_deriv hT hΦ (Z i) hu)
  have h0 : X 0 = 0 := by
    have hz := Impl.IntFlow.flow_zero hΦ.field_integrable hΦ.flow_eq
    simp [X, hw0, fun z => hz z hT.le]
    exact L.map_zero
  have hn : (0:ℝ) < N := by positivity
  have hv (u : ℝ) (hu : u ∈ Icc 0 T) : ‖V u‖ ^ 2 ≤ N * B := by
    have hb := hB ⟨u,hu⟩
    rw [hp, inv_mul_le_iff₀ hn] at hb
    rw [PiLp.norm_sq_eq_of_L2]; exact hb
  have hnon := (sq_nonneg _).trans (hv t t.2)
  have hbd : ∀ u ∈ Ico (0:ℝ) T, ‖V u‖ ≤ Real.sqrt (N * B) :=
    fun u hu => Real.le_sqrt_of_sq_le (hv u (Ico_subset_Icc_self hu))
  have hpos := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd t t.2
  rw [h0, sub_zero, sub_zero] at hpos
  have hx := pow_le_pow_left₀ (norm_nonneg _) (hpos.trans
    (mul_le_mul_of_nonneg_left t.2.2 (Real.sqrt_nonneg _))) 2
  rw [mul_pow,Real.sq_sqrt hnon] at hx
  rw [hp, Finset.sum_add_distrib, inv_mul_le_iff₀ hn]
  have h : ‖X t‖^2 + ‖V t‖^2 ≤ N * ((1+T^2)*B) := by linarith only [hx,hv t t.2]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h
  exact h

#print axioms position_le
