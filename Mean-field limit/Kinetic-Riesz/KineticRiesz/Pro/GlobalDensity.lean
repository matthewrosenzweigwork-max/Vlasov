module

public import KineticRiesz.Pro.GlobalCoordinates
public import KineticRiesz.Impl.LaneO.Packet.RhoCmMinus2

/-! # Pointwise density identity and low norms

The constants in the conclusion are chosen before the output time,
solution and smallness parameter. The identity is pointwise, so it
can be differentiated when estimating the last two derivatives.
-/

set_option autoImplicit false
public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set Metric MeasureTheory KineticRiesz
open KineticRiesz.Impl.LaneN.Packet (CkB CkBOn)
open KineticRiesz.Impl.LaneO.Packet (rho_C_m_minus_2 global_inverse density_formula)
open scoped ContDiff

variable {d : ℕ}

/-- A continuous density with the set integrals computed in P10 equals
the physical density in conformal variables everywhere. -/
theorem conformal_density_unique {s κ T t : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hT : 0 < T) {g : Phase d → ℝ} (hg : IsProbDensity g)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ g 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ)
    (ht : t ∈ Icc 0 T) {H : Pos d → ℝ} (hH : Continuous H) (hi : Integrable H)
    (hlaw : ∀ S : Set (Pos d), MeasurableSet S →
      ∫ p in (packetY Φ t) ⁻¹' S, g (packetShear p) = ∫ y in S, H y) :
    spatialDensity (scaleDatum ((1+t)⁻¹) (f t)) = H := by
  have hl := conformal_density_law hs hT hg hf hΦ ht
  have hmass : ∫ y, spatialDensity (scaleDatum ((1+t)⁻¹) (f t)) y = 1 := by
    have hu := hl univ MeasurableSet.univ
    have hshear : MeasurePreserving (packetShear (d := d)) volume volume :=
      measurePreserving_prod_add volume volume
    rw [preimage_univ, Measure.restrict_univ, Measure.restrict_univ,
      hshear.integral_comp packetShear.measurableEmbedding g, hg.2.2] at hu
    exact hu.symm
  have hc : Continuous (spatialDensity (f t)) := by
    have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i : Icc (0:ℝ) T, ∀ z,
        ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := by
      intro k L
      obtain ⟨C, hC⟩ := hf.decay k L
      exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
    exact ((KineticRiesz.Impl.LaneD.SpatialDecay.decayAll_spatialDensity
      (φ := fun i : Icc (0:ℝ) T => f i) (fun i =>
        KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice i.2 hf.smooth) hdec 0).1 ⟨t,ht⟩).continuous
  have hc' : Continuous (spatialDensity (scaleDatum ((1+t)⁻¹) (f t))) := by
    simp_rw [show spatialDensity (scaleDatum ((1+t)⁻¹) (f t)) =
      (fun y => (((1+t)⁻¹)^d)⁻¹ * spatialDensity (f t) (((1+t)⁻¹)⁻¹ • y)) from
      funext (spatialDensity_scaleDatum _ _)]
    exact continuous_const.mul (hc.comp (continuous_const_smul (((1+t)⁻¹)⁻¹)))
  exact Measure.eq_of_ae_eq (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (integrable_of_integral_eq_one hmass) hi (fun S hS _ => (hl S hS).symm.trans (hlaw S hS))) hc' hH


#print axioms conformal_density_unique

end KineticRiesz.Impl.LaneH.Packet
