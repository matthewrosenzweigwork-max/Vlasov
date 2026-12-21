module

public import KineticRiesz.Impl.LaneH.Packet.MomentId
public import KineticRiesz.Impl.LaneH.Packet.FreeRlim
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scattering velocities and the second-moment identity

Packet proof, lines 7592–7616. For a smooth global solution, we use the
uncoupled force bound with the original time variable. The velocity error
is bounded uniformly over all of phase space by the integral of a single
scalar majorant over a half-line. Only the velocity bound needs compact
support. The argument at negative times reverses both the datum and the
flow, with no symmetry assumption.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Filter Topology KineticRiesz
open KineticRiesz.LaneA.LocalUniq
  (vflip vflip_apply vflip_vflip isSmoothRieszSol_rev rieszFieldSmooth_vflip)

variable {d : ℕ} {s κ C : ℝ}
  {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem integrableOn_packet_dom (hs : 0 < s) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C * (1 + t) ^ (-(1 + s))) (Ioi (0 : ℝ)) := by
  have h := (integrableOn_dom s hs).const_mul (C / 2)
  change Integrable _ _
  exact h.congr (Eventually.of_forall (fun t => by dsimp; ring))

/-- The forward error bound is independent of the initial point. -/
theorem forward_velocity_limits (hs : 0 < s) (hsd : s < d)
    (hf : ∀ T : ℝ, 0 < T → IsSmoothRieszSol s κ f₀ 0 T f)
    (hΦ : ∀ T : ℝ, 0 < T → IsSmoothCharFlow s κ f 0 T Φ)
    (hF : ∀ t ≥ (0 : ℝ), ∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ C * (1 + t) ^ (-(1 + s))) :
    ∃ U : Phase d → Pos d, Continuous U ∧
      TendstoUniformly (fun t z => (Φ t z).2) U atTop ∧
      ∀ z, ∀ t ≥ (0 : ℝ), ‖(Φ t z).2‖ ≤ ‖z.2‖ +
        ∫ u in Ioi (0 : ℝ), (‖κ‖ * C) * (1 + u) ^ (-(1 + s)) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  let A (z : Phase d) (u : ℝ) := κ • rieszFieldSmooth s (f u) (Φ u z).1
  let g (u : ℝ) := (‖κ‖ * C) * (1 + u) ^ (-(1 + s))
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := integrableOn_packet_dom hs _
  have hAg (z : Phase d) (u : ℝ) (hu : 0 ≤ u) : ‖A z u‖ ≤ g u := by
    unfold A g
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF u hu _) (norm_nonneg κ)
  have hAc (z : Phase d) (T : ℝ) (hT : 0 < T) : ContinuousOn (A z) (Icc (0 : ℝ) T) :=
    ((continuous_const (y := κ)).continuousOn).smul (force_along_cont0 hs' hT (hf T hT) (hΦ T hT) z)
  have hAi (z : Phase d) : IntegrableOn (A z) (Ioi (0 : ℝ)) := by
    have h : ContinuousOn (A z) (Ioi (0 : ℝ)) := by
      intro t ht
      have ht' : 0 < t := ht
      have hT : 0 < t + 1 := by linarith
      exact ((hAc z (t + 1) hT t ⟨ht'.le, by linarith⟩).continuousAt
        (Icc_mem_nhds ht' (by linarith))).continuousWithinAt
    exact hg.mono' (h.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
        fun u hu => hAg z u (le_of_lt hu)))
  have hFTC (z : Phase d) (t : ℝ) (ht : 0 ≤ t) :
      ∫ u in (0 : ℝ)..t, A z u = (Φ t z).2 - z.2 := by
    have hT : 0 < t + 1 := by linarith
    obtain ⟨_, _, _, _, _, h0, hd⟩ := flowPackage hs' hT (hf _ hT) (hΦ _ hT)
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (t + 1) := Icc_subset_Icc le_rfl (by linarith)
    have hc : ContinuousOn (fun u => Φ u z) (Icc (0 : ℝ) t) :=
      fun u hu => (hd z u (hsub hu)).continuousWithinAt.mono hsub
    have hder : ∀ u ∈ Ioo (0 : ℝ) t, HasDerivAt (fun v => (Φ v z).2) (A z u) u := by
      intro u hu
      have h1 := (hd z u (hsub ⟨hu.1.le, hu.2.le⟩)).hasDerivAt
        (Icc_mem_nhds hu.1 (by linarith [hu.2]))
      exact (hasFDerivAt_snd (𝕜 := ℝ) (p := Φ u z)).comp_hasDerivAt u h1
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (continuous_snd.comp_continuousOn hc) hder ((hAc z _ hT).mono hsub |>.intervalIntegrable_of_Icc ht)
    simpa only [Function.comp_apply, h0] using key
  let U (z : Phase d) := z.2 + ∫ u in Ioi (0 : ℝ), A z u
  have hU : TendstoUniformly (fun t z => (Φ t z).2) U atTop := by
    refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
    have htail : Tendsto (fun t => ∫ u in Ioi t, g u) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    filter_upwards [htail.eventually (gt_mem_nhds hε), eventually_ge_atTop (0 : ℝ)] with t ht ht0 z
    have htailA := intervalIntegral.integral_interval_add_Ioi (hAi z)
      ((hAi z).mono_set (Ioi_subset_Ioi ht0))
    rw [hFTC z t ht0] at htailA
    rw [dist_eq_norm, show U z - (Φ t z).2 = ∫ u in Ioi t, A z u by
      unfold U
      rw [← htailA]
      abel]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hg.mono_set (Ioi_subset_Ioi ht0)) ?_) ht
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun u hu => hAg z u (ht0.trans (le_of_lt hu)))
  have hcont : ∀ᶠ t in atTop, Continuous (fun z => (Φ t z).2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact continuous_snd.comp (flow_mp hs' ht (hf _ ht) (hΦ _ ht) t ⟨ht.le, le_rfl⟩).1
  refine ⟨U, hU.continuous hcont.frequently, hU, fun z t ht => ?_⟩
  have h1 : ‖(Φ t z).2 - z.2‖ ≤ ∫ u in Ioi (0 : ℝ), g u := by
    rw [← hFTC z t ht, intervalIntegral.integral_of_le ht]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_set (hAi z).norm (Eventually.of_forall fun u => norm_nonneg _)
      (Eventually.of_forall fun u hu => hu.1)).trans ?_
    exact integral_mono_ae (hAi z).norm hg ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun u hu => hAg z u (le_of_lt hu)))
  exact (norm_le_norm_add_norm_sub' (Φ t z).2 z.2).trans (add_le_add_right h1 _)

#print axioms integrableOn_packet_dom
#print axioms forward_velocity_limits

end KineticRiesz.Impl.LaneH.Packet
end
