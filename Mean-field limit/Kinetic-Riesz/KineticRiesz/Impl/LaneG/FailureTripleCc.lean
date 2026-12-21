module

public import KineticRiesz.Impl.LaneG.FailureParamSmooth
public import KineticRiesz.LaneG.FailureNearFieldMean
public import KineticRiesz.Impl.LaneG.FailEntTripleDens
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity

/-!
# th:failure, F20 (d = 1): `f°` is a `C_c^∞` probability density for triples (lane G)

`failF δ s (x, v) = rC |x| · (1/3) Σ_a ∫ rP |v - U₋(Y)_a| χ(Y) dY` (`d = 1`). Under `IsFailData` and `IsFailData1Reg`
(continuity of `U₋` on `tsupport χ`): nonnegativity and total mass `1` are `failF_triple_isProbDensity_of_reg`, continuity and
compact support `failF_one_facts`, and smoothness is `ParamSmooth.contDiff_integral_smul_sub` applied to the smooth
compactly supported `ψ(w) = rP |w|` and the weighted pushforward `χ dY ↦ U₋(Y)_a` (the law of `U₋` need not be absolutely
continuous). Unconditional (premises `IsFailData`, `IsFailData1Reg` only). Consumer: the `d = 1` F20 assembly
(`th_failure_triples_of_subchains`, `failure_cont_of_lemLocal` hypotheses `hfc`). Author G; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG

theorem isCcProbDensity_failF_triple {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hreg : IsFailData1Reg 1 s δ) : IsCcProbDensity (failF δ s) := by
  have hprob := KineticRiesz.Impl.LaneG.FailEnt.failF_triple_isProbDensity_of_reg (d := 1) (s := s)
    (δ := δ) rfl hδ hreg
  have : IsFiniteMeasureOnCompacts (volume : Measure (Config 1 2)) := by
    rw [volume_pi]; exact Measure.pi.isFiniteMeasureOnCompacts _
  obtain ⟨hcont, R, -, hR⟩ := failF_one_facts hδ hreg
  obtain ⟨hρC, hρP, hrCs, hrPs, hrCpos, hrC0, hrPpos, hrP0, -, -, -, htri, -⟩ := hδ
  obtain ⟨hχs, hχ0, -, hχc, -⟩ := htri rfl
  have hχ : Continuous δ.χ := hχs.continuous
  -- compact support
  have hcs : HasCompactSupport (failF δ s) := by
    refine HasCompactSupport.intro (K := Metric.closedBall (0 : Pos 1) R ×ˢ Metric.closedBall (0 : Pos 1) R)
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) fun z hz => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := hR z hne
    exact hz ⟨by rwa [Metric.mem_closedBall, dist_zero_right], by rwa [Metric.mem_closedBall, dist_zero_right]⟩
  -- smoothness
  have hψc : HasCompactSupport (fun w : Pos 1 => δ.rP ‖w‖) := by
    refine HasCompactSupport.intro (K := Metric.closedBall (0 : Pos 1) δ.ρP) (isCompact_closedBall _ _)
      fun w hw => ?_
    refine hrP0 w ?_
    by_contra h
    exact hw (by rw [Metric.mem_closedBall, dist_zero_right]; exact (not_le.1 h).le)
  have hbd : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j (fun w : Pos 1 => δ.rP ‖w‖) x‖ ≤ C := fun j => by
    obtain ⟨C, -, hC⟩ := hψc.exists_bound_iteratedFDeriv hrPs j
    exact ⟨C, hC j le_rfl⟩
  have hint : Integrable δ.χ (volume.restrict (tsupport δ.χ)) :=
    (hχ.integrable_of_hasCompactSupport hχc).restrict
  have hΦ : ∀ a : Fin 3, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun v : Pos 1 => ∫ Y, δ.rP ‖v - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) := by
    intro a
    have hu : AEStronglyMeasurable (fun Y : Config 1 2 => tripleU s (meanZeroLift Y) a)
        (volume.restrict (tsupport δ.χ)) :=
      ((hreg a).aestronglyMeasurable (isClosed_tsupport _).measurableSet)
    rw [contDiff_infty]
    intro n
    have hn := KineticRiesz.Impl.LaneG.ParamSmooth.contDiff_integral_smul_sub hint hu n hrPs hbd
    have e : (fun v : Pos 1 => ∫ Y, δ.rP ‖v - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) =
        fun v : Pos 1 => ∫ Y in tsupport δ.χ, δ.χ Y • δ.rP ‖v - tripleU s (meanZeroLift Y) a‖ := by
      funext v
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport δ.χ) (fun Y hY => by
        rw [image_eq_zero_of_notMem_tsupport hY, mul_zero])]
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      simp only [smul_eq_mul]
      ring
    rw [e]
    exact hn
  have hform : failF δ s = fun z : Phase 1 => δ.rC ‖z.1‖ *
      ((3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) := by
    funext z; rw [KineticRiesz.Impl.LaneC.FailIII.failF_one]
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (failF δ s) := by
    rw [hform]
    exact (hrCs.comp contDiff_fst).mul (contDiff_const.mul
      (ContDiff.sum fun a _ => (hΦ a).comp contDiff_snd))
  exact ⟨hsm, hcs, hprob.1, hprob.2.2⟩

end KineticRiesz.Impl.LaneG.Failure
