module

public import KineticRiesz.LaneG.FailureTimeGen
public import KineticRiesz.LaneG.FailureSpeedLog

/-!
# th:failure, sub-chain (v), node Fv5b (`s = 0`): generic eq:time for eq:two, logarithmic case

Source l.5777-5806 (eq:time), l.6418-6427 ("in the logarithmic case, the moment estimate following
eq:vp"), l.115-120. The `s = 0` analogue of the staged `time_bound_eqTwoLaw` (`s > 0`): the speed
bound is Fv4c `sum_disp_le_log` (staged) on `[1-h, 1+h] ⊆ [-(1+h), 1+h]`, which needs an a.s. bound
`M` on the second spatial moment besides the energy bound `G`.

Provenance: the proof is copied from lane G's staged `time_bound_eqTwoLaw` (LaneG.FailureTimeGen)
by Workers/G/tools/mk_timelog.py, with `s := 0` and the speed step replaced. UNCONDITIONAL.
Consumer: Fv5d (I5-T for `s = 0`, pairs).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal

variable {d N : ℕ}

/-- **Fv5b, `s = 0`, UNCONDITIONAL.** -/
theorem time_bound_eqTwoLaw_log {lam h G M : ℝ} {L : NNReal} (hd : 2 ≤ d) (hlam : 0 < lam) (hh : 0 ≤ h) (hN : 0 < N)
    (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ Z ∂μ, NoCollision Z ∧ groupEnergy 0 (lam / N) Z ≤ G ∧ ∑ i, ‖(Z i).1‖ ^ 2 ≤ M)
    {φ : Pos d → ℝ} (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (srcS d x) ≤ 1)
    (hL : LipschitzWith L φ) :
    (∀ᵐ Z ∂(eqTwoLaw (srcS d) μ (exactFlowAt (odeField 0 lam) (-h) h (-h))
        (exactFlowAt (odeField 0 lam) (-h) h h)), SurvivesUniquelyOn (odeField 0 lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField 0 lam) 1 Z timeOne)
        (eqTwoLaw (srcS d) μ (exactFlowAt (odeField 0 lam) (-h) h (-h))
          (exactFlowAt (odeField 0 lam) (-h) h h)) ∧
      ∀ i : Fin N, ∫ Z, φ ((particlePath (odeField 0 lam) 1 Z timeOne) i).1
          ∂(eqTwoLaw (srcS d) μ (exactFlowAt (odeField 0 lam) (-h) h (-h))
            (exactFlowAt (odeField 0 lam) (-h) h h)) ≤
        1 / 2 + L * h * (Real.sqrt (2 * N * (max G 0 + lam * ((M + 2 * max G 0 / (1 + 2 * lam)) *
          Real.exp ((1 + 2 * lam) * (1 + h))))) / N) := by
  have hs0 : (0 : ℝ) ≤ 0 := le_rfl
  have hsd : (0 < (0 : ℝ) ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) := Or.inr ⟨rfl, hd⟩
  set F := odeField (d := d) (N := N) 0 lam
  set Φm := exactFlowAt F (-h) h (-h)
  set Φp := exactFlowAt F (-h) h h
  set P := eqTwoLaw (srcS d) μ Φm Φp
  obtain ⟨Φ, -, hΦm, hΦeq, -⟩ := failure_liouville_I2 d N 0 lam h hsd hlam hh
  -- the branch maps agree with the global flow and with the measurable I2 flow
  have hbr : ∀ Z : Config d N, NoCollision Z → ∃ w : ℝ → Config d N, w 0 = Z ∧
      (∀ t, NoCollision (w t) ∧ HasDerivAt w (F (w t)) t) ∧
      Φm Z = w (-h) ∧ Φp Z = w h ∧ Φm Z = Φ (-h) Z ∧ Φp Z = Φ h Z := by
    intro Z hZ
    obtain ⟨w, hw0, hw⟩ := exists_global_flow hs0 hlam hZ
    have hwI : IsCFSolutionIcc F (-h) h Z w :=
      ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
    have hm := exactFlowAt_eq hs0 hh hw0 hw (show -h ∈ Icc (-h) h from ⟨le_rfl, by linarith⟩)
    have hp := exactFlowAt_eq hs0 hh hw0 hw (show h ∈ Icc (-h) h from ⟨by linarith, le_rfl⟩)
    refine ⟨w, hw0, hw, hm, hp, ?_, ?_⟩
    · rw [show Φm Z = _ from hm, hΦeq Z w hwI (-h) ⟨le_rfl, by linarith⟩]
    · rw [show Φp Z = _ from hp, hΦeq Z w hwI h ⟨by linarith, le_rfl⟩]
  have hAEm : AEMeasurable Φm μ :=
    (hΦm (-h)).aemeasurable.congr (hμ.mono fun Z hZ => (hbr Z hZ.1).choose_spec.2.2.2.2.1.symm)
  have hAEp : AEMeasurable Φp μ :=
    (hΦm h).aemeasurable.congr (hμ.mono fun Z hZ => (hbr Z hZ.1).choose_spec.2.2.2.2.2.symm)
  -- a.e. collision-free under P
  have hU : MeasurableSet {Z : Config d N | NoCollision Z} := (isOpen_noCollision d N).measurableSet
  have hPU : ∀ᵐ Z ∂P, Z ∈ {Z : Config d N | NoCollision Z} := by
    refine eqTwoLaw_ae_mem (srcS d) μ hAEm hAEp hU (fun Z σ => noCollision_comp_perm σ) ?_ ?_
    · filter_upwards [hμ] with Z hZ
      obtain ⟨w, -, hw, hm, -⟩ := hbr Z hZ.1
      show NoCollision (Φm Z)
      rw [hm]; exact (hw _).1
    · filter_upwards [hμ] with Z hZ
      obtain ⟨w, -, hw, -, hp, -⟩ := hbr Z hZ.1
      show NoCollision (fun l => ((srcS d (Φp Z l).1), srcS d (Φp Z l).2))
      rw [hp]; exact noCollision_linIso (srcS d) (hw _).1
  refine ⟨hPU.mono fun Z hZ => survivesUniquelyOn_lam hs0 hlam hZ, ?_, fun i => ?_⟩
  · have h1 := (continuousOn_particlePath_lam (d := d) (N := N) hs0 hlam).aemeasurable (μ := P) hU
    rwa [Measure.restrict_eq_self_of_ae_mem hPU] at h1
  · have hΨ : ∀ (Z : Config d N) (σ : Equiv.Perm (Fin N)),
        particlePath F 1 (Z ∘ σ) timeOne = particlePath F 1 Z timeOne ∘ σ := fun Z σ =>
      particlePath_comp_perm (pairField_equivariant (lam / N) (rieszForce 0)) 1 Z σ timeOne
    have hb : 0 ≤ 1 / 2 + (L : ℝ) * h * (Real.sqrt (2 * N * (max G 0 + lam * ((M + 2 * max G 0 / (1 + 2 * lam)) *
          Real.exp ((1 + 2 * lam) * (1 + h))))) / N) := by positivity
    refine integral_eqTwoLaw_le hN (srcS d) μ hAEm hAEp (fun Z => particlePath F 1 Z timeOne) hΨ
      (fun x => (hφb x).1) hb ?_ i
    filter_upwards [hμ] with Z hZ
    obtain ⟨w, hw0, hw, hm, hp, -⟩ := hbr Z hZ.1
    have ex : particlePath F 1 (Φm Z) timeOne = w (1 + -h) := by
      rw [hm]; exact particlePath_shift hs0 hw (-h) timeOne
    have ey : particlePath F 1 (fun l => ((srcS d (Φp Z l).1), srcS d (Φp Z l).2)) timeOne =
        fun l => (srcS d (w (1 + h) l).1, srcS d (w (1 + h) l).2) := by
      rw [hp]; exact particlePath_linIso_shift (srcS d) hs0 hw h timeOne
    simp only [ex, ey]
    refine (eqTime_pointwise hN (srcS d) hφS hL (fun j => (w (1 + -h) j).1)
      (fun j => (w (1 + h) j).1)).trans ?_
    have hdisp := sum_disp_le_log hlam hw (a := 1 + -h) (b := 1 + h) (T := 1 + h) (by linarith)
      (by linarith) le_rfl
    rw [hw0] at hdisp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hE : max (groupEnergy 0 (lam / N) Z) 0 ≤ max G 0 := max_le_max hZ.2.1 le_rfl
    have hsq : Real.sqrt (2 * N * (max (groupEnergy 0 (lam / N) Z) 0 + lam *
        ((∑ i, ‖(Z i).1‖ ^ 2 + 2 * max (groupEnergy 0 (lam / N) Z) 0 / (1 + 2 * lam)) *
          Real.exp ((1 + 2 * lam) * (1 + h))))) ≤ Real.sqrt (2 * N * (max G 0 + lam * ((M + 2 * max G 0 / (1 + 2 * lam)) *
          Real.exp ((1 + 2 * lam) * (1 + h))))) := by
      gcongr
      · exact hZ.2.2
    have hsum : (N : ℝ)⁻¹ * ∑ j, ‖(w (1 + h) j).1 - (w (1 + -h) j).1‖ ≤
        (N : ℝ)⁻¹ * (2 * h * Real.sqrt (2 * N * (max G 0 + lam * ((M + 2 * max G 0 / (1 + 2 * lam)) *
          Real.exp ((1 + 2 * lam) * (1 + h)))))) := by
      refine mul_le_mul_of_nonneg_left (hdisp.trans ?_) (inv_nonneg.2 hNr.le)
      have : (1 + h) - (1 + -h) = 2 * h := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
    calc 1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * ∑ j, ‖(w (1 + h) j).1 - (w (1 + -h) j).1‖)
        ≤ 1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * (2 * h * Real.sqrt (2 * N * (max G 0 + lam * ((M + 2 * max G 0 / (1 + 2 * lam)) *
          Real.exp ((1 + 2 * lam) * (1 + h))))))) := by
          gcongr
      _ = 1 / 2 + (L : ℝ) * h * (Real.sqrt (2 * N * (max G 0 + lam * ((M + 2 * max G 0 / (1 + 2 * lam)) *
          Real.exp ((1 + 2 * lam) * (1 + h))))) / N) := by
          field_simp

end KineticRiesz.Impl.LaneG.Failure
