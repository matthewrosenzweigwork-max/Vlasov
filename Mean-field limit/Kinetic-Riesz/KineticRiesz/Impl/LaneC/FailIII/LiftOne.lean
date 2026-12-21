module

public import KineticRiesz.Impl.LaneC.FailIII.EndpointOne
public import KineticRiesz.Impl.LaneC.FailIII.Lift

/-!
# th:failure (iii), node Fiii4 (part 4d, D6): Fiii4-pos for triples (`d = 1`)

Source l.6372-6378, consumed at l.6455-6460 (`b_N`). The failLaw-a.e. lift of `endpoint_triple` (part 4d, D4)
with the lower bound `exists_failF_lower_one` (D5), as in part 4c (`fiii4_pos_two_le`): the internal law is the
push-forward of the `χ`-law along the continuous `tripleInt` (G), so `ae_centralLaw_map` (4c) applies; the
coordinates are a.e. in the level-`j` balls (`ae_cpLaw_ball`) and in `tsupport χ`.

`fiii4_pos_one`: the Fiii4-pos v2 conclusion for `d = 1`, with premises `0 < s < 1`, `IsFailData`,
`IsFailData1Reg` and `IsFailData1Disp` (the d = 1 instance of the v2 prefix). Distinct name; the export is 4e.
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

/-- Fiii4-pos for `d = 1` (triples). -/
theorem fiii4_pos_one {s : ℝ} (δ : FailData 1) (hs : 0 < s) (hs1 : s < 1) (hδ : IsFailData 1 s δ)
    (hReg : IsFailData1Reg 1 s δ) (hDisp : IsFailData1Disp s δ) :
    ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ᵐ Z ∂(failLaw δ s j lam n), ∀ i, b ≤ failF δ s (Z i) := by
  intro j lam hlam
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have hsr : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ s = 0 := Or.inl ⟨hs, by simpa using hs1⟩
  have hρC : 0 < δ.ρC := hδ.1
  have hρP : 0 < δ.ρP := hδ.2.1
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ'
  obtain ⟨hχs, -, -, hχc, -⟩ := htri rfl
  set G : Set (Phase 1) := closedBall (0 : Pos 1) (radOut j δ.ρC) ×ˢ
    cthickening (radOut j δ.ρP) (triUSet δ s) with hGdef
  obtain ⟨b, hb, hGb⟩ := exists_failF_lower_one hδ hReg (radOut_lt (j := j) hρC)
    (radOut_lt (j := j) hρP)
  have hGc : IsClosed G := isClosed_closedBall.prod isClosed_cthickening
  refine ⟨b, hb, ?_⟩
  filter_upwards [endpoint_triple hs hs1 hδ hReg hDisp hlam j, eventually_ge_atTop 1] with n hn hn1
  set N := grpSize 1 * n with hNdef
  set T : Set (Config 1 N) := {Z | ∀ i, Z i ∈ G} with hTdef
  have hT : MeasurableSet T := by
    have : T = ⋂ i, (fun Z : Config 1 N => Z i) ⁻¹' G := by ext Z; simp [hTdef]
    rw [this]
    exact (isClosed_iInter fun i => hGc.preimage (continuous_apply i)).measurableSet
  suffices hae : ∀ᵐ Z ∂(failLaw δ s j lam n), Z ∈ T by
    filter_upwards [hae] with Z hZ i using hGb _ (hZ i)
  have hh : 0 ≤ stepH δ.H N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEm := measurable_exactFlowAt (N := N) hs' hlam hh (left_mem_Icc.2 (by linarith))
  have hEp := measurable_exactFlowAt (N := N) hs' hlam hh (right_mem_Icc.2 (by linarith))
  have hSEp : Measurable (fun Z : Config 1 N => fun i =>
      (srcS 1 (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).1,
        srcS 1 (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).2)) :=
    (measurable_phaseMap (N := N) (srcS 1)).comp hEp
  haveI : IsFiniteMeasureOnCompacts (volume : Measure (Config 1 2)) := by
    rw [volume_pi]; exact Measure.pi.isFiniteMeasureOnCompacts _
  set ν : Measure (Config 1 2) :=
    (volume : Measure (Config 1 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y) with hνdef
  haveI : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal (hχs.continuous.integrable_of_hasCompactSupport hχc).2
  haveI : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  have hint : internalLaw δ s lam N = ν.map (tripleInt s lam N) := internalLaw_one δ s lam N
  have hνsupp : ∀ᵐ Y ∂ν, Y ∈ tsupport δ.χ := by
    rw [hνdef, ae_withDensity_iff hχs.continuous.measurable.ennreal_ofReal]
    refine ae_of_all _ fun Y hY => ?_
    apply subset_tsupport
    intro h0
    exact hY (by rw [h0, ENNReal.ofReal_zero])
  have hcent : ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLaw δ s lam N)
      (fun C P => IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize 1 * n : ℕ)) X)),
      exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (-stepH δ.H N) Z ∈ T ∧
      (fun i => (srcS 1 (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).1,
        srcS 1 (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).2)) ∈ T := by
    rw [hint]
    refine ae_centralLaw_map (cpLaw δ j) ν (continuous_tripleInt s lam N).measurable.aemeasurable _
      (measurableSet_allowed_fst hsr _ _ _ _ _ _ _ _ _ n) _ (fun X => groupOrbitOf_zero s _ X) _
      ((hEm hT).inter (hSEp hT)) ?_
    have hcoord : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod ν),
        ∀ i, (‖(ω i).1.1‖ ≤ radIn j δ.ρC ∧ ‖(ω i).1.2‖ ≤ radIn j δ.ρP) ∧ (ω i).2 ∈ tsupport δ.χ := by
      rw [ae_all_iff]
      intro i
      have hf : ∀ᵐ x ∂((cpLaw δ j).prod ν),
          (‖x.1.1‖ ≤ radIn j δ.ρC ∧ ‖x.1.2‖ ≤ radIn j δ.ρP) ∧ x.2 ∈ tsupport δ.χ := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cpLaw_ball δ j),
          Measure.quasiMeasurePreserving_snd.ae hνsupp] with x h1 h2
        exact ⟨h1, h2⟩
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => (cpLaw δ j).prod ν) (i := i)).eventually hf
    filter_upwards [hcoord] with ω hω hall
    have := hn (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => (ω i).2) hall
      (fun i => (hω i).1) (fun i => (hω i).2)
    exact ⟨fun jj => (this jj).1, fun jj => (this jj).2⟩
  -- the endpoint mixture, then the label average
  have hmixae : ∀ᵐ Z ∂(failMix δ s j lam n), Z ∈ T := by
    unfold failMix mixLaw
    refine Measure.ae_smul_measure ?_ _
    rw [ae_add_measure_iff]
    exact ⟨(ae_map_iff hEm.aemeasurable hT).2 (hcent.mono fun Z hZ => hZ.1),
      (ae_map_iff hSEp.aemeasurable hT).2 (hcent.mono fun Z hZ => hZ.2)⟩
  have hmix : failMix δ s j lam n Tᶜ = 0 := ae_iff.1 hmixae
  rw [ae_iff, failLaw_eq_symmLaw_failMix]
  change symmLaw (failMix δ s j lam n) Tᶜ = 0
  rw [symmLaw_apply _ hT.compl]
  have hperm : ∀ σ : Equiv.Perm (Fin N), (fun Z : Config 1 N => Z ∘ σ) ⁻¹' Tᶜ = Tᶜ := by
    intro σ
    ext Z
    simp only [mem_preimage, mem_compl_iff, hTdef, mem_ofPred_eq, Function.comp_apply]
    constructor
    · intro h hZ; exact h fun i => hZ (σ i)
    · intro h hZ; exact h fun i => by simpa using hZ (σ.symm i)
  simp only [hperm, hmix, Finset.sum_const_zero, mul_zero]

end KineticRiesz.Impl.LaneC.FailIII
