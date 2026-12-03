import Mathlib
import TerminalFieldCoulomb.Recovery.AuxAccepted
import TerminalFieldCoulomb.Hierarchy.PreparedC2
import TerminalFieldCoulomb.Hierarchy.ApproxPrepMollify
import TerminalFieldCoulomb.Hierarchy.AcceptanceReg
import TerminalFieldCoulomb.Hierarchy.AcceptanceDet

/-!
# Smooth preparation inputs and positive acceptance on the enlarged space (A40 threading, A44(d);
nodes `hier_smooth_regularity`, `rec_noclip`, the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage)

* `exists_launch_mollification_C2`: the smooth compactly supported probability mollifications
  `f_{0,j}` of the corresponding source passage are `C²` (from `exists_launch_mollification`, `C^∞`).
* `exists_smooth_cuts`: for every `L` there are a `C²` excess cut `η` (`IsExcessCut η L`) and the
  `C²` acceptance cut `χ = s ↦ smoothTransition (2 − s)` (the corresponding source passage, the corresponding source passage).
* `preparedDensityPS_C2c_of_smooth`: with these cuts and any `C²` admissible datum, the prepared
  density `G₀ = preparedDensityPS χ η R p f` is `C²_c` (the `hG₀`, `hG₀s` inputs of the
  auxiliary density layer; A40).
* `acceptProb_enlarged_ge_half`, `accepted_law_enlarged_of_large`: on the enlarged space
  `P' = P ⊗ Unif[0,1]`, `P'(A) ≥ 1/2 > 0` for `L ≥ L₀`, `N ≥ N₀`, `R ≥ 1`
  (`acceptProb_ge_half` through `enlarge_launch`), discharging the hypothesis `hp` of
  `accepted_law_enlarged`.
-/

namespace TerminalFieldCoulomb.Recovery

open Set MeasureTheory ProbabilityTheory Filter Function Topology
open scoped NNReal ENNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Glassey

/-- The mollified launch densities `f_{0,j}` (the corresponding source passage) are `C²`, with common support and bound. -/
theorem exists_launch_mollification_C2 {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ fj : ℕ → Phase → ℝ, (∀ j, IsAdmissibleDatum (fj j) ∧ ContDiff ℝ 2 (fj j)) ∧
      (∃ R₀ M : ℝ, ∀ j z, (R₀ < ‖z‖ → fj j z = 0) ∧ |fj j z| ≤ M) ∧
      Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0) := by
  obtain ⟨fj, hfj, hsupp, hlim⟩ := exists_launch_mollification hf₀
  exact ⟨fj, fun j => ⟨(hfj j).1, (hfj j).2.of_le ENat.LEInfty.out⟩, hsupp, hlim⟩

/-- `C²` cuts (the corresponding source passage, the corresponding source passage): a `C²` excess cut for every `L` and the `C²` acceptance cut. -/
theorem exists_smooth_cuts (L : ℝ) :
    ∃ η : ℝ → ℝ, IsExcessCut η L ∧ ContDiff ℝ 2 η ∧
      IsAcceptCut (fun s => Real.smoothTransition (2 - s)) ∧
      ContDiff ℝ 2 (fun s => Real.smoothTransition (2 - s)) := by
  obtain ⟨η, hη, hη2⟩ := exists_smooth_excessCut L
  exact ⟨η, hη, hη2.of_le ENat.LEInfty.out, isAcceptCut_smooth.1,
    isAcceptCut_smooth.2.of_le ENat.LEInfty.out⟩

/-- **The prepared density with the smooth cuts is `C²_c`** (A40 threading): for any `L ≥ 0`
there is a `C²` excess cut `η` such that, with the `C²` acceptance cut, for every `C²` admissible
datum `f` (e.g. `f_{0,j}`), `N ≥ 1`, `R > 0` and normalizer `p`, `preparedDensityPS χ η R p f` is
`C²` with compact support. -/
theorem preparedDensityPS_C2c_of_smooth {L : ℝ} (hL : 0 ≤ L) :
    ∃ η : ℝ → ℝ, IsExcessCut η L ∧ ContDiff ℝ 2 η ∧
      IsAcceptCut (fun s => Real.smoothTransition (2 - s)) ∧
      ∀ {f : Phase → ℝ}, IsAdmissibleDatum f → ContDiff ℝ 2 f → ∀ {N : ℕ}, 1 ≤ N →
        ∀ {R : ℝ}, 0 < R → ∀ p : ℝ,
          ContDiff ℝ 2 (preparedDensityPS (N := N) (fun s => Real.smoothTransition (2 - s)) η
              R p f) ∧
            HasCompactSupport (preparedDensityPS (N := N)
              (fun s => Real.smoothTransition (2 - s)) η R p f) := by
  obtain ⟨η, hη, hη2, hχ, hχ2⟩ := exists_smooth_cuts L
  exact ⟨η, hη, hη2, hχ, fun hf hf2 N hN R hR p =>
    preparedDensityPS_C2c hf hf2 hη hη2 hL hχ hχ2 hR hN p⟩

/-- **`P'(A) ≥ 1/2` on the enlarged space** (the corresponding source passage, the corresponding source passage): `acceptProb_ge_half` for the
uniform `ξ = Prod.snd` of `P' = P ⊗ Unif[0,1]`. -/
theorem acceptProb_enlarged_ge_half {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
        1 / 2 ≤ (P.prod (volume.restrict (Icc (0 : ℝ) 1))).real
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)} := by
  obtain ⟨L₀, hL₀⟩ := acceptProb_ge_half hf₀
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hL₀ L hL
  refine ⟨N₀, fun η hη χ hχ N hN hN1 R hR Ω _ P _ X₀ V₀ W hLa => ?_⟩
  obtain ⟨hP', -, hL', hsm, hξl, -, hind2⟩ := enlarge_launch hLa
  exact hN₀ η hη χ hχ N hN hN1 R hR (P.prod (volume.restrict (Icc (0 : ℝ) 1)))
    (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1) (fun i t ω' => W i t ω'.1) Prod.snd hL' hsm hξl hind2

/-- **The accepted law on the enlarged space, with `P'(A) > 0` discharged** (A44(d)): for
`L ≥ L₀`, `N ≥ N₀`, `R ≥ 1`, the launch under `P'[|A]` has density `p_N⁻¹ f₀^{⊗N} acceptFactor`
with `p_N = P'(A) ≥ 1/2`. -/
theorem accepted_law_enlarged_of_large {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
        1 / 2 ≤ (P.prod (volume.restrict (Icc (0 : ℝ) 1))).real
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)} ∧
        ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
            {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]).map
            (fun ω' i => phase (X₀ ω'.1 i) (V₀ ω'.1 i)) =
          volume.withDensity fun z : Fin N → Phase =>
            ENNReal.ofReal (((P.prod (volume.restrict (Icc (0 : ℝ) 1))).real
              {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)})⁻¹ *
              (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) := by
  obtain ⟨L₀, hL₀⟩ := acceptProb_enlarged_ge_half hf₀
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hL₀ L ((le_max_left _ _).trans hL)
  refine ⟨N₀, fun η hη χ hχ N hN hN1 R hR Ω _ P _ X₀ V₀ W hLa => ?_⟩
  have h := hN₀ η hη χ hχ N hN hN1 R hR P X₀ V₀ W hLa
  exact ⟨h, accepted_law_enlarged hf₀ hη ((le_max_right _ _).trans hL) hχ
    (by linarith) hN1 hLa (by linarith)⟩

end TerminalFieldCoulomb.Recovery
