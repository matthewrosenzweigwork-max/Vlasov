import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxConvergenceUngated
import TerminalFieldCoulomb.Hierarchy.JLimitLaunch

/-!
# Acceptance margin for the `j`-limit (`hier_j_limit`; the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage)

The acceptance mass is estimated directly: the acceptance mass of the *limiting* launch
density is at least `3/4` for `N ≥ N₀ = ⌈4C⌉` (`C` from `acceptance_prep`, depending only on
`f₀, L`), and since the masses of the mollified launches converge at fixed `N`
(`tendsto_acceptMass_launch`), they are at least `1/2` for all large `j`.

* `acceptProb_ge_three_quarters`: copy of `acceptProb_ge_half` with `N₀ = ⌈4C⌉`.
* `prepared_mass_ge_three_quarters`: the deterministic mass form (no launch gate).
* `eventually_acceptMass_launch_ge_half`: `∀ᶠ j, 1/2 ≤ p_j` at fixed `N ≥ N₀`, `R ≥ 1`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence

/-- **`p_N ≥ 3/4` eventually** (the corresponding source passage, margin form): `N₀ = ⌈4C⌉` depends only on `f₀` and `L`;
for `N ≥ N₀` and `R ≥ 1`, `P(𝒜) ≥ 3/4`. -/
theorem acceptProb_ge_three_quarters {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) (ξ : Ω → ℝ),
        IsStandardLaunch P N f₀ X₀ V₀ W → Measurable ξ →
        HasLaw ξ (volume.restrict (Icc (0 : ℝ) 1)) P →
        IndepFun ξ (fun ω => (X₀ ω, V₀ ω)) P →
        3 / 4 ≤ P.real {ω | ξ ω < acceptFactor χ η R N (X₀ ω)} := by
  obtain ⟨L₀, hL₀⟩ := acceptance_prep hf₀
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨C, C₀, hC0, h⟩ := hL₀ L ((le_max_left _ _).trans hL)
  refine ⟨⌈4 * C⌉₊, fun η hη χ hχ N hN₀ hN R hR Ω _ P _ X₀ V₀ W ξ hL' hξm hξ hind => ?_⟩
  obtain ⟨hrej, -, -⟩ := h η hη χ hχ N hN R (by linarith) P X₀ V₀ W ξ hL' hξm hξ hind
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h4C : 4 * C ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN₀)
  have hbound : C / (N * R) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ (by linarith) hN).continuous
  set A := {ω | ξ ω < acceptFactor χ η R N (X₀ ω)}
  have hAm : MeasurableSet A :=
    measurableSet_lt hξm (hacc_c.measurable.comp (measurable_fst.comp hL'.1))
  have hcompl : Aᶜ = {ω | acceptFactor χ η R N (X₀ ω) ≤ ξ ω} := by
    ext ω; simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt]
  have hc : P.real Aᶜ ≤ C / (N * R) := by
    rw [measureReal_def, hcompl]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hrej
  have := probReal_compl_eq_one_sub (μ := P) hAm
  linarith

/-- **Prepared mass `≥ 3/4`, deterministic form** (the corresponding source passage): for `N ≥ N₀ = ⌈4C⌉`, `R ≥ 1`,
`3/4 ≤ ∫ f₀^{⊗N} acceptFactor` (the launch gate is discharged by the canonical launch). -/
theorem prepared_mass_ge_three_quarters {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
        3 / 4 ≤ ∫ z : Fin N → Phase, (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) := by
  obtain ⟨L₀, hL₀⟩ := acceptProb_ge_three_quarters hf₀
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨N₀, hN₀⟩ := hL₀ L ((le_max_left _ _).trans hL)
  refine ⟨N₀, fun η hη χ hχ N hN hN1 R hR => ?_⟩
  have := isProbabilityMeasure_launchMeasure (N := N) hf₀
  obtain ⟨hprob, -, hlaunch', hξm, hξ, -, hind⟩ :=
    enlarge_launch (isStandardLaunch_canonical (N := N) hf₀)
  have := hprob
  have hq := hN₀ η hη χ hχ N hN hN1 R hR _ _ _ _ Prod.snd hlaunch' hξm hξ hind
  have heq := acceptProb_eq (R := R) hf₀ hη hL0 hχ (by linarith) hN1 hlaunch' hξm hξ hind
  rw [measureReal_def, heq] at hq
  have hfi : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ (by linarith) hN1).continuous
  have hAm : Measurable fun z : Fin N → Phase => acceptFactor χ η R N (fun i => (z i).pos) :=
    hacc_c.measurable.comp (measurable_pi_iff.2 fun i =>
      Comparison.measurable_pos.comp (measurable_pi_apply i))
  have hU : Integrable (fun z : Fin N → Phase =>
      (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) :=
    (Integrable.fintype_prod (f := fun _ => f₀) fun _ => hfi).mul_bdd hAm.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (acceptFactor_mem hχ _).1]
        exact (acceptFactor_mem hχ _).2)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hf₀.1 _) (acceptFactor_mem hχ _).1)
    hU.aestronglyMeasurable]
  exact hq

/-- **`p_j ≥ 1/2` eventually in `j`** (route R2; the corresponding source passage, the corresponding source passage): with `N₀` from
`prepared_mass_ge_three_quarters` (depending only on `f₀, L`), at every fixed `N ≥ N₀`, `R ≥ 1`,
the acceptance masses of launch densities `f_{0,j}` with a common support radius and bound,
converging pointwise to `f₀`, are at least `1/2` for all large `j`. -/
theorem eventually_acceptMass_launch_ge_half {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
      ∀ {fj : ℕ → Phase → ℝ}, (∀ j, Continuous (fj j)) → ∀ {R₀ M : ℝ},
        (∀ j z, R₀ < ‖z‖ → fj j z = 0) → (∀ j z, |fj j z| ≤ M) →
        (∀ z, Tendsto (fun j => fj j z) atTop (𝓝 (f₀ z))) →
        ∀ᶠ j in atTop, 1 / 2 ≤ ∫ z : Fin N → Phase,
          (∏ i, fj j (z i)) * acceptFactor χ η R N (fun i => (z i).pos) := by
  obtain ⟨L₀, hL₀⟩ := prepared_mass_ge_three_quarters hf₀
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨N₀, hN₀⟩ := hL₀ L ((le_max_left _ _).trans hL)
  refine ⟨N₀, fun η hη χ hχ N hN hN1 R hR fj hfjc R₀ M hsupp hb hpt => ?_⟩
  have h34 := hN₀ η hη χ hχ N hN hN1 R hR
  have ht := tendsto_acceptMass_launch (R := R) hη hL0 hχ (by linarith) hN1 hfjc hsupp hb hpt
  have hlt : (1 : ℝ) / 2 < ∫ z : Fin N → Phase,
      (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) := by linarith
  filter_upwards [ht.eventually (lt_mem_nhds hlt)] with j hj
  exact hj.le

end TerminalFieldCoulomb.Hierarchy
