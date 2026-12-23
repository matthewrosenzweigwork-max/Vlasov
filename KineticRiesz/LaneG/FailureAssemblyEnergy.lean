module

public import KineticRiesz.LaneG.FailureRestoreKL
public import KineticRiesz.LaneG.FailureScaleEnergy
public import KineticRiesz.LaneG.FailureFcirc

/-!
# th:failure, node F20-E1: energy pipeline for one `N` (rescale, then restore)

Source l.6788-6791 ("The lemma also preserves the energy convergence, with the fixed factor `λ` on the
interaction term") and l.5807-5822 (eq:scale). For one `N` and a coupling-`λ` law `P₀` whose first
marginal is dominated, `(1-γ) P₀₁ ≤ fc`, rescale by `D = phaseScale a a` (`λ a^{s+2} = 1`) and then
restore (F's `restoreQ`) towards `f₀ = D♯ fc`. The energy error of the result w.r.t. `H(f₀)` is at most
`(1-γ)(a² E|K_N - k/2| + a²λ E|I_N - i/2| + |log a| |(N-1)/(2N) - 1/2|) + ε` for `γ < γ₀(ε)`,
uniformly in `N` and `P₀`. These are exactly the two coupling-free quantities of the interface I5-E.

PRD proposal (route): the source restores with `f°` at coupling `λ` and rescales last. Here the
rescaling comes first and the restoration uses `f₀ = D♯ f°` at coupling one. Reason: the energy
transfer of the staged `restore_energy` is stated for `particleEnergy` (coupling one). `D` commutes
with marginals, products and KL (F17a), so the produced laws satisfy the same conclusions. No statement
changes.

Reuse: G's staged `restore_energy` (F15b), `energy_scale_lintegral_le`, `vlasovEnergy_pushDens`,
`densMeas_pushDens` (F17b), `tendsto_energy_prodLaw` (F18b; only for `VlasovEnergyFinite`), and
`*_of_cc` (F5d). Proof-internal helper; no frozen statement; unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF
open scoped ENNReal NNReal

variable {d : ℕ}

theorem isProbDensity_of_isCcProbDensity {q : Phase d → ℝ} (hq : IsCcProbDensity q) :
    IsProbDensity q :=
  ⟨hq.2.2.1, hq.1.continuous.integrable_of_hasCompactSupport hq.2.1, hq.2.2.2⟩

/-- `VlasovEnergyFinite` for a `C_c` probability density (F18b's energy lemma). -/
theorem vlasovEnergyFinite_of_cc {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    VlasovEnergyFinite s f := by
  obtain ⟨Mρ, hMρ, hρ⟩ := spatialDensityL_bdd_of_cc hfc hfs
  exact (tendsto_energy_prodLaw hs hf hfc.measurable hMρ (ae_of_all _ hρ)
    (kineticPart_ne_top_of_cc hfc hfs) (logMoment_ne_top_of_cc hfc hfs hf.1)).1

theorem map_eval_scaleMap {N : ℕ} (h1 : 1 ≤ N) {a : ℝ} (ha : a ≠ 0) (P : Measure (Config d N)) :
    (P.map (scaleMap a a)).map (fun Z => Z ⟨0, h1⟩) =
      (P.map (fun Z => Z ⟨0, h1⟩)).map (phaseScale d ha ha) := by
  rw [Measure.map_map (measurable_pi_apply (⟨0, h1⟩ : Fin N)) (measurable_scaleMap a a),
    Measure.map_map (phaseScale d ha ha).continuous.measurable
      (measurable_pi_apply (⟨0, h1⟩ : Fin N))]
  rfl

/-- F20-E1: energy pipeline for one `N` (rescale by `D`, then restore towards `D♯ fc`). -/
theorem energy_pipeline {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {lam a : ℝ} (ha : 0 < a)
    (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → γ < 1 → ∀ (N : ℕ) (h1 : 1 ≤ N)
      (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀],
      (∀ᵐ Z ∂P₀, s = 0 → NoCollision Z) →
      (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc →
      ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z -
          vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
          ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) ≤
        ENNReal.ofReal (1 - γ) *
          (ENNReal.ofReal (a ^ 2) *
              ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ j, ‖(Z j).2‖ ^ 2 -
                (kineticPart fc).toReal / 2| ∂P₀ +
            (ENNReal.ofReal (a ^ 2 * |lam|) *
                ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
                  ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
                    rieszPotential s ((Z p.1).1 - (Z p.2).1) -
                  ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2| ∂P₀ +
              ENNReal.ofReal (|Real.log a| * |((N : ℝ) - 1) / (2 * N) - 1 / 2|))) + ε := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set L := phaseScale d ha.ne' ha.ne'
  have hcc0 : IsCcProbDensity (pushDens L fc) := isCcProbDensity_pushDens L hfc
  have hf0 : IsProbDensity (pushDens L fc) := isProbDensity_of_isCcProbDensity hcc0
  have hf0c : Continuous (pushDens L fc) := hcc0.1.continuous
  obtain ⟨Mρ, hMρ, hρ⟩ := spatialDensityL_bdd_of_cc hf0c hcc0.2.1
  have hfcp : IsProbDensity fc := isProbDensity_of_isCcProbDensity hfc
  have hfcm : Measurable fc := hfc.1.continuous.measurable
  have hE := (vlasovEnergy_pushDens hs hfcp hfcm
    (vlasovEnergyFinite_of_cc hs hfcp hfc.1.continuous hfc.2.1) ha hrel).2
  obtain ⟨γ₀, hγ₀, hR⟩ := restore_energy hs hf0 hMρ (ae_of_all _ hρ)
    (kineticPart_ne_top_of_cc hf0c hcc0.2.1) (logMoment_ne_top_of_cc hf0c hcc0.2.1 hf0.1)
    (vlasovEnergy s (pushDens L fc)) hε
  refine ⟨γ₀, hγ₀, fun γ hγ hγ₀' hγ1 N h1 P₀ _ hnc hdom => ?_⟩
  have hP : IsProbabilityMeasure (P₀.map (scaleMap a a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaleMap a a).aemeasurable).2 ‹_›
  have hdom' : (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)).map (fun Z => Z ⟨0, h1⟩) ≤
      densMeas (pushDens L fc) := by
    have e1 : (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)).map (fun Z => Z ⟨0, h1⟩) =
        ((ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩)).map L := by
      rw [Measure.map_smul _ (measurable_pi_apply _).aemeasurable, map_eval_scaleMap h1 ha.ne' P₀,
        Measure.map_smul _ (measurable_pi_apply _).aemeasurable,
        Measure.map_smul _ L.continuous.measurable.aemeasurable]
    rw [e1, densMeas_pushDens hfcm ha.ne' ha.ne']
    exact Measure.map_mono hdom L.continuous.measurable
  refine (hR γ hγ hγ₀' hγ1 N h1 (P₀.map (scaleMap a a)) hdom').trans (add_le_add ?_ le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (zero_le)
  have h := energy_scale_lintegral_le ha hrel P₀ hnc (kineticPart fc).toReal
    ((interactionPos s fc).toReal - (interactionNeg s fc).toReal)
  rw [measure_univ, mul_one] at h
  rw [hE]
  convert h using 4

end KineticRiesz.Impl.LaneG.Failure
