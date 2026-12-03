import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxFlows
import TerminalFieldCoulomb.Prescribed.PresMarkov

/-!
# Convergence of the prescribed transition operators as `j → ∞` at fixed `a` (manuscript the corresponding source passage;
advisory A19 "the corresponding source passage")

Source (the corresponding source passage). "At fixed `a`, convergence of the prescribed flows follows from the integral
equations and Gronwall. Hence `m_t = ∫ f₀ P_{0,t} h` …" — the pathwise flow convergence is
`approx_prescribed_flows` (uniform in the initial point and both times, for every continuous
noise path). This file passes it through the transition operators by bounded convergence.

Formal content, for the VP field `E = clampField 1 f T`, its mollifications
`E_j = spaceMollify (ρ j) E`, and a Brownian motion `B` (`IsBrownian3`):
* `tendsto_presTransition_approx`: for every bounded continuous `φ` and `0 ≤ s ≤ t ≤ T`,
  `P^j_{s,t} φ (z) → P_{s,t} φ (z)` for every `z`;
* `tendsto_integral_presTransition_approx`: for every integrable `f₀`,
  `∫ f₀ P^j_{s,t} φ → ∫ f₀ P_{s,t} φ`; with `φ = h = K_a^ℓ(x − ·)` (bounded and continuous at
  fixed `a`) this is `∫ f₀ P^j_{0,t} h → m_t`, and with `φ = e^{d h}` the normalizers converge.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Space}

omit [MeasurableSpace Ω] in
theorem continuous_noisePath {ω : Ω} (hc : Continuous fun r => B r ω) (ν : ℝ) :
    Continuous (noisePath B ν ω) := by
  unfold noisePath
  exact (continuous_const (y := Real.sqrt (2 * ν))).smul (hc.comp continuous_real_toNNReal)

/-- **the corresponding source passage, transition level**: `P^j_{s,t} φ (z) → P_{s,t} φ (z)` for bounded continuous `φ`. -/
theorem tendsto_presTransition_approx {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ) (hB : IsBrownian3 P B) (ν : ℝ)
    {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ} (hφb : ∀ z, |φ z| ≤ A) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) (z : Phase) :
    Tendsto (fun j => presTransition P B ν (spaceMollify (ρ j) (clampField 1 f T)) s t φ z)
      atTop (𝓝 (presTransition P B ν (clampField 1 f T) s t φ z)) := by
  obtain ⟨DE, M, Bd, -, -, hDE, -, -, -, -, hmol⟩ := approx_field_convergence hT hf hfs
  obtain ⟨hj, -, -⟩ := hmol ρ hρ
  unfold presTransition
  refine tendsto_integral_of_dominated_convergence (fun _ => A)
    (fun j => aestronglyMeasurable_presFlow (hj j).1.toIsLipSpaceField hB.1 hB.ae_continuous hφ
      s t z)
    (integrable_const A)
    (fun j => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφb _) ?_
  filter_upwards [hB.ae_continuous] with ω hω
  have hflow := (approx_prescribed_flows hT hf hfs hρ (continuous_noisePath hω ν)).1.tendsto_at
    (show (s, z, t) ∈ presDomain T from ⟨hs, hst, htT⟩)
  exact (hφ.tendsto _).comp hflow

/-- **the corresponding source passage, integrated**: `∫ f₀ P^j_{s,t} φ → ∫ f₀ P_{s,t} φ` for integrable `f₀` and bounded
continuous `φ`. -/
theorem tendsto_integral_presTransition_approx {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ) (hB : IsBrownian3 P B) (ν : ℝ)
    {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ} (hφb : ∀ z, |φ z| ≤ A) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) {g : Phase → ℝ} (hg : Integrable g) :
    Tendsto (fun j => ∫ z, g z * presTransition P B ν (spaceMollify (ρ j) (clampField 1 f T)) s t
        φ z) atTop (𝓝 (∫ z, g z * presTransition P B ν (clampField 1 f T) s t φ z)) := by
  obtain ⟨DE, M, Bd, -, -, hDE, -, -, -, -, hmol⟩ := approx_field_convergence hT hf hfs
  obtain ⟨hj, -, -⟩ := hmol ρ hρ
  have hbd : ∀ (E : ℝ → Space → Space) z, |presTransition P B ν E s t φ z| ≤ A := by
    intro E z
    unfold presTransition
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := A) (Eventually.of_forall fun ω => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs]; exact hφb _
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖ * A)
    (fun j => hg.aestronglyMeasurable.mul
      (continuous_presTransition_initial hB ν (hj j).1.toIsLipSpaceField hφ hφb s t).aestronglyMeasurable)
    (hg.norm.mul_const A)
    (fun j => Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs (presTransition _ _ _ _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (hbd _ z) (norm_nonneg _)) ?_
  exact Eventually.of_forall fun z =>
    (tendsto_presTransition_approx hT hf hfs hρ hB ν hφ hφb hs hst htT z).const_mul (g z)

end TerminalFieldCoulomb.Hierarchy
