import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxPolyWeight
import TerminalFieldCoulomb.Hierarchy.MarkedMarginal

/-!
# Marked marginals of the auxiliary densities (`hier_smooth_regularity`)

Source (the corresponding source passage, the corresponding source passage): `H_k(s, Z_k) = ∫ G_N(s, Z_N) ∏_{j>k} w(s, z_j) dZ_{k+1:N}`, and
"Fubini therefore gives integrability of the densities … against every polynomial weight, also
after integrating out bounded marks."

At a fixed time `t ≥ 0`, with `N = k + m`, a bounded prescribed field, a bounded launch density
`G₀` vanishing outside a ball, and any family `Ψ` of volume-preserving, jointly measurable inverse
`W'`-path maps (e.g. from `zetaAux_marginal_density_mod`), and a bounded measurable mark `w`:

* `G_N(t)` and `H_k(t)` are integrable against `(1 + ‖·‖)^p` for every `p`;
* `H_k(t)` is the weighted marginal of the auxiliary process:
  `∫ φ H_k(t) = E[φ(Y_t^{≤k}) ∏_{j>k} w(Y_t^j)]` for bounded measurable `φ`
  (`zetaAux_markedMarginal`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Marked marginals of `G_N`: polynomial weights and the weighted-marginal identity**
(eq:marked, the corresponding source passage, the corresponding source passage). -/
theorem zetaAux_markedMarginal [IsProbabilityMeasure P] (k m : ℕ)
    {W W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) {ν : ℝ} {Y₀ : Ω → PS (k + m)}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
      Y₀ (fun _ => ⊤) Y)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
      (fun s => W' s ω) y t) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hjm : Measurable fun p : Ω × PS (k + m) => Ψ p.1 p.2)
    {w : Phase1 → ℝ} (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) :
    (∀ p : ℕ, Integrable fun z => (1 + ‖z‖) ^ p * ∫ ω, G₀ (Ψ ω z) ∂P) ∧
    (∀ p : ℕ, Integrable fun Zk =>
      (1 + ‖Zk‖) ^ p * markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk) ∧
    ∀ φ : (Fin k → Phase1) → ℝ, Measurable φ → (∃ c, ∀ Z, |φ Z| ≤ c) →
      ∫ Zk, φ Zk * markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk =
        ∫ ω, φ (markSplit k m (Y t ω)).1 * ∏ j, w ((markSplit k m (Y t ω)).2 j) ∂P := by
  have hEL := hE.toIsLipSpaceField
  have hG₀int : Integrable G₀ := by
    have hY₀m : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
    have hP : (volume.withDensity fun y => ENNReal.ofReal (G₀ y)) univ = 1 := by
      rw [← hlaw, Measure.map_apply hY₀m MeasurableSet.univ]; simp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hP
    refine ⟨hG₀m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG₀0), hP]
    exact ENNReal.one_lt_top
  have hpoly : ∀ p : ℕ, Integrable fun z => (1 + ‖z‖) ^ p * ∫ ω, G₀ (Ψ ω z) ∂P := fun p =>
    zetaAux_density_integrable_polyWeight hW' hψ hξ hζ ha hb hbpos hEL hEM ν hG₀m hG₀0 hG₀M
      hG₀int hR hsupp ht Ψ hΨ hΨμ hjm p
  have hGm : Measurable fun z => ∫ ω, G₀ (Ψ ω z) ∂P :=
    ((hG₀m.comp hjm).stronglyMeasurable.integral_prod_left (f := fun ω z => G₀ (Ψ ω z))).measurable
  have hG0 : ∀ z, 0 ≤ ∫ ω, G₀ (Ψ ω z) ∂P := fun z => integral_nonneg fun _ => hG₀0 _
  refine ⟨hpoly, fun p => integrable_polyWeight_markedMarginal k m hGm hw hwB p (hpoly p) hG0,
    fun φ hφ ⟨c, hc⟩ => ?_⟩
  -- the density identity for this `Ψ` (inverse path maps are unique)
  obtain ⟨Ψ₁, hΨ₁, -, hdens, -⟩ := zetaAux_marginal_density_mod hW' hae hψ hξ hζ ha hb hbpos hE
    hY₀ hY hG₀m hG₀0 hlaw
  have huniq : ∀ ω z, Ψ₁ t ω z = Ψ ω z := by
    intro ω z
    have h1 := (hΨ₁ t ht ω).2 (Ψ ω z)
    have h2 : HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
        (fun s => W' s ω) (Ψ ω z) t = z :=
      (Ψ ω).injective (by rw [hΨ])
    rw [h2] at h1
    exact h1
  have hG1 : Integrable fun z => ∫ ω, G₀ (Ψ ω z) ∂P := by simpa using hpoly 0
  set h : PS (k + m) → ℝ := fun z => φ (markSplit k m z).1 * ∏ j, w ((markSplit k m z).2 j)
  have hhm : Measurable h :=
    (hφ.comp (measurable_fst.comp (markSplit k m).measurable)).mul
      ((measurable_prod_mark hw).comp (measurable_snd.comp (markSplit k m).measurable))
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hhc : ∀ z, |h z| ≤ c * B ^ m := fun z => by
    simp only [h, abs_mul]
    exact mul_le_mul (hc _) (abs_prod_mark_le hwB _) (abs_nonneg _) hc0
  rw [integral_mul_markedMarginal k m hGm hG1 hw hwB hφ hc, hdens t ht h hhm ⟨_, hhc⟩]
  simp only [huniq, h]

end TerminalFieldCoulomb.Hierarchy
