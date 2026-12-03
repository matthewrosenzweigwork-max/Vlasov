import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxModification
import TerminalFieldCoulomb.Hierarchy.AuxSupportBox
import TerminalFieldCoulomb.Hierarchy.ZetaForceC1

/-!
# The auxiliary marginal densities with an a.s. continuous noise: full export (advisory A32)

Source (the corresponding source passage): `G_N(s)` is the density of the ζ-regularized auxiliary process, equal to the
noise average of the transported initial density.  This file bundles, for a solution driven by an
a.s. continuous noise `W` with a Brownian modification `W'` (A30, A32(a)):

* the volume-preserving inverse path maps `Ψ t ω` and their joint measurability in `(ω, z)`;
* the density identity, `0 ≤ G_N ≤ M`, measurability of `z ↦ G_N(t, z)` and `∫ G_N(t) = 1`
  (A32(b));
* the forward equation in density form, for the same `Ψ`.

It also discharges the force-bound hypothesis `hF` of `zetaAux_transported_support_box` for a
bounded prescribed field (A32(e), `zetaAux_support_box_of_bounded`): the box radius depends on
`ζ, a, t`, the field bound, `b` on `[0, t]` and the launch radius, but not on the noise path.
(A32(d), recorded for consumers: `Y` and `Y₀` must be adapted to the complete filtration `ℱ` for
which `W'` is Brownian, as in the hypotheses below.)
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Auxiliary marginal densities, full export with an a.s. continuous noise** (A32(a),(b);
the corresponding source passage, the corresponding source passage).  For a solution driven by `W` with Brownian modification `W'`, there are
volume-preserving homeomorphisms `Ψ t ω` inverting the time-`t` `W'(ω)`-path maps, jointly
measurable in `(ω, z)`, such that `G_N(t, z) = ∫ G₀(Ψ t ω z) dP(ω)` is a Lebesgue density of
`Y_t`, is nonnegative, bounded by any bound of `G₀`, measurable in `z`, of total mass one, and
satisfies the forward equation in density form. -/
theorem zetaAux_marginal_density_mod [IsProbabilityMeasure P]
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y)) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω, MeasurePreserving (Ψ t ω) volume volume ∧
        ∀ y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
          (fun s => W' s ω) y t) = y) ∧
      (∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2) ∧
      (∀ t, 0 ≤ t → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y t ω) ∂P = ∫ z, (∫ ω, G₀ (Ψ t ω z) ∂P) * h z) ∧
      (∀ t z, 0 ≤ ∫ ω, G₀ (Ψ t ω z) ∂P) ∧
      (∀ M : ℝ, (∀ y, G₀ y ≤ M) → ∀ t z, ∫ ω, G₀ (Ψ t ω z) ∂P ≤ M) ∧
      (∀ t, 0 ≤ t → Measurable fun z => ∫ ω, G₀ (Ψ t ω z) ∂P) ∧
      (∀ t, 0 ≤ t → ∫ z, (∫ ω, G₀ (Ψ t ω z) ∂P) = 1) ∧
      ∀ {T : ℝ}, 0 ≤ T → ∀ {f : ℝ → PS N → ℝ}, HRS.IsC12On T univ f → ∀ {C : ℝ},
        (∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C) →
        (∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
        (∀ t ∈ Icc 0 T, ∀ y,
          |genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) t y| ≤ C) →
        ∀ {t : ℝ}, t ∈ Icc 0 T →
          ∫ z, (∫ ω, G₀ (Ψ t ω z) ∂P) * f t z = (∫ z, (∫ ω, G₀ (Ψ 0 ω z) ∂P) * f 0 z) +
            ∫ s in Icc 0 t, ∫ z, (∫ ω, G₀ (Ψ s ω z) ∂P) *
              genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) s z := by
  have hY' := isAdditiveSDESolution_of_ae_eq_noise hae hY
  obtain ⟨Ψ, hΨ, hjm, hdens, h0, hM⟩ :=
    zetaAux_marginal_density hW' hψ hξ hζ ha hb hbpos hE (hY₀ 0) hY' hG₀m hG₀0 hlaw
  obtain ⟨Ψ', hΨ', hfw⟩ :=
    zetaAux_forward_eq_of_density hW' hψ hξ hζ ha hb hbpos hE hY₀ hY' hG₀m hG₀0 hlaw
  have huniq : ∀ t, 0 ≤ t → ∀ ω z, Ψ' t ω z = Ψ t ω z := by
    intro t ht ω z
    set Φ := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s ω) y t
    have h1 : Φ (Ψ t ω z) = z := (Ψ t ω).injective (by rw [(hΨ t ht ω).2])
    rw [← h1, (hΨ' t ht ω).2, (hΨ t ht ω).2]
  have hmeas : ∀ t, 0 ≤ t → Measurable fun z => ∫ ω, G₀ (Ψ t ω z) ∂P := fun t ht =>
    ((hG₀m.comp (hjm t ht)).stronglyMeasurable.integral_prod_left
      (f := fun ω z => G₀ (Ψ t ω z))).measurable
  refine ⟨Ψ, hΨ, hjm, hdens, h0, hM, hmeas, fun t ht => ?_, ?_⟩
  · have h1 := hdens t ht (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    exact h1.symm
  · intro T hT f hf C hfC hDf hgen t ht
    have e1 : ∀ s, 0 ≤ s → ∀ z, ∫ ω, G₀ (Ψ' s ω z) ∂P = ∫ ω, G₀ (Ψ s ω z) ∂P :=
      fun s hs z => by simp only [huniq s hs]
    have key := hfw hT hf hfC hDf hgen ht
    simp only [e1 t ht.1, e1 0 le_rfl] at key
    rw [key]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [e1 s hs.1]

/-- **Support box with the force bound discharged** (A32(e); the corresponding source passage).  For a prescribed field
bounded by `M` and a launch density vanishing outside the ball of radius `R`, there is a radius
`ρ`, independent of the noise path, such that for every continuous noise path `w` with
`w 0 = 0`, every inverse `Ψ` of the time-`t` path map and every `z` with `G₀(Ψ z) ≠ 0`,
`‖z_v − noise_v(t)‖ ≤ ρ` and `‖z_x − ∫_0^t noise_v‖ ≤ ρ`. -/
theorem zetaAux_support_box_of_bounded (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {M : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ M)
    (ν : ℝ) {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ {w : ℝ≥0 → Fin N × Fin 3 → ℝ}, Continuous w → w 0 = 0 →
      ∀ (Ψ : PS N ≃ₜ PS N),
      (∀ y, Ψ (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) = y) →
      ∀ {G₀ : PS N → ℝ}, (∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) → ∀ {z : PS N}, G₀ (Ψ z) ≠ 0 →
        ‖z.2 - noiseVel ν w t‖ ≤ ρ ∧ ‖z.1 - ∫ s in Icc 0 t, noiseVel ν w s‖ ≤ ρ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_zetaAuxForce hψ hξ
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).exists_bound_of_continuousOn
    hb.continuousOn
  set CF := C * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) + M + 2 * B with hCF
  have hCF0 : 0 ≤ CF := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hEM 0 0)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, ht⟩)
    positivity
  have hF : ∀ s ∈ Icc 0 t, ∀ x : Cfg N,
      ‖(fun i => zetaAuxForce ψ ξ ζ a b E N s x i)‖ ≤ CF := by
    intro s hs x
    refine (pi_norm_le_iff_of_nonneg hCF0).2 fun i => (hC ζ a hζ ha b E M hEM N s (hbpos s) x i).trans ?_
    have : b s ≤ B := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB s hs)
    rw [hCF]; linarith
  refine ⟨R + t * R + CF * t + CF * t * t, by positivity, fun hw hw0 Ψ hΨ G₀ hsupp z hz => ?_⟩
  obtain ⟨h1, h2⟩ := zetaAux_transported_support_box hψ hξ hζ ha hb hbpos hE hw hw0 ht hF Ψ hΨ
    hsupp hz
  have : 0 ≤ t * R := by positivity
  have : 0 ≤ CF * t * t := by positivity
  have : 0 ≤ CF * t := by positivity
  exact ⟨by linarith, by linarith⟩

end TerminalFieldCoulomb.Hierarchy
