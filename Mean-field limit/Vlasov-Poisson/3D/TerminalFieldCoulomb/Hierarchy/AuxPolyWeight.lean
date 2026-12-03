import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxDensityMod
import TerminalFieldCoulomb.Hierarchy.AuxNoiseMoments

/-!
# Polynomial-weight integrability of the auxiliary marginal densities (`hier_smooth_regularity`)

Source (the corresponding source passage): the transported density is "bounded and supported in the boxes
`|v_i − √(2ν) W_i(s)| ≤ C`, `|x_i − √(2ν) ∫_0^s W_i| ≤ C` … These boxes have deterministic volumes
and their translations have moments of every order.  Fubini therefore gives integrability of the
densities … against every polynomial weight."

Here, for a bounded prescribed field, a bounded launch density `G₀` vanishing outside a ball, and
any family `Ψ` of volume-preserving inverse path maps of a Brownian noise `W'` (as produced by
`zetaAux_marginal_density_mod`), the marginal density
`G_N(t, z) = ∫ G₀(Ψ t ω z) dP(ω)` satisfies `∫ (1 + ‖z‖)^m G_N(t, z) dz < ∞` for every `m`
(`zetaAux_density_integrable_polyWeight`), hence `g · G_N(t)` is integrable for every measurable
`g` of polynomial growth (`zetaAux_density_integrable_mul_of_poly`).  The proof is Tonelli in
`(ω, z)`: at fixed `ω`, the support box gives `‖z‖ ≤ ρ + √(2ν) · noiseMajorant W' t ω` on the
support, the volume-preserving change of variables gives `∫ G₀(Ψ z) dz = ∫ G₀`, and the noise
majorant has moments of every order (`integrable_pow_noiseMajorant`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Polynomial-weight integrability of `G_N`** (the corresponding source passage). -/
theorem zetaAux_density_integrable_polyWeight [IsProbabilityMeasure P]
    {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) (hG₀int : Integrable G₀) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s ω) y t) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hjm : Measurable fun p : Ω × PS N => Ψ p.1 p.2) (m : ℕ) :
    Integrable (fun z => (1 + ‖z‖) ^ m * ∫ ω, G₀ (Ψ ω z) ∂P) := by
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_of_bounded (N := N) hψ hξ hζ ha hb hbpos hE hEM ν ht hR
  set κ : ℝ := max (Real.sqrt (2 * ν)) 1
  have hκ1 : 1 ≤ κ := le_max_right _ _
  set r : Ω → ℝ := fun ω => 1 + ρ + noiseMajorant W' t ω
  -- support radius at fixed noise
  have hrad : ∀ ω z, G₀ (Ψ ω z) ≠ 0 → 1 + ‖z‖ ≤ κ * r ω := by
    intro ω z hz
    obtain ⟨h1, h2⟩ := hbox (hW'.cont ω) (hW'.zero ω) (Ψ ω) (hΨ ω) hsupp hz
    have hmaj := noiseMajorant_nonneg W' t ω
    have hv := norm_noiseVel_le ν (fun s => W' s ω) t
    have hx := norm_integral_noiseVel_le ν (hW'.cont ω) t
    have hsplit : ∑ k, |W' t.toNNReal ω k| + ∑ k, ∫ s in Icc 0 t, |W' s.toNNReal ω k| =
        noiseMajorant W' t ω := by
      simp [noiseMajorant, Finset.sum_add_distrib]
    have hs0 : 0 ≤ ∑ k, |W' t.toNNReal ω k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hi0 : 0 ≤ ∑ k, ∫ s in Icc 0 t, |W' s.toNNReal ω k| :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
    have hsq : Real.sqrt (2 * ν) ≤ κ := le_max_left _ _
    have hA : Real.sqrt (2 * ν) * ∑ k, |W' t.toNNReal ω k| ≤ κ * noiseMajorant W' t ω := by
      rw [← hsplit]; exact mul_le_mul hsq (by linarith) hs0 (by positivity)
    have hB : Real.sqrt (2 * ν) * ∑ k, ∫ s in Icc 0 t, |W' s.toNNReal ω k| ≤
        κ * noiseMajorant W' t ω := by
      rw [← hsplit]; exact mul_le_mul hsq (by linarith) hi0 (by positivity)
    have hz2 : ‖z.2‖ ≤ ρ + κ * noiseMajorant W' t ω := by
      calc ‖z.2‖ ≤ ‖z.2 - noiseVel ν (fun s => W' s ω) t‖ + ‖noiseVel ν (fun s => W' s ω) t‖ :=
            norm_le_norm_sub_add _ _
        _ ≤ _ := add_le_add h1 (hv.trans hA)
    have hz1 : ‖z.1‖ ≤ ρ + κ * noiseMajorant W' t ω := by
      calc ‖z.1‖ ≤ ‖z.1 - ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s‖ +
            ‖∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := add_le_add h2 (hx.trans hB)
    have hz : ‖z‖ ≤ ρ + κ * noiseMajorant W' t ω := by
      rw [Prod.norm_def]; exact max_le hz1 hz2
    simp only [r]
    nlinarith
  -- Tonelli
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Cfg N)) (volume : Measure (Cfg N))
  have hFm : Measurable fun p : PS N × Ω => (1 + ‖p.1‖) ^ m * G₀ (Ψ p.2 p.1) :=
    ((measurable_const.add measurable_fst.norm).pow_const m).mul
      (hG₀m.comp (hjm.comp measurable_swap))
  have hGint : ∀ z, Integrable (fun ω => G₀ (Ψ ω z)) P := fun z =>
    Integrable.of_bound ((hG₀m.comp (hjm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      M₀ (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hG₀0 _)]; exact hG₀M _)
  have hmeas : Measurable fun z => (1 + ‖z‖) ^ m * ∫ ω, G₀ (Ψ ω z) ∂P :=
    ((measurable_const.add measurable_norm).pow_const m).mul
      ((hG₀m.comp hjm).stronglyMeasurable.integral_prod_left (f := fun ω z => G₀ (Ψ ω z))).measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnn : ∀ z, 0 ≤ (1 + ‖z‖) ^ m * ∫ ω, G₀ (Ψ ω z) ∂P := fun z =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => hG₀0 _)
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
  have hstep1 : ∀ z, ENNReal.ofReal ((1 + ‖z‖) ^ m * ∫ ω, G₀ (Ψ ω z) ∂P) =
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖z‖) ^ m * G₀ (Ψ ω z)) ∂P := by
    intro z
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hGint z).const_mul _)
      (Eventually.of_forall fun ω => mul_nonneg (by positivity) (hG₀0 _))]
  simp only [hstep1]
  rw [lintegral_lintegral_swap (hFm.ennreal_ofReal.aemeasurable)]
  set I₀ := ∫⁻ y, ENNReal.ofReal (G₀ y)
  have hI₀ : I₀ < ∞ := by
    have := hG₀int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG₀0)] at this
    exact this
  have hstep2 : ∀ ω, ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ m * G₀ (Ψ ω z)) ≤
      ENNReal.ofReal ((κ * r ω) ^ m) * I₀ := by
    intro ω
    calc ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ m * G₀ (Ψ ω z))
        ≤ ∫⁻ z, ENNReal.ofReal ((κ * r ω) ^ m) * ENNReal.ofReal (G₀ (Ψ ω z)) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (by
            have := noiseMajorant_nonneg W' t ω; simp only [r]; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hz : G₀ (Ψ ω z) = 0
          · simp [hz]
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hrad ω z hz) m)
              (hG₀0 _)
      _ = ENNReal.ofReal ((κ * r ω) ^ m) * I₀ := by
          rw [lintegral_const_mul (f := fun z => ENNReal.ofReal (G₀ (Ψ ω z))) _
            (hG₀m.comp (Ψ ω).continuous.measurable).ennreal_ofReal]
          congr 1
          exact (hΨμ ω).lintegral_comp hG₀m.ennreal_ofReal
  refine lt_of_le_of_lt (lintegral_mono hstep2) ?_
  rw [lintegral_mul_const' _ _ hI₀.ne]
  refine ENNReal.mul_lt_top ?_ hI₀
  have hint := (integrable_pow_noiseMajorant hW' t (c := 1 + ρ) (by positivity) m).const_mul
    (κ ^ m)
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => by
    have := noiseMajorant_nonneg W' t ω; positivity)] at hfin
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) hfin
  simp only [r, mul_pow]

/-- **Integrability of `g · G_N(t)` for `g` of polynomial growth** (the corresponding source passage). -/
theorem zetaAux_density_integrable_mul_of_poly [IsProbabilityMeasure P]
    {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) (hG₀int : Integrable G₀) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s ω) y t) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hjm : Measurable fun p : Ω × PS N => Ψ p.1 p.2)
    {g : PS N → ℝ} (hg : AEStronglyMeasurable g) {C : ℝ} {m : ℕ}
    (hgC : ∀ z, |g z| ≤ C * (1 + ‖z‖) ^ m) :
    Integrable (fun z => g z * ∫ ω, G₀ (Ψ ω z) ∂P) := by
  have hI := (zetaAux_density_integrable_polyWeight hW' hψ hξ hζ ha hb hbpos hE hEM ν hG₀m hG₀0
    hG₀M hG₀int hR hsupp ht Ψ hΨ hΨμ hjm m).const_mul C
  have hGm : Measurable fun z => ∫ ω, G₀ (Ψ ω z) ∂P :=
    ((hG₀m.comp hjm).stronglyMeasurable.integral_prod_left (f := fun ω z => G₀ (Ψ ω z))).measurable
  refine hI.mono' (hg.mul hGm.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ ∫ ω, G₀ (Ψ ω z) ∂P := integral_nonneg fun _ => hG₀0 _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hgC z) h0

end TerminalFieldCoulomb.Hierarchy
