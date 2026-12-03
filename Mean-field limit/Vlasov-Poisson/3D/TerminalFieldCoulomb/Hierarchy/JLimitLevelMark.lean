import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitLevel

/-!
# Fixed-`j` level integrability with a bounded `C^{1,2}` mark (`hier_j_limit`, barrier
branch; the corresponding source passage)

`jlevel_density_data` treats the mark `1`. For the barrier branch the level integrands carry the
prescribed test mark `w_j`. This file gives the inputs `hin`, `hout` of
`levelNormQ_le_of_tendsto_integrable` for a mark `w` that is `C^{1,2}` on `[0, T]`, nonnegative,
with `|w|, ‖Dw‖ ≤ B` (same product-system route: `exists_prod_zetaAux_system`,
`aux_density_regular`, `integrable_levelWeight_rpow_GL`, `auxDens_prod_fst`).

* `ae_integrable_markSlice`: `hin` for an integrable density and a bounded measurable mark;
* `jlevel_density_data_mark`: `hout` for the mark `w(s)`, `s ∈ [0, T]`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `hin` of `levelNormQ_le_of_tendsto_integrable` for an integrable density and a bounded
measurable mark. -/
theorem ae_integrable_markSlice {N k m : ℕ} (h : k + m = N) {G : PS N → ℝ}
    (hG : Integrable G) {w : Phase1 → ℝ} (hwm : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) :
    ∀ᵐ Zk : Fin k → Phase1, Integrable (fun Z' : Fin m → Phase1 =>
      G (castPS h ((markSplit k m).symm (Zk, Z'))) * ∏ i, w (Z' i)) := by
  filter_upwards [ae_integrable_markSlice_one h hG] with Zk hZk
  simp only [Finset.prod_const_one, mul_one] at hZk
  have hm : Measurable fun Z' : Fin m → Phase1 => ∏ i, w (Z' i) :=
    Finset.measurable_prod _ fun i _ => hwm.comp (measurable_pi_apply i)
  refine (hZk.mul_bdd (c := |B| ^ m) hm.aestronglyMeasurable
    (Eventually.of_forall fun Z' => ?_))
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ i, |w (Z' i)| ≤ ∏ _i : Fin m, |B| :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => (hwB _).trans (le_abs_self B)
    _ = |B| ^ m := by simp

/-- **Fixed-`j` level integrability with a mark** (the corresponding source passage): as `jlevel_density_data`, for a
mark `w` that is `C^{1,2}` on `[0, T]`, nonnegative, with `|w|, ‖Dw‖ ≤ B` there. -/
theorem jlevel_density_data_mark {N : ℕ} (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ} {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (hζa : ζ < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x) (hD2Ec : Continuous (uncurry D2E))
    {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁) (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) (ν : ℝ)
    {f : Phase → ℝ} (hf : IsAdmissibleDatum f) (hf2 : ContDiff ℝ 2 f) {η χ : ℝ → ℝ} {L R : ℝ}
    (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R)
    (hm : 0 < ∫ z : Fin N → Phase, (∏ i, f (z i)) * acceptFactor χ η R N (fun i => (z i).pos))
    {T : ℝ} (hT : 0 < T) {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun s => W' s ω) y t) = y) {q : ℝ} (hq : 1 ≤ q)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z)
    {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) :
    ∀ s ∈ Icc 0 T, ∀ k m (h : k + m = N), Integrable fun Z : Fin k → Phase1 =>
        (retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
          markedMarginalCast k m h (auxDens P (preparedDensityPS χ η R (∫ z : Fin N → Phase,
            (∏ i, f (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) f) Ψ s)
            (w s) Z) ^ q := by
  have ha : 0 < a := hζ.trans hζa
  set mf := ∫ z : Fin N → Phase, (∏ i, f (z i)) * acceptFactor χ η R N (fun i => (z i).pos)
    with hmf
  set G₀ := preparedDensityPS (N := N) χ η R mf f with hG₀def
  have hμ := isProbabilityMeasure_preparedLaw hf hη hL hχ hR hN hm
  set μ : Measure (PS N) := volume.withDensity fun y => ENNReal.ofReal (G₀ y) with hμdef
  obtain ⟨ℱ', Y', hB, hY₀', hY', hmap⟩ :=
    exists_prod_zetaAux_system hW' μ hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField ν
  obtain ⟨hG₀, hG₀s⟩ := preparedDensityPS_C2c (N := N) hf hf2 hη hη2 hL hχ hχ2 hR hN mf
  have hG₀0 : ∀ y, 0 ≤ G₀ y := preparedDensityPS_nonneg hf hχ hm.le
  obtain ⟨Ψ', hΨ', hjm, h0, hmass, hdens, -, -⟩ := aux_density_regular (k := N) (m := 0)
    (P := P.prod μ) hB (ae_of_all _ fun _ _ => rfl) hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂
    hEM hY₀' hY' hG₀ hG₀s hG₀0 hmap hT
  have heq : ∀ s, 0 ≤ s → auxDens (P.prod μ) G₀ Ψ' s = auxDens P G₀ Ψ s := fun s hs =>
    funext fun z => auxDens_prod_fst G₀
      (fun ω y => homeomorph_eq_of_leftInverse (hΨ' s hs (ω, y)) (hΨ s hs ω)) z
  intro s hs k m h
  have hM := integrable_levelWeight_rpow_GL (P := P.prod μ) hB (ae_of_all _ fun _ _ => rfl) hψ
    hξ hζ hζa hb hbpos hE hEM hE2 hD2Ec hBE₁ hBE₂ hY₀' hY' hG₀ hG₀s hmap
    (preparedDensityPS_relabel χ η R mf f) hT Ψ' hΨ' hjm h0 hmass hdens hw hw0 hwB hDwB hq hs
    k m h
  rw [heq s hs.1] at hM
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  refine hM.congr (ae_of_all _ fun Z => ?_)
  have h1 : 0 ≤ retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
      markedMarginalCast k m h (auxDens P G₀ Ψ s) (w s) Z :=
    mul_nonneg (Comparison.weightP_pos hGp0 _).le (markedMarginal_nonneg k m
      (fun _ => by rw [← heq s hs.1]; exact h0 s _) (hw0 s hs) Z)
  simp only [Real.norm_of_nonneg h1]

end TerminalFieldCoulomb.Hierarchy
