import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitProduct
import TerminalFieldCoulomb.Hierarchy.OrdinaryGL
import TerminalFieldCoulomb.Hierarchy.FlowMeasurable

/-!
# Regularity inputs of the `j`-limit at a fixed level `j` (`hier_j_limit`; the corresponding source passage)

At a fixed approximation (`C²` launch `f`, `C²` field `E`), the averaged transported density
`G = auxDens P G₀ Ψ` over the *original* noise space has the measurability, integrability and
level-integrability needed by `levelNormQ_le_of_tendsto_integrable` (`hGjm`, `hin`, `hout`).
They are obtained on the product system `Ω × PS N` (`exists_prod_zetaAux_system`) from
`aux_density_regular` and `integrable_levelWeight_rpow_GL`, and transferred back by
inverse-flow uniqueness (`auxDens_prod_fst`).

* `exists_invFlow_zetaAux`: jointly measurable inverse flow maps on `Ω`.
* `ae_integrable_markSlice_one`: `hin` for an integrable density, mark `1`.
* `jlevel_density_data`: the fixed-`j` package.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Inverse flow maps** of the ζ-regularized auxiliary system for every noise path, jointly
measurable in `(ω, z)` at each time `t ≥ 0`. -/
theorem exists_invFlow_zetaAux {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) (ν : ℝ) {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hWc : ∀ ω, Continuous fun s => W' s ω) (hW0 : ∀ ω, W' 0 ω = 0)
    (hWm : ∀ s, Measurable (W' s)) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) ∧
      (∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2) := by
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N
  have hex : ∀ t, 0 ≤ t → ∀ ω, ∃ Φ : PS N ≃ₜ PS N, ∀ y, Φ (HRS.picardLim
      (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) (fun s => W' s ω) y t) = y := by
    intro t ht ω
    obtain ⟨Φ, -, h1, -⟩ := zetaAuxPath_transported_density hψ hξ hζ ha hb hbpos hE N
      (ν := ν) (hWc ω) (Y := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y)
      (fun y => HRS.isPathSolution_picardLim _ hbL _ (hWc ω) (hW0 ω) y) ht
    exact ⟨Φ, h1⟩
  classical
  let Ψ : ℝ → Ω → PS N ≃ₜ PS N := fun t ω =>
    if ht : 0 ≤ t then (hex t ht ω).choose else Homeomorph.refl _
  have hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun s => W' s ω) y t) = y := fun t ht ω y => by
    simp only [Ψ, ht, ↓reduceDIte]; exact (hex t ht ω).choose_spec y
  refine ⟨Ψ, hΨ, fun t ht => ?_⟩
  set Φ : Ω → PS N → PS N := fun ω y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
    (noiseVec N ν) (fun s => W' s ω) y t
  have hΦm : Measurable (uncurry Φ) :=
    measurable_picardLim_uncurry _ hbL _ hWc hWm t
  have hΦΨ : ∀ ω z, Φ ω (Ψ t ω z) = z := fun ω z =>
    (Ψ t ω).injective (by rw [hΨ t ht ω])
  exact measurable_uncurry_inverse (Φ := Φ) (Ψ := fun ω => Ψ t ω) hΦm
    (fun ω => (Ψ t ω).symm.continuous.congr fun y => by
      rw [← (Ψ t ω).symm_apply_apply (Φ ω y), hΨ t ht ω])
    (fun ω => (Ψ t ω).continuous) hΦΨ (fun ω => hΨ t ht ω)

/-- `hin` of `levelNormQ_le_of_tendsto_integrable` for an integrable density, mark `1`
(Fubini along `markSplit`). -/
theorem ae_integrable_markSlice_one {N k m : ℕ} (h : k + m = N) {G : PS N → ℝ}
    (hG : Integrable G) :
    ∀ᵐ Zk : Fin k → Phase1, Integrable (fun Z' : Fin m → Phase1 =>
      G (castPS h ((markSplit k m).symm (Zk, Z'))) * ∏ i, (fun _ : Phase1 => (1 : ℝ)) (Z' i)) := by
  subst h
  have := sigmaFinite_volume_pi m
  have := sigmaFinite_volume_pi k
  have hF : Integrable (fun p : (Fin k → Phase1) × (Fin m → Phase1) =>
      G ((markSplit k m).symm p)) ((volume : Measure (Fin k → Phase1)).prod volume) :=
    ((measurePreserving_markSplit k m).symm _).integrable_comp_emb
      (markSplit k m).symm.measurableEmbedding |>.2 hG
  filter_upwards [hF.prod_right_ae] with Zk hZk
  simpa only [castPS_rfl, Finset.prod_const_one, mul_one] using hZk

/-- **Fixed-`j` density data** (the corresponding source passage). For an admissible `C²` launch `f` with positive
acceptance mass `m_f`, a `C²` field `E` and any inverse flow maps `Ψ` on `Ω` (noise `W'`
Brownian under `P`), the density `G(s) = auxDens P G₀ Ψ s` of the prepared law
`G₀ = preparedDensityPS χ η R m_f f` is, for every `s ∈ [0, T]`, measurable, integrable and
nonnegative, and its `G_L`-weighted level integrands `(P_k H_k)^q` (mark `1`) are integrable. -/
theorem jlevel_density_data {N : ℕ} (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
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
      (noiseVec N ν) (fun s => W' s ω) y t) = y) {q : ℝ} (hq : 1 ≤ q) :
    ∀ s ∈ Icc 0 T,
      Measurable (auxDens P (preparedDensityPS χ η R (∫ z : Fin N → Phase,
        (∏ i, f (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) f) Ψ s) ∧
      Integrable (auxDens P (preparedDensityPS χ η R (∫ z : Fin N → Phase,
        (∏ i, f (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) f) Ψ s) ∧
      (∀ z, 0 ≤ auxDens P (preparedDensityPS χ η R (∫ z : Fin N → Phase,
        (∏ i, f (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) f) Ψ s z) ∧
      ∀ k m (h : k + m = N), Integrable fun Z : Fin k → Phase1 =>
        (retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
          markedMarginalCast k m h (auxDens P (preparedDensityPS χ η R (∫ z : Fin N → Phase,
            (∏ i, f (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) f) Ψ s)
            (fun _ => (1 : ℝ)) Z) ^ q := by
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
  have hw := isC12On_const (E := Phase1) T (1 : ℝ)
  have hw0 : ∀ s ∈ Icc 0 T, ∀ z : Phase1, 0 ≤ (fun (_ : ℝ) (_ : Phase1) => (1 : ℝ)) s z :=
    fun _ _ _ => zero_le_one
  have hwB : ∀ s ∈ Icc 0 T, ∀ z : Phase1, |(fun (_ : ℝ) (_ : Phase1) => (1 : ℝ)) s z| ≤ 1 :=
    fun _ _ _ => by simp
  have hDwB : ∀ s ∈ Icc 0 T, ∀ z : Phase1,
      ‖fderiv ℝ ((fun (_ : ℝ) (_ : Phase1) => (1 : ℝ)) s) z‖ ≤ 1 :=
    fun _ _ _ => by simp
  intro s hs
  obtain ⟨hm1, hm2, -⟩ := hmass s hs.1
  rw [heq s hs.1] at hm1 hm2
  refine ⟨hm1, hm2, fun z => ?_, fun k m h => ?_⟩
  · rw [← heq s hs.1]; exact h0 s z
  · have hM := integrable_levelWeight_rpow_GL (P := P.prod μ) hB (ae_of_all _ fun _ _ => rfl) hψ
      hξ hζ hζa hb hbpos hE hEM hE2 hD2Ec hBE₁ hBE₂ hY₀' hY' hG₀ hG₀s hmap
      (preparedDensityPS_relabel χ η R mf f) hT Ψ' hΨ' hjm h0 hmass hdens hw hw0 hwB hDwB hq hs
      k m h
    rw [heq s hs.1] at hM
    obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
    refine hM.congr (ae_of_all _ fun Z => ?_)
    have h1 : 0 ≤ retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
        markedMarginalCast k m h (auxDens P G₀ Ψ s) (fun _ => (1 : ℝ)) Z :=
      mul_nonneg (Comparison.weightP_pos hGp0 _).le (markedMarginal_nonneg k m
        (fun _ => by rw [← heq s hs.1]; exact h0 s _) (fun _ => zero_le_one) Z)
    simp only [Real.norm_of_nonneg h1]

end TerminalFieldCoulomb.Hierarchy
