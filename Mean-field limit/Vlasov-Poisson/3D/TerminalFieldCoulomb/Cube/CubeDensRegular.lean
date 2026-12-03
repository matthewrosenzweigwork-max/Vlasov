import Mathlib
import TerminalFieldCoulomb.Cube.CubePsiUnique
import TerminalFieldCoulomb.Cube.CubeLqSmoothObl

/-!
# Regularity of the cube density at one time for any inverse-flow family (5c item i7, glue)

`cube_dens_regular`: for ONE `(k+m)`-particle cube system and any inverse-flow family `Ψ`, at every
`s ∈ [0,T]` the density `cubeDens … Ψ s` is measurable, integrable and nonnegative (the `hG`, `hGi`,
`hG0` of `cube_absorbed_data_level`).  Transported from the family of `cube_GL_smooth_integrability`
by `cubeDens_eq_of_inverse_flow`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Measurable, integrable, nonnegative cube density at `s ∈ [0,T]`**: see the module docstring. -/
theorem cube_dens_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hζa : ζ < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B) {ν : ℝ}
    (hν : 0 ≤ ν)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν) Y₀
      (fun _ => ⊤) Y)
    {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀) (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ)
    (hR : 0 < R) (hN : 1 ≤ (k + m)) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := k + m) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T)
    {Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
      (noiseVec (k + m) ν) (fun r => W r ω) y s) = y)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Measurable (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s) ∧
    Integrable (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s) ∧
    ∀ y, 0 ≤ cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s y := by
  obtain ⟨Ψ₀, h1, h2, -⟩ := cube_GL_smooth_integrability k m hW hψ hξ hζ ha hζa hb hbpos hρ hρc hρ0
    hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT
  have hG := cubeDens_eq_of_inverse_flow (P := P) (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀)
    (P₂ := P₂) (Bm := Bm) (x := x) (ℓ := ℓ) (d := d) (T := T) hΨ
    (fun s hs ω y => (h1 s hs ω).2 y) s hs.1
  rw [hG]
  obtain ⟨m1, m2, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testH.{u} hψ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField (k + m)
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  have hWc : ∀ ω, Continuous fun t => W t ω := fun ω => hW.cont ω
  have hWm : ∀ t, Measurable fun ω => W t ω := fun t => (hW.adapted t).mono (ℱ.le _) le_rfl
  have hGcm := measurable_pathWeightedDens_clamped (P := P) hbL hWc hWm hVm hT.le hG₀m d Ψ₀
    (fun s hs ω y => (h1 s hs ω).2 y)
  refine ⟨?_, pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν
      hG₀m hM₀ hR'0 hR' d hT.le hVm hV0 hs (Ψ₀ s) (fun ω y => (h1 s hs.1 ω).2 y) (h2 s hs.1),
    fun y => pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y⟩
  have := hGcm.comp ((measurable_const (a := s)).prodMk (measurable_id (α := PS (k + m))))
  convert this using 1
  funext y
  simp only [Function.comp, id, cubeDens, tclamp_eq hs]

end TerminalFieldCoulomb.Cube
