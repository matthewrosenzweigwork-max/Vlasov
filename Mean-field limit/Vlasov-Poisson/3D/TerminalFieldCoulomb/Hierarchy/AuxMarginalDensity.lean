import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalDensity
import TerminalFieldCoulomb.Hierarchy.AuxForwardEq
import TerminalFieldCoulomb.Hierarchy.ZetaTransportGlobal

/-!
# Existence of the auxiliary marginal densities `G_N(s)` (`hier_smooth_regularity`)

Source (the corresponding source passage): "After subtracting the Brownian velocity increments, the smooth auxiliary flow
preserves phase volume. … The density given the noise history is the transported initial
density."  At fixed `N, ζ` and a `C¹` prescribed field (e.g. `E_j`), with an `ℱ₀`-measurable launch
of Lebesgue density `G₀`, the time-`t` marginal of the ζ-regularized auxiliary process has the
Lebesgue density

  `G_N(t, z) = E_W[G₀(Ψ^W_t z)] = ∫ G₀(Ψ_t(ω) z) dP(ω)`,

where `Ψ_t(ω)` is the volume-preserving inverse of the time-`t` path map driven by `W(ω)`
(`zetaAux_marginal_density`).  It is nonnegative and bounded by any bound of `G₀`.  This
discharges the hypothesis `hG` of `zetaAux_forward_eq` (`zetaAux_forward_eq_of_density`): the
forward equation in density form now holds for the explicit `G_N`.

Not covered here: support boxes uniform in the noise, phase derivatives of `G_N`, polynomial-weight
integrability of `G_N` and fluxes, and the time-integrated `L^q` identity.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}
  {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Auxiliary marginal densities** (the corresponding source passage).  For the global strong solution `Y` of the
ζ-regularized auxiliary system with a `C¹` prescribed field, launched from an `ℱ₀`-measurable `Y₀`
with `Law(Y₀) = G₀ dz` (`G₀ ≥ 0` measurable), there are volume-preserving homeomorphisms `Ψ t ω`
inverting the time-`t` path maps `y₀ ↦ Φ^{W(ω)}_t y₀` (`HRS.picardLim`), jointly measurable in
`(ω, z)`, such that `G_N(t, z) := ∫ G₀(Ψ t ω z) dP(ω)` is a Lebesgue density of `Y_t` for every
`t ≥ 0` (tested against bounded measurable `h`), `G_N ≥ 0`, and `G_N ≤ M` whenever `G₀ ≤ M`. -/
theorem zetaAux_marginal_density [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : Measurable[ℱ 0] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y)) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω, MeasurePreserving (Ψ t ω) volume volume ∧
        ∀ y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
          (fun s => W s ω) y t) = y) ∧
      (∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2) ∧
      (∀ t, 0 ≤ t → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y t ω) ∂P = ∫ z, (∫ ω, G₀ (Ψ t ω z) ∂P) * h z) ∧
      (∀ t z, 0 ≤ ∫ ω, G₀ (Ψ t ω z) ∂P) ∧
      (∀ M : ℝ, (∀ y, G₀ y ≤ M) → ∀ t z, ∫ ω, G₀ (Ψ t ω z) ∂P ≤ M) := by
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N
  have hex : ∀ t, 0 ≤ t → ∀ ω, ∃ Ψ : PS N ≃ₜ PS N, MeasurePreserving Ψ volume volume ∧
      ∀ y, Ψ (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
        (fun s => W s ω) y t) = y := by
    intro t ht ω
    obtain ⟨Ψ, hmp, h1, -⟩ := zetaAuxPath_transported_density hψ hξ hζ ha hb hbpos hE N
      (ν := ν) (hW.cont ω) (Y := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W s ω) y)
      (fun y => HRS.isPathSolution_picardLim _ hbL _ (hW.cont ω) (hW.zero ω) y) ht
    exact ⟨Ψ, hmp, h1⟩
  classical
  let Ψ : ℝ → Ω → PS N ≃ₜ PS N := fun t ω =>
    if ht : 0 ≤ t then (hex t ht ω).choose else Homeomorph.refl _
  have hΨ : ∀ t (ht : 0 ≤ t) ω, MeasurePreserving (Ψ t ω) volume volume ∧
      ∀ y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
        (fun s => W s ω) y t) = y := by
    intro t ht ω
    simp only [Ψ, ht, ↓reduceDIte]
    exact (hex t ht ω).choose_spec
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  refine ⟨Ψ, hΨ, fun t ht => ?_, fun t ht h hh ⟨c, hc⟩ => ?_, fun t z => ?_, ?_⟩
  · set Φ : Ω → PS N → PS N := fun ω y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun s => W s ω) y t
    have hΦm : Measurable (uncurry Φ) :=
      measurable_picardLim_uncurry _ hbL _ (fun ω => hW.cont ω)
        (fun s => (hW.adapted s).mono (ℱ.le _) le_rfl) t
    have hΦΨ : ∀ ω z, Φ ω (Ψ t ω z) = z := fun ω z =>
      (Ψ t ω).injective (by rw [(hΨ t ht ω).2])
    exact measurable_uncurry_inverse (Φ := Φ) (Ψ := fun ω => Ψ t ω) hΦm
      (fun ω => (Ψ t ω).symm.continuous.congr fun y => by
        rw [← (Ψ t ω).symm_apply_apply (Φ ω y), (hΨ t ht ω).2])
      (fun ω => (Ψ t ω).continuous) hΦΨ (fun ω => (hΨ t ht ω).2)
  · have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Cfg N))
      (volume : Measure (Cfg N))
    exact integral_comp_eq_integral_avgDensity hW hbL hY₀ hY hG₀m hG₀0 hlaw ht (Ψ t)
      (fun ω => (hΨ t ht ω).2) (fun ω => (hΨ t ht ω).1) hh hc
  · exact integral_nonneg fun ω => hG₀0 _
  · intro M hM t z
    calc ∫ ω, G₀ (Ψ t ω z) ∂P ≤ ∫ _ω, M ∂P := by
          by_cases hi : Integrable (fun ω => G₀ (Ψ t ω z)) P
          · exact integral_mono hi (integrable_const M) fun ω => hM _
          · rw [integral_undef hi]; simp only [integral_const, probReal_univ, one_smul]
            exact (hG₀0 0).trans (hM 0)
      _ = M := by simp

/-- **The forward equation for the auxiliary marginal densities** (the corresponding source passage, the corresponding source passage), with the
hypothesis `hG` of `zetaAux_forward_eq` discharged by `zetaAux_marginal_density`: for every
`C^{1,2}` test `f` with `f`, `D_x f` and `(∂_s + L_aux) f` bounded on `[0, T] × ℝ^{6N}` and
`t ∈ [0, T]`, `∫ G_N(t) f(t) = ∫ G_N(0) f(0) + ∫_0^t ∫ G_N(s) (∂_s + L_aux) f(s) ds`. -/
theorem zetaAux_forward_eq_of_density [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W)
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
          (fun s => W s ω) y t) = y) ∧
      ∀ {T : ℝ}, 0 ≤ T → ∀ {f : ℝ → PS N → ℝ}, HRS.IsC12On T univ f → ∀ {C : ℝ},
        (∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C) →
        (∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
        (∀ t ∈ Icc 0 T, ∀ y,
          |genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) t y| ≤ C) →
        ∀ {t : ℝ}, t ∈ Icc 0 T →
          ∫ z, (∫ ω, G₀ (Ψ t ω z) ∂P) * f t z = (∫ z, (∫ ω, G₀ (Ψ 0 ω z) ∂P) * f 0 z) +
            ∫ s in Icc 0 t, ∫ z, (∫ ω, G₀ (Ψ s ω z) ∂P) *
              genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) s z := by
  obtain ⟨Ψ, hΨ, -, hdens, -⟩ :=
    zetaAux_marginal_density hW hψ hξ hζ ha hb hbpos hE (hY₀ 0) hY hG₀m hG₀0 hlaw
  refine ⟨Ψ, hΨ, fun hT f hf C hfC hDf hgen t ht => ?_⟩
  exact zetaAux_forward_eq hW hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField.continuous hY₀ hY hT
    (fun s z => ∫ ω, G₀ (Ψ s ω z) ∂P) (fun s hs h hh hc => hdens s hs.1 h hh hc) hf hfC hDf
    hgen ht

end TerminalFieldCoulomb.Hierarchy
