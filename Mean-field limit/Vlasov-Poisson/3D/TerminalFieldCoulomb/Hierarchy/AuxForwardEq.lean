import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxDynkin
import TerminalFieldCoulomb.Hierarchy.ZetaAgreement

/-!
# The forward equation of the ζ-regularized auxiliary process (`hier_smooth_regularity`)

Source (the corresponding source passage): "Use a smooth test … in the full forward equation"; (the corresponding source passage): "The weak equation then
gives its time-integrated form".  At fixed `N, ζ` (and fixed prescribed field, e.g. `E_j`), the
auxiliary process is the global strong solution of `dY = zetaAuxDrift(s, Y) ds + √(2ν) dW`
(`exists_zetaAux_strong`).

* `zetaAux_dynkin`: the weak forward equation in expectation form,
  `E f(t, Y_t) = E f(0, Y_0) + ∫_0^t E[(∂_s + L_aux) f (s, Y_s)] ds`, for every `C^{1,2}` test with
  `f`, `D_x f` and the generator drift bounded on `[0, T]` (the tests of the corresponding source passage — a compactly
  supported smooth function of the retained variables times bounded classical solutions `w` of
  the prescribed backward equation — are of this type).
* `forward_eq_of_law_density` (general): if the time marginals of `Y` have densities `G s` with
  respect to a reference measure `μ`, the densities satisfy the forward equation in weak,
  time-integrated form,
  `∫ G(t) f(t) dμ = ∫ G(0) f(0) dμ + ∫_0^t ∫ G(s) (∂_s + L) f(s) dμ ds`.
* `zetaAux_forward_eq`: its instance for the auxiliary process with `μ` = Lebesgue measure.

Not covered here: the existence of the marginal densities `G s` from the transported density and
Fubini over the noise (the transported density at a fixed noise path is
`zetaAuxPath_transported_density_weighted`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

/-- **Weak forward equation for marginal densities**: if, for `s ∈ [0, T]`, the law of `Y_s` has
density `G s` with respect to `μ` (tested against bounded measurable functions), then for every
`C^{1,2}` test `f` with `|f|`, `‖D_x f‖`, `|genDrift|` bounded on `[0, T] × E` and `t ∈ [0, T]`,
`∫ G(t) f(t) dμ = ∫ G(0) f(0) dμ + ∫_0^t ∫ G(s) genDrift(s) dμ ds`. -/
theorem forward_eq_of_law_density [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    {b : ℝ → E → E} (hb : Continuous (uncurry b)) {σ : ι → E} {Y₀ : Ω → E}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → E}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ (fun _ => ⊤) Y)
    {T : ℝ} (hT : 0 ≤ T) (μ : Measure E) (G : ℝ → E → ℝ)
    (hG : ∀ s ∈ Icc 0 T, ∀ h : E → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) ∂P = ∫ z, G s z * h z ∂μ)
    {f : ℝ → E → ℝ} (hf : HRS.IsC12On T univ f) {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C)
    (hDf : ∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C)
    (hgen : ∀ t ∈ Icc 0 T, ∀ y, |genDrift T f b σ t y| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ z, G t z * f t z ∂μ = ∫ z, G 0 z * f 0 z ∂μ +
      ∫ s in Icc 0 t, ∫ z, G s z * genDrift T f b σ s z ∂μ := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hfs : ∀ s ∈ Icc 0 T, Continuous (f s) := fun s hs =>
    hf.cont.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hs, mem_univ _⟩
  have hGc := continuousOn_genDrift hf hb σ
  have hgs : ∀ s ∈ Icc 0 T, Continuous (genDrift T f b σ s) := fun s hs =>
    hGc.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hs, mem_univ _⟩
  have key := dynkin_additive hW hb hY₀ hY hT hf hfC hDf hgen ht
  rw [hG t ht _ (hfs t ht).measurable ⟨C, hfC t ht⟩] at key
  have e0 : ∫ ω, f 0 (Y₀ ω) ∂P = ∫ z, G 0 z * f 0 z ∂μ := by
    rw [← hG 0 h0T _ (hfs 0 h0T).measurable ⟨C, hfC 0 h0T⟩]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hY.init ω]
  rw [key, e0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  exact hG s hsT _ (hgs s hsT).measurable ⟨C, hgen s hsT⟩

end General

section Aux

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}
  {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Weak forward equation of the ζ-regularized auxiliary process, expectation form** (the corresponding source passage,
the corresponding source passage): for the global strong solution of the ζ-system with a continuous prescribed field and
every `C^{1,2}` test `f` with `|f|`, `‖D_x f‖` and `|(∂_s + L_aux) f|` bounded on `[0, T] × ℝ^{6N}`,
`E f(t, Y_t) = E f(0, Y_0) + ∫_0^t E[(∂_s + L_aux) f (s, Y_s)] ds`, `t ∈ [0, T]`. -/
theorem zetaAux_dynkin [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : Continuous (uncurry E)) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → PS N → ℝ} (hf : HRS.IsC12On T univ f) {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C)
    (hDf : ∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C)
    (hgen : ∀ t ∈ Icc 0 T, ∀ y,
      |genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) t y| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ ω, f t (Y t ω) ∂P = ∫ ω, f 0 (Y₀ ω) ∂P +
      ∫ s in Icc 0 t, ∫ ω, genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) s
        (Y s ω) ∂P :=
  dynkin_additive hW (continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N) hY₀ hY hT hf hfC hDf
    hgen ht

/-- **Weak forward equation of the ζ-regularized auxiliary process, density form** (the corresponding source passage,
the corresponding source passage): if the time marginals of the auxiliary process have Lebesgue densities `G s`,
`s ∈ [0, T]`, then for every `C^{1,2}` test with `f`, `D_x f` and `(∂_s + L_aux) f` bounded,
`∫ G(t) f(t) = ∫ G(0) f(0) + ∫_0^t ∫ G(s) (∂_s + L_aux) f(s) ds`, where
`L_aux f = v · ∇_x f + F_aux · ∇_v f + ν Δ_v f` (the noise vectors are `√(2ν) e_{(i,k)}`). -/
theorem zetaAux_forward_eq [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : Continuous (uncurry E)) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {T : ℝ} (hT : 0 ≤ T) (G : ℝ → PS N → ℝ)
    (hG : ∀ s ∈ Icc 0 T, ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) ∂P = ∫ z, G s z * h z)
    {f : ℝ → PS N → ℝ} (hf : HRS.IsC12On T univ f) {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C)
    (hDf : ∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C)
    (hgen : ∀ t ∈ Icc 0 T, ∀ y,
      |genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) t y| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ z, G t z * f t z = (∫ z, G 0 z * f 0 z) +
      ∫ s in Icc 0 t, ∫ z, G s z * genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) s z :=
  forward_eq_of_law_density hW (continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N) hY₀ hY hT
    volume G hG hf hfC hDf hgen ht

end Aux

end TerminalFieldCoulomb.Hierarchy
