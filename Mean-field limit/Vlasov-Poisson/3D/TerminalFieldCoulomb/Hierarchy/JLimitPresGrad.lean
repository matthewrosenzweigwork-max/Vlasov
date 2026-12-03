import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxTransition
import TerminalFieldCoulomb.Prescribed.PresGradient

/-!
# Transition functions and their phase gradients pass to the limit `j → ∞` for a general `C¹`
prescribed field (`hier_j_limit`, barrier branch; the corresponding source passage)

Source (the corresponding source passage): "The prescribed flows and their first variations converge as well, since
`E_j, D_xE_j` converge uniformly and `D_xE` is uniformly continuous. Thus the normalizers,
terminal mass and the bounded test gradients used below pass to the limit at fixed `N, ζ`."

`approx_flows_tendsto` (pathwise flows and first variations) is passed through the expectation
over an independent Brownian motion `B_m`, for a general `C¹` field `E` (bounded `DE`, uniformly
continuous in space uniformly on `[0, T]`) and `C¹` fields `E_j` with `E_j → E`,
`DE_j → DE` uniformly on `[0, T] × ℝ³` (`ApproxTransition` treats only the VP field). A fixed
measurable continuous-path version `gp` of the noise (`exists_measurable_path`) serves all fields.

* `hasFDerivAt_presTransition_gp`: explicit gradient
  `D P_{s,t} φ (z) = E[Dφ(Ψ_{s,t}(z)) ∘ D_zΨ_{s,t}(z)]` for a `C¹` field;
* `tendsto_presTransition_fields`, `tendsto_fderiv_presTransition_fields`: `P^j_{s,t} φ (z)`
  and `D P^j_{s,t} φ (z)` converge for every `z`, `0 ≤ s ≤ t ≤ T`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space}

omit [IsProbabilityMeasure P] in
theorem presTransition_eq_gp {ν : ℝ} {gp : Ω → C(ℝ, Space)}
    (hgpe : ∀ᵐ ω ∂P, ⇑(gp ω) = noisePath Bm ν ω) (E : ℝ → Space → Space) (s t : ℝ)
    (φ : Phase → ℝ) : presTransition P Bm ν E s t φ =
      fun z => ∫ ω, φ (presFlow E (gp ω) s z t) ∂P := by
  funext z
  refine integral_congr_ae ?_
  filter_upwards [hgpe] with ω hω
  simp only [hω]

/-- The first variation of the prescribed flow is the derivative of the time-`t` map. -/
theorem hasFDerivAt_presFlow_jacobian {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {w : ℝ → Space}
    (hw : Continuous w) (s t : ℝ) (z : Phase) :
    HasFDerivAt (fun z => presFlow E w s z t) ((isC1Field_shiftField hE hw s).jac s z t) z := by
  have e : (fun z => presFlow E w s z t) =
      fun z => (isC1Field_shiftField hE hw s).lip.flow s z t + phase 0 (w t - w s) :=
    funext fun z => presFlow_eq hE.toIsLipSpaceField hw s z t
  rw [e]
  exact ((isC1Field_shiftField hE hw s).hasFDerivAt_flow s z t).add_const _

/-- The pathwise chain rule `D_z φ(Ψ_{s,t}(z)) = Dφ(Ψ_{s,t}(z)) ∘ D_zΨ_{s,t}(z)`. -/
theorem hasFDerivAt_phi_presFlow {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) (w : C(ℝ, Space))
    (s t : ℝ) (z : Phase) :
    HasFDerivAt (fun z => φ (presFlow E w s z t))
      ((fderiv ℝ φ (presFlow E w s z t)).comp (fderiv ℝ (fun z => presFlow E w s z t) z)) z := by
  rw [fderiv_presFlow_eq hE w.continuous]
  exact ((hφ.differentiable (by norm_num)) _).hasFDerivAt.comp z
    (hasFDerivAt_presFlow_jacobian hE w.continuous s t z)

omit [IsProbabilityMeasure P] in
/-- The pathwise gradient integrand `Dφ(Ψ_{s,t}(z)) ∘ D_zΨ_{s,t}(z)` is measurable in the noise. -/
theorem measurable_presGrad_gp {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) (s t : ℝ) (z : Phase) :
    Measurable fun ω => (fderiv ℝ φ (presFlow E (gp ω) s z t)).comp
      (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z) := by
  have hHm : ∀ z, Measurable fun ω => φ (presFlow E (gp ω) s z t) := fun z =>
    (hφ.continuous.comp (continuous_presFlow_path hE.toIsLipSpaceField s t z)).measurable.comp hgp
  have := measurable_fderiv_of_param hHm
    (fun ω z => (hasFDerivAt_phi_presFlow hE hφ (gp ω) s t z).differentiableAt) z
  have e : (fun ω => (fderiv ℝ φ (presFlow E (gp ω) s z t)).comp
      (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z)) =
      fun ω => fderiv ℝ (fun z => φ (presFlow E (gp ω) s z t)) z :=
    funext fun ω => (hasFDerivAt_phi_presFlow hE hφ (gp ω) s t z).fderiv.symm
  rw [e]; exact this

/-- **Explicit gradient of the transition function for a `C¹` field** (the corresponding source passage):
`D P_{s,t} φ (z) = E[Dφ(Ψ_{s,t}(z)) ∘ D_zΨ_{s,t}(z)]`, the noise taken along a measurable
continuous-path version `gp`. -/
theorem hasFDerivAt_presTransition_gp {ν : ℝ} {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp)
    (hgpe : ∀ᵐ ω ∂P, ⇑(gp ω) = noisePath Bm ν ω) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ}
    (hφ0 : ∀ z, |φ z| ≤ A₀) (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {s t : ℝ} (hst : s ≤ t)
    (z : Phase) :
    HasFDerivAt (presTransition P Bm ν E s t φ)
      (∫ ω, (fderiv ℝ φ (presFlow E (gp ω) s z t)).comp
        (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z) ∂P) z := by
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hφ1 0)
  have hGb : ∀ ω z, ‖(fderiv ℝ φ (presFlow E (gp ω) s z t)).comp
      (fderiv ℝ (fun z => presFlow E (gp ω) s z t) z)‖ ≤ A₁ * Real.exp ((1 + B) * (t - s)) :=
    fun ω z => by
      rw [fderiv_presFlow_eq hE (gp ω).continuous]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hφ1 _)
        (norm_jac_le hE (gp ω).continuous hB hDE hst z t ⟨hst, le_rfl⟩) (norm_nonneg _) hA₁)
  have hHm : ∀ z, Measurable fun ω => φ (presFlow E (gp ω) s z t) := fun z =>
    (hφ.continuous.comp (continuous_presFlow_path hE.toIsLipSpaceField s t z)).measurable.comp hgp
  rw [presTransition_eq_gp hgpe]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
    (bound := fun _ => A₁ * Real.exp ((1 + B) * (t - s))) univ_mem
    (Eventually.of_forall fun z => (hHm z).aestronglyMeasurable)
    (Integrable.of_bound (hHm z).aestronglyMeasurable A₀ (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hφ0 _))
    (measurable_presGrad_gp hgp hE hφ s t z).aestronglyMeasurable
    (Eventually.of_forall fun ω z _ => hGb ω z)
    (integrable_const _) (Eventually.of_forall fun ω z _ => hasFDerivAt_phi_presFlow hE hφ (gp ω) s t z)

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
  {Ej : ℕ → ℝ → Space → Space} {DEj : ℕ → ℝ → Space → Space →L[ℝ] Space}

/-- **Transition functions converge** (the corresponding source passage) for a general `C¹` field: `P^j_{s,t} φ (z) →
P_{s,t} φ (z)` for bounded continuous `φ` and `0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_presTransition_fields (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ} (hφb : ∀ z, |φ z| ≤ A) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (z : Phase) :
    Tendsto (fun j => presTransition P Bm ν (Ej j) s t φ z) atTop
      (𝓝 (presTransition P Bm ν E s t φ z)) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  simp only [presTransition_eq_gp hgpe]
  refine tendsto_integral_of_dominated_convergence (fun _ => A)
    (fun j => ((hφ.comp (continuous_presFlow_path (hEj j).toIsLipSpaceField s t z)).measurable.comp
      hgp).aestronglyMeasurable)
    (integrable_const A)
    (fun j => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφb _)
    (Eventually.of_forall fun ω => ?_)
  have hflow := (approx_flows_tendsto hE hEj (gp ω).continuous hT hB hDE hDEj hconvE hconvD
    huc).1.tendsto_at (show (s, z, t) ∈ presDomain T from ⟨hs, hst, htT⟩)
  exact (hφ.tendsto _).comp hflow

/-- **Gradients of the transition functions converge** (the corresponding source passage): `D P^j_{s,t} φ (z) →
D P_{s,t} φ (z)` for `C¹` bounded `φ` with bounded derivative and `0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_fderiv_presTransition_fields (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ} (hφ0 : ∀ z, |φ z| ≤ A₀)
    (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (z : Phase) :
    Tendsto (fun j => fderiv ℝ (presTransition P Bm ν (Ej j) s t φ) z) atTop
      (𝓝 (fderiv ℝ (presTransition P Bm ν E s t φ) z)) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hφ1 0)
  rw [(hasFDerivAt_presTransition_gp hgp hgpe hE hB hDE hφ hφ0 hφ1 hst z).fderiv]
  simp only [fun j => (hasFDerivAt_presTransition_gp hgp hgpe (hEj j) hB (hDEj j) hφ hφ0 hφ1
    hst z).fderiv]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => A₁ * Real.exp ((1 + B) * (t - s)))
    (fun j => (measurable_presGrad_gp hgp (hEj j) hφ s t z).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · rw [fderiv_presFlow_eq (hEj j) (gp ω).continuous]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hφ1 _)
      (norm_jac_le (hEj j) (gp ω).continuous hB (hDEj j) hst z t ⟨hst, le_rfl⟩)
      (norm_nonneg _) hA₁)
  · have h := approx_flows_tendsto hE hEj (gp ω).continuous hT hB hDE hDEj hconvE hconvD huc
    have hq : (s, z, t) ∈ presDomain T := ⟨hs, hst, htT⟩
    have h1 := h.1.tendsto_at hq
    have h2 := h.2.tendsto_at hq
    have h3 := (((hφ.continuous_fderiv (by norm_num)).tendsto _).comp h1).prodMk_nhds h2
    exact ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Phase) (F := Phase)
      (G := ℝ)).continuous.tendsto _).comp h3

end TerminalFieldCoulomb.Hierarchy
