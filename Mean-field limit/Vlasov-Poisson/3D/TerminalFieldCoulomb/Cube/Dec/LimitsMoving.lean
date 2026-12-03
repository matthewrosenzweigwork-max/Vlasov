import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitPresGrad
import TerminalFieldCoulomb.Hierarchy.LqFluxMeas
import TerminalFieldCoulomb.Cube.PathPotentialPres

/-!
# `cube_limits` (the corresponding source passage), part 4: pointwise convergence of the path-weight ingredients

Source the corresponding source passage: "convergence of the flows and of the prescribed first variations passes both the
compensator and the terminal value as `j → ∞`".  For `C¹` fields `E_j → E`, `DE_j → DE`
uniformly on `[0, T] × ℝ³` with `DE` uniformly continuous (the hypotheses of
`approx_flows_tendsto`), the ingredients converge at CONVERGING arguments (the auxiliary paths
move with `j`):

* `tendsto_presFlow_moving`: flows and first variations at `z_j → z`;
* `tendsto_presTransition_fields_moving`, `tendsto_fderiv_presTransition_fields_moving`:
  `u_j(s, z_j) → u(s, z)`, `∇u_j(s, z_j) → ∇u(s, z)`;
* `tendsto_clipTerm_moving`: `c_i^j(σ, x_j) → c_i(σ, x)`;
* `fderiv_presTransition_toPhaseL`, `tendsto_presPathPotential_moving`:
  `V_j(σ, y_j) → V(σ, y)` for the compensator potential `V = ∑ᵢ cᵢ·∇_v u(σ, zᵢ)`;
* `tendsto_centering_launch`: `m_j = ∫ f_{0,j} u_j(0) → m = ∫ f₀ u(0)`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space}
  {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
  {Ej : ℕ → ℝ → Space → Space} {DEj : ℕ → ℝ → Space → Space →L[ℝ] Space}

/-- `|P_{s,t} φ| ≤ A` for `|φ| ≤ A` (probability noise). -/
theorem abs_presTransition_le_of_bound (P' : Measure Ω) [IsProbabilityMeasure P']
    (Bm : ℝ≥0 → Ω → Space) (ν : ℝ) (E : ℝ → Space → Space) (s t : ℝ) {φ : Phase → ℝ} {A : ℝ}
    (hA : ∀ z, |φ z| ≤ A) (z : Phase) : |presTransition P' Bm ν E s t φ z| ≤ A := by
  unfold presTransition
  have := norm_integral_le_of_norm_le_const (μ := P') (C := A)
    (f := fun ω => φ (presFlow E (noisePath Bm ν ω) s z t))
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hA _)
  simpa [Real.norm_eq_abs] using this

/-- Uniform flow convergence composed with converging initial points (fixed `s ≤ t ≤ T`). -/
theorem tendsto_presFlow_moving (hE : IsC1SpaceField E DE)
    (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {w : ℝ → Space} (hw : Continuous w) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {z : Phase} {zj : ℕ → Phase}
    (hz : Tendsto zj atTop (𝓝 z)) :
    Tendsto (fun j => presFlow (Ej j) w s (zj j) t) atTop (𝓝 (presFlow E w s z t)) ∧
    Tendsto (fun j => fderiv ℝ (fun z => presFlow (Ej j) w s z t) (zj j)) atTop
      (𝓝 (fderiv ℝ (fun z => presFlow E w s z t) z)) := by
  have h := approx_flows_tendsto hE hEj hw hT hB hDE hDEj hconvE hconvD huc
  set g : Phase → ℝ × Phase × ℝ := fun z => (s, z, t) with hg
  have hpre : g ⁻¹' presDomain T = univ := by
    ext z; simp [g, presDomain, hs, hst, htT]
  have h1 := h.1.comp g
  have h2 := h.2.comp g
  rw [hpre] at h1 h2
  have hzw : Tendsto zj atTop (𝓝[univ] z) := by rwa [nhdsWithin_univ]
  refine ⟨h1.tendsto_comp ?_ hzw, h2.tendsto_comp ?_ hzw⟩
  · exact (continuous_presFlow_initial w s t).continuousWithinAt
  · have e : ((fun q : ℝ × Phase × ℝ => fderiv ℝ (fun z => presFlow E w q.1 z q.2.2) q.2.1) ∘ g) =
        fun z => (isC1Field_shiftField hE hw s).jac s z t := funext fun z => by
      simp only [comp_apply, g]; exact fderiv_presFlow_eq hE hw s z t
    rw [e]
    exact ((isC1Field_shiftField hE hw s).continuous_jac.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousWithinAt

/-- **Transition functions at converging points** (the corresponding source passage, the corresponding source passage): `P^j_{s,t} φ (z_j) → P_{s,t} φ (z)`
for bounded continuous `φ`, `z_j → z`, `0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_presTransition_fields_moving (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ} (hφb : ∀ z, |φ z| ≤ A) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {z : Phase} {zj : ℕ → Phase}
    (hz : Tendsto zj atTop (𝓝 z)) :
    Tendsto (fun j => presTransition P Bm ν (Ej j) s t φ (zj j)) atTop
      (𝓝 (presTransition P Bm ν E s t φ z)) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  simp only [presTransition_eq_gp hgpe]
  refine tendsto_integral_of_dominated_convergence (fun _ => A)
    (fun j => ((hφ.comp (continuous_presFlow_path (hEj j).toIsLipSpaceField s t (zj j))).measurable.comp
      hgp).aestronglyMeasurable)
    (integrable_const A)
    (fun j => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφb _)
    (Eventually.of_forall fun ω => ?_)
  exact (hφ.tendsto _).comp (tendsto_presFlow_moving hE hEj (gp ω).continuous hT hB hDE hDEj
    hconvE hconvD huc hs hst htT hz).1

/-- **Gradients of the transition functions at converging points** (the corresponding source passage "the prescribed first
variations converge", the corresponding source passage): `D P^j_{s,t} φ (z_j) → D P_{s,t} φ (z)` for `C¹` bounded `φ` with
bounded derivative, `z_j → z`, `0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_fderiv_presTransition_fields_moving (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ} (hφ0 : ∀ z, |φ z| ≤ A₀)
    (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {z : Phase} {zj : ℕ → Phase} (hz : Tendsto zj atTop (𝓝 z)) :
    Tendsto (fun j => fderiv ℝ (presTransition P Bm ν (Ej j) s t φ) (zj j)) atTop
      (𝓝 (fderiv ℝ (presTransition P Bm ν E s t φ) z)) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hφ1 0)
  rw [(hasFDerivAt_presTransition_gp hgp hgpe hE hB hDE hφ hφ0 hφ1 hst z).fderiv]
  simp only [fun j => (hasFDerivAt_presTransition_gp hgp hgpe (hEj j) hB (hDEj j) hφ hφ0 hφ1
    hst (zj j)).fderiv]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => A₁ * Real.exp ((1 + B) * (t - s)))
    (fun j => (measurable_presGrad_gp hgp (hEj j) hφ s t (zj j)).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · rw [fderiv_presFlow_eq (hEj j) (gp ω).continuous]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hφ1 _)
      (norm_jac_le (hEj j) (gp ω).continuous hB (hDEj j) hst (zj j) t ⟨hst, le_rfl⟩)
      (norm_nonneg _) hA₁)
  · have h := tendsto_presFlow_moving hE hEj (gp ω).continuous hT hB hDE hDEj hconvE hconvD huc
      hs hst htT hz
    have h3 := (((hφ.continuous_fderiv (by norm_num)).tendsto _).comp h.1).prodMk_nhds h.2
    exact ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Phase) (F := Phase)
      (G := ℝ)).continuous.tendsto _).comp h3

/-- **The clip compensator at converging configurations** (the corresponding source passage): for `E_j → E` uniformly on
`[0, T] × ℝ³`, continuous `E`, `σ ∈ [0, T]` and `x_j → x`, `c_i^j(σ, x_j) → c_i(σ, x)`. -/
theorem tendsto_clipTerm_moving {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) {b : ℝ → ℝ} (hbpos : ∀ s, 0 < b s)
    (hEc : Continuous (uncurry E)) {T : ℝ}
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    {N : ℕ} {σ : ℝ} (hσ : σ ∈ Icc 0 T) {x : Cfg N} {xj : ℕ → Cfg N}
    (hx : Tendsto xj atTop (𝓝 x)) (i : Fin N) :
    Tendsto (fun j => clipTerm ψ ξ a b (Ej j) N σ (xj j) i) atTop
      (𝓝 (clipTerm ψ ξ a b E N σ x i)) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_clip hξ
  have hxi : Tendsto (fun j => (σ, xj j i)) atTop (𝓝[Icc 0 T ×ˢ univ] (σ, x i)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
      (((continuous_apply i).tendsto _).comp hx), Eventually.of_forall fun j => ⟨hσ, trivial⟩⟩
  have hE := hconvE.tendsto_comp hEc.continuousWithinAt hxi
  have hA : Tendsto (fun j => empSmoothField ψ a N (xj j) (xj j i)) atTop
      (𝓝 (empSmoothField ψ a N x (x i))) := by
    have hc : Continuous fun y : Cfg N => empSmoothField ψ a N y (y i) :=
      (continuous_apply i).comp (contDiff_empSmoothField hψ ha (n := 0) N).continuous
    exact (hc.tendsto x).comp hx
  unfold clipTerm
  exact ((hL (b σ) (hbpos σ)).continuous.tendsto _).comp (hA.sub hE)

/-- The phase-`L` composition of the transition function is differentiable, with derivative
`D P_{s,t} φ (toPhaseL z) ∘ toPhaseL`, for a `C¹` field and `C¹` bounded `φ` with bounded
derivative, `s ≤ t`. -/
theorem fderiv_presTransition_toPhaseL (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B)
    {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ} (hφ0 : ∀ z, |φ z| ≤ A₀)
    (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {s t : ℝ} (hst : s ≤ t) (z : Phase1) :
    fderiv ℝ (fun z : Phase1 => presTransition P Bm ν E s t φ (toPhaseL z)) z =
      (fderiv ℝ (presTransition P Bm ν E s t φ) (toPhaseL z)).comp toPhaseL := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  have h := hasFDerivAt_presTransition_gp hgp hgpe hE hB hDE hφ hφ0 hφ1 hst (toPhaseL z)
  rw [h.fderiv]
  exact (h.comp z toPhaseL.hasFDerivAt).fderiv

/-- **The path potential at converging configurations** (the corresponding source passage: "convergence of the flows and of
the prescribed first variations passes the compensator"): for `σ ∈ [0, t]`, `t ≤ T`, and
`y_j → y`, `V_j(σ, y_j) → V(σ, y)`, `V = ∑ᵢ cᵢ·∇_v u(σ, zᵢ)` (`presPathPotential`). -/
theorem tendsto_presPathPotential_moving {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) {b : ℝ → ℝ} (hbpos : ∀ s, 0 < b s)
    (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ} (hφ0 : ∀ z, |φ z| ≤ A₀)
    (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {t : ℝ} (htT : t ≤ T) {σ : ℝ} (hσ : σ ∈ Icc 0 t)
    {N : ℕ} {y : PS N} {yj : ℕ → PS N} (hy : Tendsto yj atTop (𝓝 y)) :
    Tendsto (fun j => presPathPotential ψ ξ a b (Ej j) N P Bm ν φ t σ (yj j)) atTop
      (𝓝 (presPathPotential ψ ξ a b E N P Bm ν φ t σ y)) := by
  simp only [presPathPotential_eq_of_mem hσ]
  unfold pathPotential
  refine tendsto_finsetSum _ fun i _ => ?_
  have hz : Tendsto (fun j => toPhaseL ((yj j).1 i, (yj j).2 i)) atTop
      (𝓝 (toPhaseL (y.1 i, y.2 i))) := by
    refine (toPhaseL.continuous.tendsto _).comp ?_
    exact ((((continuous_apply i).comp continuous_fst).tendsto _).comp hy).prodMk_nhds
      ((((continuous_apply i).comp continuous_snd).tendsto _).comp hy)
  have hD := tendsto_fderiv_presTransition_fields_moving hBm ν hE hEj hT hB hDE hDEj hconvE
    hconvD huc hφ hφ0 hφ1 hσ.1 hσ.2 htT hz
  have hσT : σ ∈ Icc 0 T := ⟨hσ.1, hσ.2.trans htT⟩
  have hc := tendsto_clipTerm_moving (b := b) hξ hψ ha hbpos hE.continuous hconvE hσT
    (((continuous_fst).tendsto _).comp hy) i
  simp only [fderiv_presTransition_toPhaseL hBm ν hE hB hDE hφ hφ0 hφ1 hσ.2,
    fun j => fderiv_presTransition_toPhaseL hBm ν (hEj j) hB (hDEj j) hφ hφ0 hφ1 hσ.2,
    ContinuousLinearMap.comp_apply]
  have hcomp := (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Phase) (F := ℝ)).continuous.tendsto
    _).comp (hD.prodMk_nhds ((toPhaseL.continuous.tendsto _).comp
      ((tendsto_const_nhds (x := (0 : Space))).prodMk_nhds hc))))
  exact hcomp

/-- **The centering constants converge** (the corresponding source passage): `m_j = ∫ f_{0,j} u_j(0) → m = ∫ f₀ u(0)` for
launch densities with a common support radius `R₀` and bound `M₀`, converging pointwise. -/
theorem tendsto_centering_launch (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ} (hφb : ∀ z, |φ z| ≤ A) {t : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) {f₀ : Phase → ℝ} {fj : ℕ → Phase → ℝ}
    (hfjc : ∀ j, Continuous (fj j)) {R₀ M₀ : ℝ} (hRM : ∀ j z, (R₀ < ‖z‖ → fj j z = 0) ∧ |fj j z| ≤ M₀)
    (hpt : ∀ z, Tendsto (fun j => fj j z) atTop (𝓝 (f₀ z))) :
    Tendsto (fun j => ∫ y, fj j y * presTransition P Bm ν (Ej j) 0 t φ y) atTop
      (𝓝 (∫ y, f₀ y * presTransition P Bm ν E 0 t φ y)) := by
  refine tendsto_integral_of_dominated_convergence
    ((Metric.closedBall (0 : Phase) R₀).indicator fun _ => M₀ * A) (fun j => ?_) ?_
    (fun j => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  · exact ((hfjc j).mul (continuous_presTransition_initial hBm ν (hEj j).toIsLipSpaceField hφ
      hφb 0 t)).aestronglyMeasurable
  · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  · rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : ‖y‖ ≤ R₀
    · rw [indicator_of_mem (by simpa using hy)]
      exact mul_le_mul (hRM j y).2 (abs_presTransition_le_of_bound P Bm ν _ 0 t hφb y) (abs_nonneg _)
        ((abs_nonneg _).trans (hRM j y).2)
    · rw [(hRM j y).1 (not_le.1 hy), indicator_of_notMem (by simpa using hy)]
      simp
  · exact (hpt y).mul (tendsto_presTransition_fields hBm ν hE hEj hT hB hDE hDEj hconvE hconvD huc
      hφ hφb le_rfl ht htT y)

end TerminalFieldCoulomb.Cube
