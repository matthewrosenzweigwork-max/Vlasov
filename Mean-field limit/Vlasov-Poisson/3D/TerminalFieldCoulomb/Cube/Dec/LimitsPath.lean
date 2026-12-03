import Mathlib
import TerminalFieldCoulomb.Cube.Dec.LimitsPotential
import TerminalFieldCoulomb.Cube.Dec.LimitsZeta
import TerminalFieldCoulomb.Cube.CubeExpMark

/-!
# `cube_limits` (the corresponding source passage), part 7: the noise expectation of the path weight as `j → ∞`

Source the corresponding source passage: "At fixed `N, ζ`, convergence of the flows and of the prescribed first variations
passes both the compensator and the terminal value as `j → ∞`, by bounded convergence".
From a fixed launch point `y` and a fixed noise path the regularized auxiliary paths converge
uniformly on `[0, t]` (Gronwall, `zeta_aux_paths_tendsto`); the moving-point convergences of
`LimitsMoving` then pass the terminal mark and (by bounded convergence in time, with the
`j`-uniform bound `abs_presPathPotential_le`) the compensator; bounded convergence in the noise
gives `I_j(y) → I(y)`.

* `presMarkObs`: the terminal mark `y ↦ ∏ᵢ e^{d(u(s, zᵢ) − m)}`, `u = P_{s,t} φ ∘ toPhaseL`.
* `abs_presMarkObs_le`, `continuous_presMarkObs`.
* `measurable_pathWeightObs_param`: joint measurability in (noise parameter, launch point).
* `tendsto_pathWeightObs_fields`: pathwise convergence (fixed noise path, fixed launch point).
* `tendsto_integral_pathWeightObs_fields`: `I_j(y) → I(y)`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

/-- The terminal mark of the cube test: `y ↦ ∏ᵢ e^{d(u(s, (xᵢ, vᵢ)) − m)}` with
`u(s, z) = P_{s,t} φ (toPhaseL z)` the transition function of the prescribed process. -/
noncomputable def presMarkObs {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (Bm : ℝ≥0 → Ω₂ → Space) (ν : ℝ) (E : ℝ → Space → Space) (φ : Phase → ℝ) (t d m s : ℝ)
    {N : ℕ} (y : PS N) : ℝ :=
  ∏ i : Fin N, cubeExpMark d m (fun s z => presTransition P₂ Bm ν E s t φ (toPhaseL z)) s
    (y.1 i, y.2 i)

section Marks

variable {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {Bm : ℝ≥0 → Ω₂ → Space} {E : ℝ → Space → Space}

theorem abs_presMarkObs_le (ν : ℝ) (E : ℝ → Space → Space) {φ : Phase → ℝ} {A : ℝ}
    (hφb : ∀ z, |φ z| ≤ A) {K m : ℝ} (hm : |m| ≤ K) (t d s : ℝ) {N : ℕ} (y : PS N) :
    |presMarkObs P₂ Bm ν E φ t d m s y| ≤ Real.exp (|d| * (A + K)) ^ N := by
  unfold presMarkObs
  rw [Finset.abs_prod]
  calc _ ≤ ∏ _i : Fin N, Real.exp (|d| * (A + K)) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          unfold cubeExpMark
          rw [abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ hm))
            (abs_nonneg _)
          exact abs_presTransition_le_of_bound P₂ Bm ν E s t hφb _
    _ = _ := by simp

theorem continuous_presMarkObs (hBm : IsBrownian3 P₂ Bm) (ν : ℝ) (hE : IsLipSpaceField E)
    {φ : Phase → ℝ} (hφ : Continuous φ) {A : ℝ} (hφb : ∀ z, |φ z| ≤ A) (t d m s : ℝ) (N : ℕ) :
    Continuous (presMarkObs (N := N) P₂ Bm ν E φ t d m s) := by
  unfold presMarkObs cubeExpMark
  refine continuous_finsetProd _ fun i _ => Real.continuous_exp.comp
    (continuous_const.mul (((continuous_presTransition_initial hBm ν hE hφ hφb s t).comp
      (toPhaseL.continuous.comp (((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd)))).sub continuous_const))

end Marks

/-- Joint measurability of the path-weighted observable of the pathwise solutions in a noise
parameter and the launch point. -/
theorem measurable_pathWeightObs_param {N : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {b : ℝ → PS N → PS N} (hb : HRS.IsLipschitzDrift b) {σn : Fin N × Fin 3 → PS N}
    {w : Θ → ℝ≥0 → Fin N × Fin 3 → ℝ} (hwc : ∀ θ, Continuous (w θ))
    (hwm : ∀ t, Measurable fun θ => w θ t) {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V))
    {g : PS N → ℝ} (hg : Measurable g) (d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Measurable fun q : Θ × PS N =>
      pathWeightObs V g d s (fun σ => HRS.picardLim b σn (w q.1) q.2 σ) :=
  (hg.comp (measurable_picardLim_uncurry (Θ := Θ) b hb σn hwc hwm s)).mul
    (Real.measurable_exp.comp (measurable_const.mul
      (measurable_pathAction_param (Θ := Θ) hb (σn := σn) hwc hwm hVm hs)))

section Fields

variable {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {Bm : ℝ≥0 → Ω₂ → Space}
  {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
  {Ej : ℕ → ℝ → Space → Space} {DEj : ℕ → ℝ → Space → Space →L[ℝ] Space}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Pathwise convergence of the path weight** (the corresponding source passage "from a common initial point and noise,
the regularized auxiliary paths converge uniformly by Gronwall"; the corresponding source passage): for a fixed continuous
noise path `w` with `w 0 = 0` and launch point `y`, the path-weighted observable of the
`E_j`-system (potential `V_j`, mark with centering `m_j`) converges to that of the `E`-system,
for `s ∈ [0, t]`. -/
theorem tendsto_pathWeightObs_fields (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {β : ℝ} (hβ : ∀ σ, b σ ≤ β)
    (hBm : IsBrownian3 P₂ Bm) (ν : ℝ) (hE : IsC1SpaceField E DE)
    (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 t ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 t ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 t, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ} (hφ0 : ∀ z, |φ z| ≤ A₀)
    (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {m : ℝ} {mj : ℕ → ℝ} (hm : Tendsto mj atTop (𝓝 m))
    (d : ℝ) {s : ℝ} (hs : s ∈ Icc 0 t) {N : ℕ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) (y : PS N) :
    Tendsto (fun j => pathWeightObs (presPathPotential ψ ξ a b (Ej j) N P₂ Bm ν φ t)
        (presMarkObs P₂ Bm ν (Ej j) φ t d (mj j) s) d s
        (fun σ => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (Ej j) N) (noiseVec N ν) w y σ)) atTop
      (𝓝 (pathWeightObs (presPathPotential ψ ξ a b E N P₂ Bm ν φ t)
        (presMarkObs P₂ Bm ν E φ t d m s) d s
        (fun σ => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y σ))) := by
  set Y := HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y with hYdef
  set Yj := fun j => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (Ej j) N) (noiseVec N ν) w y
    with hYjdef
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N
  have hbLj := fun j => isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos
    (hEj j).toIsLipSpaceField N
  have hconv : TendstoUniformlyOn Yj Y atTop (Icc 0 t) :=
    zeta_aux_paths_tendsto hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField
      (fun j => (hEj j).continuous) ht hconvE
      (HRS.isPathSolution_picardLim _ hbL _ hw hw0 y)
      (fun j => HRS.isPathSolution_picardLim _ (hbLj j) _ hw hw0 y)
      (WithTop.coe_lt_top t) (fun _ => WithTop.coe_lt_top t)
  have hpt : ∀ σ ∈ Icc 0 t, Tendsto (fun j => Yj j σ) atTop (𝓝 (Y σ)) :=
    fun σ hσ => hconv.tendsto_at hσ
  -- the terminal mark
  have hmark : Tendsto (fun j => presMarkObs P₂ Bm ν (Ej j) φ t d (mj j) s (Yj j s)) atTop
      (𝓝 (presMarkObs P₂ Bm ν E φ t d m s (Y s))) := by
    unfold presMarkObs cubeExpMark
    refine tendsto_finsetProd _ fun i _ => ?_
    refine (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (Tendsto.sub ?_ hm))
    have hz : Tendsto (fun j => toPhaseL ((Yj j s).1 i, (Yj j s).2 i)) atTop
        (𝓝 (toPhaseL ((Y s).1 i, (Y s).2 i))) :=
      (toPhaseL.continuous.tendsto _).comp
        (((((continuous_apply i).comp continuous_fst).tendsto _).comp (hpt s hs)).prodMk_nhds
          ((((continuous_apply i).comp continuous_snd).tendsto _).comp (hpt s hs)))
    exact tendsto_presTransition_fields_moving hBm ν hE hEj ht hB hDE hDEj hconvE hconvD huc
      hφ.continuous hφ0 hs.1 hs.2 le_rfl hz
  -- the compensator
  set c₀ : ℝ := N * (A₁ * Real.exp ((1 + B) * t) * ‖toPhaseL‖ * (2 * β)) with hc₀
  have hβ' : ∀ σ ∈ Icc 0 t, b σ ≤ β := fun σ _ => hβ σ
  have hint : Tendsto (fun j => ∫ σ in (0 : ℝ)..s,
        presPathPotential ψ ξ a b (Ej j) N P₂ Bm ν φ t σ (Yj j σ)) atTop
      (𝓝 (∫ σ in (0 : ℝ)..s, presPathPotential ψ ξ a b E N P₂ Bm ν φ t σ (Y σ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => c₀)
      (Eventually.of_forall fun j => ?_) (Eventually.of_forall fun j => ?_)
      intervalIntegrable_const (Eventually.of_forall fun σ hσ => ?_)
    · exact ((measurable_presPathPotential hBm ν hξ hψ ha hb hbpos (hEj j).toIsLipSpaceField
        hφ.continuous hφ0 N t).comp (measurable_id.prodMk
          (HRS.continuous_picardLim _ (hbLj j) _ hw y).measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le hs.1] at hσ
      rw [Real.norm_eq_abs]
      exact abs_presPathPotential_le hBm ν hξ hbpos (hEj j) hB (hDEj j) hφ hφ0 hφ1 hβ' N σ
        ⟨hσ.1.le, hσ.2.trans hs.2⟩ _
    · rw [uIoc_of_le hs.1] at hσ
      have hσt : σ ∈ Icc 0 t := ⟨hσ.1.le, hσ.2.trans hs.2⟩
      exact tendsto_presPathPotential_moving hξ hψ ha hbpos hBm ν hE hEj ht hB hDE hDEj hconvE
        hconvD huc hφ hφ0 hφ1 le_rfl hσt (hpt σ hσt)
  unfold pathWeightObs
  exact hmark.mul ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hint))

/-- **The noise expectation of the path weight converges** (the corresponding source passage, "by bounded convergence"):
`I_j(y) = E[obs_j(Y_j^y)] → I(y) = E[obs(Y^y)]` for every launch point `y`, with the bound
`|obs_j| ≤ e^{|d|(A₀+K)N} e^{|d| c₀ s}` uniform in `j` (`|m_j| ≤ K`). -/
theorem tendsto_integral_pathWeightObs_fields {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {β : ℝ} (hβ : ∀ σ, b σ ≤ β)
    (hBm : IsBrownian3 P₂ Bm) (ν : ℝ) (hE : IsC1SpaceField E DE)
    (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 t ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 t ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 t, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ} (hφ0 : ∀ z, |φ z| ≤ A₀)
    (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {m K : ℝ} {mj : ℕ → ℝ} (hm : Tendsto mj atTop (𝓝 m))
    (hmK : ∀ j, |mj j| ≤ K) (d : ℝ) {s : ℝ} (hs : s ∈ Icc 0 t) {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hWc : ∀ ω, Continuous fun r => W r ω)
    (hW0 : ∀ ω, W 0 ω = 0) (hWm : ∀ r, Measurable fun ω => W r ω) (y : PS N) :
    Tendsto (fun j => ∫ ω, pathWeightObs (presPathPotential ψ ξ a b (Ej j) N P₂ Bm ν φ t)
        (presMarkObs P₂ Bm ν (Ej j) φ t d (mj j) s) d s
        (fun σ => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (Ej j) N) (noiseVec N ν)
          (fun r => W r ω) y σ) ∂P) atTop
      (𝓝 (∫ ω, pathWeightObs (presPathPotential ψ ξ a b E N P₂ Bm ν φ t)
        (presMarkObs P₂ Bm ν E φ t d m s) d s
        (fun σ => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
          (fun r => W r ω) y σ) ∂P)) := by
  set c₀ : ℝ := N * (A₁ * Real.exp ((1 + B) * t) * ‖toPhaseL‖ * (2 * β)) with hc₀
  set c : ℝ := Real.exp (|d| * (A₀ + K)) ^ N with hc
  have hβ' : ∀ σ ∈ Icc 0 t, b σ ≤ β := fun σ _ => hβ σ
  refine tendsto_integral_of_dominated_convergence (fun _ => c * Real.exp (|d| * (c₀ * s)))
    (fun j => ?_) (integrable_const _) (fun j => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · have hF := measurable_pathWeightObs_param (Θ := Ω)
      (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos (hEj j).toIsLipSpaceField N)
      (σn := noiseVec N ν) (w := fun ω r => W r ω) hWc hWm
      (measurable_presPathPotential hBm ν hξ hψ ha hb hbpos (hEj j).toIsLipSpaceField
        hφ.continuous hφ0 N t)
      (continuous_presMarkObs hBm ν (hEj j).toIsLipSpaceField hφ.continuous hφ0 t d (mj j) s
        N).measurable d hs.1
    exact (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_pathWeightObs_le hs.1 (fun σ hσ y' => abs_presPathPotential_le hBm ν hξ hbpos
      (hEj j) hB (hDEj j) hφ hφ0 hφ1 hβ' N σ ⟨hσ.1, hσ.2.trans hs.2⟩ y')
      (fun y' => abs_presMarkObs_le ν (Ej j) hφ0 (hmK j) t d s y') d _
  · exact tendsto_pathWeightObs_fields hψ hξ hζ ha hb hbpos hβ hBm ν hE hEj ht hB hDE hDEj
      hconvE hconvD huc hφ hφ0 hφ1 hm d hs (hWc ω) (hW0 ω) y

end Fields

end TerminalFieldCoulomb.Cube
