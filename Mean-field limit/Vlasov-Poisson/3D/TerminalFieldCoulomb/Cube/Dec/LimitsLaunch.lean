import Mathlib
import TerminalFieldCoulomb.Cube.Dec.LimitsZeta

/-!
# `cube_limits` (the corresponding source passage), part 3: launch disintegration and initial total variation

Source the corresponding source passage: "At fixed `N, ζ`, convergence of the flows and of the prescribed first variations
passes both the compensator and the terminal value as `j → ∞`, by bounded convergence and initial
total variation."

* `integral_pathWeightObs_eq_launch`: `E[obs(Y)] = ∫ G₀(y) E[obs(Y^y)] dy` (independence of the
  launch and the noise; `Y^y` the pathwise solution from `y`), so systems with different launch
  laws `G_{0,j}` but the same noise are compared through one noise expectation.
* `tendsto_integral_mul_of_L1`: `∫ |G_j − G| → 0`, `|I_j| ≤ C`, `I_j → I` pointwise give
  `∫ G_j I_j → ∫ G I` (initial total variation plus bounded convergence).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}
  {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Launch disintegration of the path weight** ("initial total variation", the corresponding source passage): for a global
strong solution of a globally Lipschitz additive-noise system launched from `Law(Y₀) = G₀ dz`,
`E[obs(Y)] = ∫ G₀(y) E[obs(Y^y)] dy`, `Y^y` the pathwise solution from `y` with the same noise. -/
theorem integral_pathWeightObs_eq_launch [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W) {b : ℝ → PS N → PS N} (hb : HRS.IsLipschitzDrift b)
    {σn : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N} (hY₀ : Measurable[ℱ 0] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σn Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {c₀ : ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hV0 : ∀ σ ∈ Icc 0 s, ∀ y, |V σ y| ≤ c₀)
    {g : PS N → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ y, |g y| ≤ c) (d : ℝ) :
    ∫ ω, pathWeightObs V g d s (fun σ => Y σ ω) ∂P =
      ∫ y, G₀ y * ∫ ω, pathWeightObs V g d s
        (fun σ => HRS.picardLim b σn (fun t => W t ω) y σ) ∂P := by
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  have hpath : ∀ᵐ ω ∂P, ∀ σ, 0 ≤ σ →
      Y σ ω = HRS.picardLim b σn (fun t => W t ω) (Y₀ ω) σ := by
    filter_upwards [hY.isPathSolution] with ω hω σ hσ
    exact HRS.ode_additive_unique univ isOpen_univ b hb.toLoc σn _ (hW.cont ω) (Y₀ ω) hω
      (HRS.isPathSolution_picardLim b hb σn (hW.cont ω) (hW.zero ω) (Y₀ ω))
      (fun _ _ _ => mem_univ _) (fun _ _ _ => mem_univ _) σ hσ (by simp)
  let X : Ω → {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w} := fun ω =>
    ⟨fun t => W t ω, hW.cont ω⟩
  have hXm' : Measurable[noiseSigma W] X := by
    have hf : Measurable[noiseSigma W] (fun ω t => W t ω) :=
      @Measurable.of_eval _ _ _ (noiseSigma W) _ _ fun t => measurable_noise_noiseSigma t
    exact @Measurable.subtype_mk Ω _ (noiseSigma W) _ _ _ hf (fun ω => hW.cont ω)
  have hXm : Measurable X := hXm'.mono (noiseSigma_le hW) le_rfl
  have hwmX : ∀ t, Measurable fun θ : {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w} => θ.1 t :=
    fun t => (measurable_pi_apply t).comp measurable_subtype_coe
  have hΦX := measurable_picardLim_uncurry
    (Θ := {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w}) b hb σn
    (w := fun w => w.1) (fun w => w.2) hwmX s
  have hAX := measurable_pathAction_param
    (Θ := {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w}) hb (σn := σn) (w := fun w => w.1)
    (fun w => w.2) hwmX hVm hs
  set F : {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w} × PS N → ℝ := fun p =>
    pathWeightObs V g d s (fun σ => HRS.picardLim b σn p.1.1 p.2 σ) with hF
  have hFm : Measurable F :=
    (hg.comp hΦX).mul (Real.measurable_exp.comp (measurable_const.mul hAX))
  have hFb : ∀ p, |F p| ≤ c * Real.exp (|d| * (c₀ * s)) := fun p =>
    abs_pathWeightObs_le hs hV0 hc d _
  have h1 : ∫ ω, pathWeightObs V g d s (fun σ => Y σ ω) ∂P = ∫ ω, F (X ω, Y₀ ω) ∂P := by
    refine integral_congr_ae (hpath.mono fun ω hω => ?_)
    exact pathWeightObs_congr hs fun σ hσ => hω σ hσ.1
  have hind : IndepFun X Y₀ P :=
    (IndepFun_iff_Indep X Y₀ P).2 (indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_noiseSigma hW) hXm'.comap_le) hY₀.comap_le)
  rw [h1, integral_indep_comp hXm hY₀m hind hFm hFb]
  have hint : Integrable (uncurry fun ω y => F (X ω, y)) (P.prod (P.map Y₀)) := by
    refine Integrable.of_bound (C := c * Real.exp (|d| * (c₀ * s)))
      (hFm.comp ((hXm.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hFb _)
  rw [integral_integral_swap hint, hlaw, integral_withDensity_eq_integral_toReal_smul
    hG₀m.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (hG₀0 _), smul_eq_mul]
  rfl

/-- **Bounded convergence with initial total variation** (the corresponding source passage): if `∫ |G_j − G| → 0`, `G` is
integrable, `|I_j| ≤ C` and `I_j → I` pointwise, then `∫ G_j I_j → ∫ G I`. -/
theorem tendsto_integral_mul_of_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → ℝ} {Gj : ℕ → α → ℝ} (hG : Integrable G μ) (hGj : ∀ j, Integrable (Gj j) μ)
    (hL1 : Tendsto (fun j => ∫ y, |Gj j y - G y| ∂μ) atTop (𝓝 0))
    {I : α → ℝ} {Ij : ℕ → α → ℝ} (hIj : ∀ j, AEStronglyMeasurable (Ij j) μ) {C : ℝ}
    (hIC : ∀ j y, |Ij j y| ≤ C) (hI : ∀ y, Tendsto (fun j => Ij j y) atTop (𝓝 (I y))) :
    Tendsto (fun j => ∫ y, Gj j y * Ij j y ∂μ) atTop (𝓝 (∫ y, G y * I y ∂μ)) := by
  have h1 : Tendsto (fun j => ∫ y, G y * Ij j y ∂μ) atTop (𝓝 (∫ y, G y * I y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |G y| * C)
      (fun j => hG.1.mul (hIj j)) (hG.abs.mul_const C)
      (fun j => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hIC j y) (abs_nonneg _)
    · exact (hI y).const_mul (G y)
  have hint : ∀ j, Integrable (fun y => Gj j y * Ij j y) μ := fun j =>
    (hGj j).mul_bdd (hIj j) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hIC j y)
  have hint' : ∀ j, Integrable (fun y => G y * Ij j y) μ := fun j =>
    hG.mul_bdd (hIj j) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hIC j y)
  have h2 : Tendsto (fun j => ∫ y, Gj j y * Ij j y ∂μ - ∫ y, G y * Ij j y ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j => C * ∫ y, |Gj j y - G y| ∂μ) (fun j => ?_) ?_
    · rw [← integral_sub (hint j) (hint' j), ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun y => norm_nonneg _) (((hGj j).sub hG).abs.const_mul C)
        (Eventually.of_forall fun y => ?_))
      simp only [Real.norm_eq_abs, ← sub_mul, abs_mul]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hIC j y) (abs_nonneg _)
    · simpa using hL1.const_mul C
  simpa using h2.add h1
