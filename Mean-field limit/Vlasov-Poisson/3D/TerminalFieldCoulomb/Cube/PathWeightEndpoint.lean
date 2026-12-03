import Mathlib
import TerminalFieldCoulomb.Cube.PathWeightDensity
import TerminalFieldCoulomb.Hierarchy.MarginalDensity

/-!
# The endpoint-evaluation identity for the path weight (`cube_smooth_regularity`, the corresponding source passage)

Source the corresponding source passage: the positive bounded path functional "defines a density `F_N(s)` by endpoint
evaluation".  For a global strong solution `Y` of the additive-noise SDE launched from an
`ℱ₀`-measurable `Y₀` with `Law(Y₀) = G₀ dz`, a bounded measurable scalar potential `V` and bounded
measurable `g`,

  `E[g(Y_s) exp(-d ∫₀ˢ V(σ, Y_σ) dσ)] = ∫ pathWeightedDens(s) · g`

(`expect_path_weight_eq_integral_pathWeightedDens`), for an abstract potential `V`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Endpoint

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}

/-- Joint measurability of the path action in a parameter `θ` of the noise and the launch point. -/
theorem measurable_pathAction_param {Θ : Type*} [MeasurableSpace Θ] {b : ℝ → PS N → PS N}
    (hb : HRS.IsLipschitzDrift b) {σn : Fin N × Fin 3 → PS N}
    {w : Θ → ℝ≥0 → Fin N × Fin 3 → ℝ} (hwc : ∀ θ, Continuous (w θ))
    (hwm : ∀ t, Measurable fun θ => w θ t) {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V))
    {s : ℝ} (hs : 0 ≤ s) :
    Measurable fun q : Θ × PS N => pathAction b σn V (w q.1) s q.2 := by
  set Φ : ℝ → Θ × PS N → PS N := fun σ q => HRS.picardLim b σn (w q.1) q.2 σ with hΦ
  have hΦc : ∀ q, Continuous fun σ => Φ σ q := fun q =>
    HRS.continuous_picardLim _ hb _ (hwc q.1) q.2
  have hΦm : ∀ σ, Measurable (Φ σ) := fun σ =>
    measurable_picardLim_uncurry (Θ := Θ) b hb σn (w := w) hwc hwm σ
  have hΦj : Measurable (uncurry Φ) := measurable_uncurry_of_continuous_of_measurable hΦc hΦm
  have hF : Measurable fun p : (Θ × PS N) × ℝ => V p.2 (Φ p.2 p.1) :=
    hVm.comp (measurable_snd.prodMk (hΦj.comp (measurable_snd.prodMk measurable_fst)))
  have hint := hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) s))
  have hfun : (fun q : Θ × PS N => pathAction b σn V (w q.1) s q.2) =
      fun x => ∫ y in Ioc (0 : ℝ) s, V (x, y).2 (Φ (x, y).2 (x, y).1) := by
    funext q
    unfold pathAction
    rw [intervalIntegral.integral_of_le hs]
  rw [hfun]
  exact hint.measurable

set_option maxHeartbeats 1600000 in
/-- **Endpoint evaluation of the path weight** (the corresponding source passage): for a global strong solution `Y` launched
from `Law(Y₀) = G₀ dz`, with `Ψ ω` the volume-preserving inverses of the time-`s` path maps
(jointly measurable), a measurable potential `V` bounded by `c₀` on `[0, s]`, and bounded measurable
`g`, `E[g(Y_s) exp(-d ∫₀ˢ V(σ, Y_σ) dσ)] = ∫ F_N(s) g`, where `F_N = pathWeightedDens`. -/
theorem expect_path_weight_eq_integral_pathWeightedDens [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {b : ℝ → PS N → PS N} (hb : HRS.IsLipschitzDrift b) {σn : Fin N × Fin 3 → PS N}
    {Y₀ : Ω → PS N} (hY₀ : Measurable[ℱ 0] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σn Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    {s : ℝ} (hs : 0 ≤ s) (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim b σn (fun t => W t ω) y s) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hΨm : Measurable fun p : Ω × PS N => Ψ p.1 p.2)
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {c₀ : ℝ}
    (hV0 : ∀ σ ∈ Icc 0 s, ∀ y, |V σ y| ≤ c₀)
    {g : PS N → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ y, |g y| ≤ c) (d : ℝ) :
    ∫ ω, g (Y s ω) * Real.exp (-d * ∫ σ in (0 : ℝ)..s, V σ (Y σ ω)) ∂P =
      ∫ z, pathWeightedDens P G₀ Ψ b σn V W d s z * g z := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Cfg N)) (volume : Measure (Cfg N))
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hV0 0 ⟨le_rfl, hs⟩ 0)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  set Cw : ℝ := Real.exp (|d| * (c₀ * s)) with hCw
  have hCw0 : 0 < Cw := Real.exp_pos _
  have hwt : ∀ (w : ℝ≥0 → Fin N × Fin 3 → ℝ) y,
      |Real.exp (-d * pathAction b σn V w s y)| ≤ Cw := fun w y => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_pathAction_le b σn hV0 w ⟨hs, le_rfl⟩ y)
      (abs_nonneg _)
  -- step 1: pathwise identification of the whole path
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
    g (HRS.picardLim b σn p.1.1 p.2 s) * Real.exp (-d * pathAction b σn V p.1.1 s p.2) with hF
  have hFm : Measurable F :=
    (hg.comp hΦX).mul (Real.measurable_exp.comp (measurable_const.mul hAX))
  have hFb : ∀ p, |F p| ≤ c * Cw := fun p => by
    simp only [hF, abs_mul]
    exact mul_le_mul (hc _) (hwt _ _) (abs_nonneg _) hc0
  have h1 : ∫ ω, g (Y s ω) * Real.exp (-d * ∫ σ in (0 : ℝ)..s, V σ (Y σ ω)) ∂P =
      ∫ ω, F (X ω, Y₀ ω) ∂P := by
    refine integral_congr_ae (hpath.mono fun ω hω => ?_)
    simp only [hF, X, pathAction]
    rw [hω s hs]
    congr 3
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le hs] at hσ
    rw [hω σ hσ.1]
  have hind : IndepFun X Y₀ P :=
    (IndepFun_iff_Indep X Y₀ P).2 (indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_noiseSigma hW) hXm'.comap_le) hY₀.comap_le)
  rw [h1, integral_indep_comp hXm hY₀m hind hFm hFb]
  -- step 3: density of the launch and change of variables at fixed noise
  have hG₀int : Integrable G₀ volume := by
    have hP : ((volume : Measure (PS N)).withDensity fun y => ENNReal.ofReal (G₀ y)) univ = 1 := by
      rw [← hlaw, Measure.map_apply hY₀m MeasurableSet.univ]; simp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hP
    refine ⟨hG₀m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG₀0), hP]
    exact ENNReal.one_lt_top
  have hΦΨ : ∀ ω z, HRS.picardLim b σn (fun t => W t ω) (Ψ ω z) s = z := fun ω z =>
    (Ψ ω).injective (by rw [hΨ ω (Ψ ω z)])
  have h3 : ∀ ω, ∫ y, F (X ω, y) ∂(P.map Y₀) =
      ∫ z, G₀ (Ψ ω z) * (g z * Real.exp (-d * pathAction b σn V (fun t => W t ω) s (Ψ ω z))) := by
    intro ω
    rw [hlaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hG₀0 _), smul_eq_mul]
    rw [← (hΨμ ω).integral_comp (Ψ ω).measurableEmbedding
      (fun y => G₀ y * F (X ω, y))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hF, X, hΦΨ]
  simp only [h3]
  -- step 4: Fubini
  have hAΩ := measurable_pathAction_param (Θ := Ω) hb (σn := σn) (w := fun ω t => W t ω)
    (fun ω => hW.cont ω) (fun t => (hW.adapted t).mono (ℱ.le _) le_rfl) hVm hs
  have hGint : Integrable (fun p : Ω × PS N => G₀ (Ψ p.1 p.2)) (P.prod volume) := by
    rw [integrable_prod_iff ((hG₀m.comp hΨm).aestronglyMeasurable
      (f := fun p : Ω × PS N => G₀ (Ψ p.1 p.2)))]
    have hω : ∀ ω, Integrable (fun z => G₀ (Ψ ω z)) volume := fun ω =>
      (hΨμ ω).integrable_comp_emb (Ψ ω).measurableEmbedding |>.2 hG₀int
    refine ⟨Eventually.of_forall hω, ?_⟩
    have : ∀ ω, ∫ z, ‖G₀ (Ψ ω z)‖ = ∫ y, G₀ y := fun ω => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hG₀0 _)]
      exact (hΨμ ω).integral_comp (Ψ ω).measurableEmbedding G₀
    simp only [this]
    exact integrable_const _
  have hmeas : Measurable fun p : Ω × PS N => G₀ (Ψ p.1 p.2) *
      (g p.2 * Real.exp (-d * pathAction b σn V (fun t => W t p.1) s (Ψ p.1 p.2))) :=
    (hG₀m.comp hΨm).mul ((hg.comp measurable_snd).mul (Real.measurable_exp.comp
      (measurable_const.mul (hAΩ.comp (measurable_fst.prodMk hΨm)))))
  have hint : Integrable (uncurry fun ω z => G₀ (Ψ ω z) *
      (g z * Real.exp (-d * pathAction b σn V (fun t => W t ω) s (Ψ ω z)))) (P.prod volume) := by
    refine hGint.mul_bdd (g := fun p : Ω × PS N => g p.2 * Real.exp (-d * pathAction b σn V (fun t => W t p.1) s
        (Ψ p.1 p.2))) (c := c * Cw) ?_ (Eventually.of_forall fun p => ?_)
    · exact ((hg.comp measurable_snd).mul (Real.measurable_exp.comp
        (measurable_const.mul (hAΩ.comp (measurable_fst.prodMk hΨm))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hc _) (hwt _ _) (abs_nonneg _) hc0
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  unfold pathWeightedDens
  show ∫ ω, _ ∂P = (∫ ω, _ ∂P) * g z
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  ring

end Endpoint

end TerminalFieldCoulomb.Hierarchy
