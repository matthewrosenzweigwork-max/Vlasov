module

public import KineticRiesz.Impl.LaneC.LemPairDeriv
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# lem:pair, row 8, second range: a.e. differentiability of the score-only integral

Consumer: the second-range a.e. differentiability conjunct of `Row8Window`, hence `lem_pair`.
Route (PRD-14, node 4): Rademacher in the endpoint velocities for every `(u, positions)`, the joint
Borel set of differentiability points (`measurableSet_of_differentiableAt_with_param`), Fubini
(`Measure.ae_ae_comm`) to get, for a.e. pair, differentiability for a.e. time; then
differentiation under the integral (`intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip`).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- For a.e. pair and a.e. time, `vv ↦ R_u(Q_u(withVel zz vv))` is differentiable at the endpoint
velocities of `zz`. -/
theorem ae_ae_differentiableAt_withVel {Rf : ℝ → Phase d → Pos d}
    (hRc : Continuous (Function.uncurry Rf)) (hRL : ∀ u, ∃ C, LipschitzWith C (Rf u))
    {Q : ℝ → Phase d × Phase d → Phase d} (hQc : Continuous (Function.uncurry Q))
    (hQL : ∀ u, ∃ C, LipschitzWith C (Q u))
    {μ : Measure (Phase d × Phase d)} (hμ : μ ≪ volume) :
    ∀ᵐ zz ∂μ, ∀ᵐ u ∂(volume : Measure ℝ),
      DifferentiableAt ℝ (fun vv => Rf u (Q u (withVel zz vv))) (zz.1.2, zz.2.2) := by
  have : (volume : Measure (Pos d × Pos d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set e : (Pos d × Pos d) → (Pos d × Pos d) → Phase d × Phase d :=
    fun x vv => ((x.1, vv.1), (x.2, vv.2)) with he
  have hec : Continuous (Function.uncurry e) := by
    simp only [he]; fun_prop
  set Ψ : (ℝ × (Pos d × Pos d)) → (Pos d × Pos d) → Pos d :=
    fun p vv => Rf p.1 (Q p.1 (e p.2 vv)) with hΨ
  have hΨc : Continuous (Function.uncurry Ψ) := by
    have h1 : Continuous fun q : (ℝ × (Pos d × Pos d)) × (Pos d × Pos d) =>
        (q.1.1, Q q.1.1 (e q.1.2 q.2)) :=
      continuous_fst.fst.prodMk (hQc.comp (continuous_fst.fst.prodMk
        (hec.comp (continuous_fst.snd.prodMk continuous_snd))))
    exact hRc.comp h1
  have hS : MeasurableSet {q : (ℝ × (Pos d × Pos d)) × (Pos d × Pos d) |
      DifferentiableAt ℝ (Ψ q.1) q.2} := measurableSet_of_differentiableAt_with_param ℝ hΨc
  have hm1 : Measurable fun q : ℝ × ((Pos d × Pos d) × (Pos d × Pos d)) =>
      ((q.1, q.2.1), q.2.2) := by fun_prop
  have hS1 : MeasurableSet {q : ℝ × ((Pos d × Pos d) × (Pos d × Pos d)) |
      DifferentiableAt ℝ (Ψ (q.1, q.2.1)) q.2.2} := hm1 hS
  have hsec : ∀ u : ℝ, ∀ᵐ p ∂((volume : Measure (Pos d × Pos d)).prod
      (volume : Measure (Pos d × Pos d))), DifferentiableAt ℝ (Ψ (u, p.1)) p.2 := by
    intro u
    have hSu : MeasurableSet {p : (Pos d × Pos d) × (Pos d × Pos d) |
        DifferentiableAt ℝ (Ψ (u, p.1)) p.2} :=
      (measurable_const.prodMk measurable_id) hS1
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hSu).2 (Eventually.of_forall fun x => ?_)
    obtain ⟨C₁, h₁⟩ := hRL u
    obtain ⟨C₂, h₂⟩ := hQL u
    have h₃ : LipschitzWith 1 (e x) := by
      refine LipschitzWith.of_dist_le_mul fun vv vv' => ?_
      simp only [he, NNReal.coe_one, one_mul, Prod.dist_eq, dist_self]
      exact max_le (max_le (le_max_of_le_left dist_nonneg) (le_max_left _ _))
        (max_le (le_max_of_le_left dist_nonneg) (le_max_right _ _))
    exact (h₁.comp (h₂.comp h₃)).ae_differentiableAt
  have h2 : ∀ᵐ p ∂((volume : Measure (Pos d × Pos d)).prod (volume : Measure (Pos d × Pos d))),
      ∀ᵐ u ∂(volume : Measure ℝ), DifferentiableAt ℝ (Ψ (u, p.1)) p.2 :=
    (Measure.ae_ae_comm hS1).1 (Eventually.of_forall hsec)
  have h3 := measurePreserving_regroup.quasiMeasurePreserving.ae h2
  exact hμ.ae_le h3

/-- Differentiation under the integral with a bounded continuous frozen factor. -/
theorem differentiableAt_inner_intervalIntegral {k : ℝ → Pos d} (hk : Continuous k)
    {w : ℝ → ℝ} (hw : Continuous w) {G : ℝ → (Pos d × Pos d) → Pos d} (hGc : Continuous (Function.uncurry G))
    {x₀ : Pos d × Pos d} {u₀ t ε : ℝ} {L : ℝ≥0} (hε : 0 < ε)
    (hlip : ∀ u ∈ Icc u₀ t, LipschitzOnWith L (G u) (ball x₀ ε))
    (hd : ∀ᵐ u ∂(volume : Measure ℝ), DifferentiableAt ℝ (G u) x₀) (hut : u₀ ≤ t) :
    DifferentiableAt ℝ (fun x => ∫ u in u₀..t, w u * inner ℝ (k u) (G u x)) x₀ := by
  set F : (Pos d × Pos d) → ℝ → ℝ := fun x u => w u * inner ℝ (k u) (G u x) with hF
  have hFc : Continuous fun q : ℝ × (Pos d × Pos d) => F q.2 q.1 :=
    hw.comp continuous_fst |>.mul ((hk.comp continuous_fst).inner hGc)
  have hFc' : ∀ x, Continuous (F x) := fun x =>
    hFc.comp (continuous_id.prodMk continuous_const)
  set F' : ℝ → (Pos d × Pos d) →L[ℝ] ℝ := fun u => fderiv ℝ (fun x => F x u) x₀ with hF'
  have hF'm : Measurable F' :=
    (measurable_fderiv_with_param ℝ (f := fun u x => F x u) hFc).comp
      (measurable_id.prodMk measurable_const)
  set bound : ℝ → ℝ := fun u => |w u| * ‖k u‖ * L with hbound
  have hbc : Continuous bound := ((hw.abs).mul hk.norm).mul continuous_const
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (F := F) (F' := F') (x₀ := x₀) (bound := bound) (a := u₀) (b := t)
    (ball_mem_nhds x₀ hε) (Eventually.of_forall fun x => (hFc' x).aestronglyMeasurable)
    ((hFc' x₀).intervalIntegrable _ _) hF'm.aestronglyMeasurable
    (Eventually.of_forall fun u hu => ?_) (hbc.intervalIntegrable _ _)
    (hd.mono fun u hu _ => ?_)
  · exact h.2.differentiableAt
  · have hu' : u ∈ Icc u₀ t := by
      rw [uIoc_of_le hut] at hu; exact Ioc_subset_Icc_self hu
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hL := (hlip u hu').dist_le_mul x hx y hy
    simp only [hF, Real.dist_eq, Real.coe_nnabs, hbound]
    rw [← mul_sub, ← inner_sub_right, abs_mul]
    have h1 : |inner ℝ (k u) (G u x - G u y)| ≤ ‖k u‖ * (L * dist x y) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← dist_eq_norm]; exact hL
    rw [abs_of_nonneg (by positivity : 0 ≤ |w u| * ‖k u‖ * (L : ℝ))]
    calc |w u| * |inner ℝ (k u) (G u x - G u y)| ≤ |w u| * (‖k u‖ * (L * dist x y)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by ring
  · have hdi : DifferentiableAt ℝ (fun x => F x u) x₀ := by
      simp only [hF]
      exact (differentiableAt_const _).mul (DifferentiableAt.inner ℝ (differentiableAt_const (k u)) hu)
    exact hdi.hasFDerivAt

end KineticRiesz.Impl.LaneC.LemPairAux
