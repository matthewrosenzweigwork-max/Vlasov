module

public import KineticRiesz.LaneG.FailureProduct
public import KineticRiesz.Impl.LaneC.FailIII.CpPi
public import KineticRiesz.Frozen.Shared.prodLaw

/-!
# th:failure (iii), node Fiii5 (5d/5e): generic aggregation of the member sums

* `agg_sum`: the sum over the member-choices `a : Fin k → Fin m` of the iterated integrals
  `∫⁻ xs ∫⁻ ys in T, ∏ l, Φ (a l) (xs l) (ys l)` is `M ^ k ∫⁻ ys in T, ∏ l, c (ys l)` when the one-member kernels satisfy
  `∑ b, ∫⁻ x, Φ b x y ∂μ = M * c y` (Tonelli plus `Finset.prod_univ_sum` plus the product-measure integral of a product).
* `pushLE`: the integral of an arbitrary function against `(μ.map g)^{⊗k}` is bounded by the integral of its pullback against `μ^{⊗k}`
  (no measurability of the integrand or of `g`, only `AEMeasurable g μ`).
* `prodLaw_apply`: `prodLaw f k B = ∫⁻ ys in B, ∏ l, ofReal (f (ys l))`.
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

theorem agg_sum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) [SigmaFinite ν] (k m : ℕ) (Φ : Fin m → X → Y → ℝ≥0∞)
    (hΦ : ∀ b, Measurable (Function.uncurry (Φ b))) (c : Y → ℝ≥0∞) (hc : Measurable c) (M : ℝ≥0∞)
    (hcM : ∀ y, ∑ b, ∫⁻ x, Φ b x y ∂μ = M * c y) {T : Set (Fin k → Y)} (hT : MeasurableSet T) :
    ∑ a : Fin k → Fin m, ∫⁻ xs, ∫⁻ ys in T, ∏ l, Φ (a l) (xs l) (ys l)
        ∂(Measure.pi fun _ : Fin k => ν) ∂(Measure.pi fun _ : Fin k => μ) =
      M ^ k * ∫⁻ ys in T, ∏ l, c (ys l) ∂(Measure.pi fun _ : Fin k => ν) := by
  have hev : ∀ (b : Fin m) (l : Fin k),
      Measurable fun p : (Fin k → X) × (Fin k → Y) => Φ b (p.1 l) (p.2 l) := fun b l =>
    (hΦ b).comp (f := fun p : (Fin k → X) × (Fin k → Y) => (p.1 l, p.2 l))
      (((measurable_pi_apply l).comp measurable_fst).prodMk ((measurable_pi_apply l).comp measurable_snd))
  have hP : ∀ a : Fin k → Fin m,
      Measurable (fun p : (Fin k → X) × (Fin k → Y) => ∏ l, Φ (a l) (p.1 l) (p.2 l)) := fun a =>
    Finset.measurable_prod _ fun l _ => hev (a l) l
  have hPx : ∀ (a : Fin k → Fin m) (xs : Fin k → X),
      Measurable (fun ys : Fin k → Y => ∏ l, Φ (a l) (xs l) (ys l)) := fun a xs =>
    (hP a).comp measurable_prodMk_left
  have hinner : ∀ a : Fin k → Fin m, Measurable fun xs : Fin k → X =>
      ∫⁻ ys in T, ∏ l, Φ (a l) (xs l) (ys l) ∂(Measure.pi fun _ : Fin k => ν) := fun a =>
    Measurable.lintegral_prod_right' (ν := (Measure.pi fun _ : Fin k => ν).restrict T) (hP a)
  rw [← lintegral_finset_sum _ fun a _ => hinner a]
  have h1 : ∀ xs : Fin k → X, ∑ a : Fin k → Fin m, ∫⁻ ys in T, ∏ l, Φ (a l) (xs l) (ys l)
      ∂(Measure.pi fun _ : Fin k => ν) =
      ∫⁻ ys in T, ∏ l, (∑ b, Φ b (xs l) (ys l)) ∂(Measure.pi fun _ : Fin k => ν) := by
    intro xs
    rw [← lintegral_finset_sum _ fun a _ => hPx a xs]
    refine lintegral_congr fun ys => ?_
    rw [Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin m)))
      (fun l b => Φ b (xs l) (ys l)), Fintype.piFinset_univ]
  simp_rw [h1]
  have hΨ : Measurable (fun p : (Fin k → X) × (Fin k → Y) => ∏ l, (∑ b, Φ b (p.1 l) (p.2 l))) :=
    Finset.measurable_prod _ fun l _ => Finset.measurable_sum _ fun b _ => hev b l
  rw [lintegral_lintegral_swap (μ := Measure.pi fun _ : Fin k => μ)
    (ν := (Measure.pi fun _ : Fin k => ν).restrict T)
    (f := fun (xs : Fin k → X) (ys : Fin k → Y) => ∏ l, ∑ b, Φ b (xs l) (ys l)) hΨ.aemeasurable]
  have hsec : ∀ (b : Fin m) (y : Y), Measurable fun x : X => Φ b x y := fun b y =>
    (hΦ b).comp (f := fun x : X => (x, y)) measurable_prodMk_right
  have h2 : ∀ ys : Fin k → Y, ∫⁻ xs, ∏ l, (∑ b, Φ b (xs l) (ys l)) ∂(Measure.pi fun _ : Fin k => μ) =
      M ^ k * ∏ l, c (ys l) := by
    intro ys
    rw [lintegral_pi_prod k (fun _ => μ) (fun l x => ∑ b, Φ b x (ys l))
      (fun l => Finset.measurable_sum _ fun b _ => hsec b (ys l))]
    have h3 : ∀ l : Fin k, ∫⁻ x, ∑ b, Φ b x (ys l) ∂μ = M * c (ys l) := fun l => by
      rw [lintegral_finset_sum _ fun b _ => hsec b (ys l)]
      exact hcM (ys l)
    simp only [h3]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [h2]
  exact lintegral_const_mul _ (Finset.measurable_prod _ fun l _ => hc.comp (measurable_pi_apply l))

/-- The integral of an arbitrary function against `(μ.map g)^{⊗k}`. -/
theorem pushLE {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → Z} (hg : AEMeasurable g μ) (k : ℕ)
    (H : (Fin k → Z) → ℝ≥0∞) :
    ∫⁻ θs, H θs ∂(Measure.pi fun _ : Fin k => μ.map g) ≤
      ∫⁻ xs, H (fun l => g (xs l)) ∂(Measure.pi fun _ : Fin k => μ) := by
  have : ∀ _l : Fin k, IsProbabilityMeasure (μ.map g) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance
  rw [← Measure.pi_map_pi (fun _ : Fin k => hg)]
  refine lintegral_map_le H ?_
  exact AEMeasurable.of_eval fun l =>
    hg.comp_quasiMeasurePreserving (measurePreserving_eval (fun _ : Fin k => μ) l).quasiMeasurePreserving

theorem prodLaw_apply {d : ℕ} {f : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfm : Measurable f) (k : ℕ)
    {B : Set (Config d k)} (hB : MeasurableSet B) :
    prodLaw f k B = ∫⁻ ys in B, ∏ l, ENNReal.ofReal (f (ys l)) ∂(volume : Measure (Config d k)) := by
  unfold prodLaw densMeas
  rw [pi_withDensity_ofReal_eq (volume : Measure (Phase d)) hfm hf0 k, withDensity_apply _ hB,
    ← volume_pi]
  refine lintegral_congr fun ys => ?_
  exact ENNReal.ofReal_prod_of_nonneg fun l _ => hf0 _

end KineticRiesz.Impl.LaneC.FailIII
