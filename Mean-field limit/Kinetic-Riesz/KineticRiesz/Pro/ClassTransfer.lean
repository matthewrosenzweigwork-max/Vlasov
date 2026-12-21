module

public import KineticRiesz.Pro.ClassLambdaIntegral
public import KineticRiesz.Pro.ClassLambda

/-! TC-16. Estimate the probability of a large integrated Λ on the very
same survivor event as in the stopped law. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF
variable {d q n : ℕ} {hq : 2 * q ≤ d} {a b A r : ℝ}

theorem dominated_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {F : X → Y} {w : ℝ≥0∞} (hm : Measurable F)
    (hle : ν.map F ≤ w • μ) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (F x) ∂ν ≤ w * ∫⁻ y, g y ∂μ := by
  rw [← lintegral_map hg hm]
  exact (lintegral_mono' hle le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])

theorem lambda_integral_bound (hq : 2 * q ≤ d) (hn : 0 < n) (hA : 0 ≤ A) (hb : b ≤ a + 1)
    (μ : Fin n → Measure (Phase d)) [∀ j, IsProbabilityMeasure (μ j)]
    {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {Y : X → Fin n → Phase d} (hY : Measurable Y)
    {w B C : ℝ≥0∞} (hle : ν.map Y ≤ w • Measure.pi μ)
    (hsep : ∀ᵐ x ∂ν, ∀ i j, i ≠ j → (n : ℝ) ^ (-A) < gridDist q hq (Y x i).1 (Y x j).1)
    (hB : B ≠ ⊤) (hmean : ∀ᵐ x ∂ν, ∀ i j, ‖∫ y, invDist hq b (Y x i) y ∂μ j‖ₑ ≤ B)
    (hmax : ∫⁻ Z, ⨆ i, ‖centeredRow hq b μ i (Z i) Z‖ₑ ∂Measure.pi μ ≤ (n : ℝ≥0∞) ^ (2 / r) * C) :
    ∫⁻ x, ENNReal.ofReal (lambdaValue hq a (Y x)) ∂ν ≤
      w * (1 + (n : ℝ≥0∞) ^ (A * (a + 1 - b)) * ((n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) ^ (2 / r) * C) + B)) := by
  let G := fun Z : Fin n → Phase d => ⨆ i, ‖centeredRow hq b μ i (Z i) Z‖ₑ
  have hm : Measurable G := .iSup fun i => (centeredRow_meas hq b μ i).enorm
  let D := (n : ℝ≥0∞) ^ (A * (a + 1 - b))
  let H := fun Z => 1 + D * ((n : ℝ≥0∞)⁻¹ * G Z + B)
  have hH : Measurable H :=
    measurable_const.add (measurable_const.mul ((measurable_const.mul hm).add measurable_const))
  refine (lintegral_mono_ae (g := fun x => H (Y x)) ?_).trans
    ((dominated_integral hY hle hH).trans (mul_le_mul_right ?_ w))
  · filter_upwards [hsep, hmean] with x hx hy
    exact lambda_upper hq μ hn hA hb (Y x) hx hB hy
  · unfold H
    rw [lintegral_add_left measurable_const, lintegral_const_mul _
      (show Measurable (fun Z => (n : ℝ≥0∞)⁻¹ * G Z + B) from (measurable_const.mul hm).add measurable_const),
      lintegral_add_right _ measurable_const, lintegral_const_mul _ hm]
    simp only [lintegral_const, measure_univ, mul_one]
    exact add_le_add le_rfl (mul_le_mul_right (add_le_add (mul_le_mul_right hmax _) le_rfl) _)


theorem lambda_bad_bound (hq : 2 * q ≤ d) (hA : 0 ≤ A) {Rr R M : ℝ} (hRr : 0 ≤ Rr)
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hba : b ≤ a + 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hbr : b * r < ((d - q : ℕ) : ℝ)) :
    ∃ B C : ℝ≥0∞, B ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ (n : ℕ) (f : ℝ → Fin n → Phase d → ℝ)
      (ν : Measure (Fin n → Phase d)) [SFinite ν]
      (Y : ℝ → (Fin n → Phase d) → Fin n → Phase d) (S : Set (Fin n → Phase d))
      (T u : ℝ) (w : ℝ≥0∞),
      0 < n → 0 ≤ T → 0 < u → MeasurableSet S →
      Measurable (fun p : (Fin n → Phase d) × ℝ => Y p.2 p.1) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, Measurable (f t j)) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, IsProbabilityMeasure (densMeas (f t j))) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, f t j y ≤ M) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, f t j y ≠ 0 → ‖y.2‖ ≤ R) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, f t j y ≠ 0 → ∀ k, planeRadius q hq k y.1 ≤ Rr) →
      (∀ t ∈ Icc (0 : ℝ) T, (ν.restrict S).map (Y t) ≤ w • Measure.pi (fun j => densMeas (f t j))) →
      (∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j →
        (n : ℝ) ^ (-A) < gridDist q hq (Y t x i).1 (Y t x j).1) →
      ν {x | x ∈ S ∧ u < ∫ t in (0 : ℝ)..T, lambdaValue hq a (Y t x)} ≤
        ENNReal.ofReal T * (w * (1 + (n : ℝ≥0∞) ^ (A * (a + 1 - b)) *
          ((n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) ^ (2 / r) * C) + B))) / ENNReal.ofReal u := by
  obtain ⟨B, C, hB, hC, h⟩ := centeredRow_bound hq (R := R) hRr hM hb hr hr' hbr
  refine ⟨B, C, hB, hC, ?_⟩
  intro n f ν _ Y S T u w hn hT hu hS hY hm hp hfm hfR hfr hlaw hsep
  refine time_bad_le ν hS hT hu (g := fun t x => lambdaValue hq a (Y t x))
    ((lambda_measurable hq a hn).comp hY) (fun _ _ _ _ => lambda_value_nn _ _ hn _) ?_
  intro t ht
  let μ := fun j => densMeas (f t j)
  let : ∀ j, IsProbabilityMeasure (μ j) := hp t ht
  obtain ⟨hmean, hmax⟩ := h n (f t) hn (hm t ht) (hp t ht) (hfm t ht) (hfR t ht) (hfr t ht)
  have hyt : Measurable (Y t) := hY.comp (show Measurable (fun z : Fin n → Phase d => (z, t)) by fun_prop)
  refine lambda_integral_bound hq hn hA hba μ _ hyt (hlaw t ht)
    ((ae_restrict_mem hS).mono fun x hx => hsep x hx t ht) hB ?_ hmax
  have hg : ∀ᵐ Z ∂Measure.pi μ, ∀ i, ∀ k, planeRadius q hq k (Z i).1 ≤ Rr := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually
      (ae_densMeas_of (hm t ht i) (hfr t ht i))
  have hdom : (ν.restrict S).map (Y t) ≪ Measure.pi μ :=
    Measure.absolutelyContinuous_of_le_smul (hlaw t ht)
  exact (ae_of_ae_map hyt.aemeasurable (ae_iff.mpr (hdom (ae_iff.mp hg)))).mono fun x hx i j => hmean j _ (hx i)

end KineticRiesz.Pro.Class
