module

public import KineticRiesz.Impl.LaneC.PropGradientMarg

/-!
# prop:gradient, node G6e (part 6): the finite-sum bookkeeping of the removal estimate

Author B. Pure measure theory, no geometry. After the pointwise majorant of the removal term, the integrand is
`(x₁ + x₂) ((p₁ + p₂) Q Σ_a Σ_m (B + Σ_mm c_mm J_{a,m,mm}))` with all factors measurable: `x₁, x₂` the two score weights `σ(z_i)²`, `σ(z_k)²`,
`p₁, p₂` the hits of the pair before and after the removal, `Q` the hit of the other pair, `J_{a,m,mm}` the scale indicators of the bridge.
`rem_sum_abstract` bounds its integral by `4 |A| |S| (B D₀ + Σ c_mm D_mm)` from the bounds `D₀` of the disconnected terms
`∫ X P Q` and `D_mm` of the bridge terms `∫ X P Q J`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set
open scoped ENNReal

theorem lintegral_mul_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ι)
    {W : Ω → ℝ≥0∞} {g : ι → Ω → ℝ≥0∞} (hW : Measurable W) (hg : ∀ k ∈ s, Measurable (g k)) :
    ∫⁻ ω, W ω * ∑ k ∈ s, g k ω ∂μ = ∑ k ∈ s, ∫⁻ ω, W ω * g k ω ∂μ := by
  simp only [Finset.mul_sum]
  exact lintegral_finsetSum s fun k hk => hW.mul (hg k hk)

theorem lintegral_mul_scale_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (R : Finset ℕ) (B : ℝ≥0∞)
    (c : ℕ → ℝ≥0∞) {W : Ω → ℝ≥0∞} {J : ℕ → Ω → ℝ≥0∞} (hW : Measurable W) (hJ : ∀ mm, Measurable (J mm)) :
    ∫⁻ ω, W ω * (B + ∑ mm ∈ R, c mm * J mm ω) ∂μ =
      (∫⁻ ω, W ω ∂μ) * B + ∑ mm ∈ R, c mm * ∫⁻ ω, W ω * J mm ω ∂μ := by
  have hsum : Measurable fun ω => ∑ mm ∈ R, c mm * J mm ω :=
    Finset.measurable_sum _ fun mm _ => (hJ mm).const_mul (c mm)
  simp only [mul_add]
  rw [lintegral_add_left (hW.mul_const B), lintegral_mul_const _ hW]
  congr 1
  rw [lintegral_mul_finset_sum μ R hW (fun mm _ => (hJ mm).const_mul (c mm))]
  refine Finset.sum_congr rfl fun mm _ => ?_
  have hWJ : Measurable fun ω => W ω * J mm ω := hW.mul (hJ mm)
  calc ∫⁻ ω, W ω * (c mm * J mm ω) ∂μ = ∫⁻ ω, c mm * (W ω * J mm ω) ∂μ :=
        lintegral_congr fun ω => by ring
    _ = c mm * ∫⁻ ω, W ω * J mm ω ∂μ := lintegral_const_mul _ hWJ

theorem rem_sum_term {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A S : Finset ι) (R : Finset ℕ)
    (B : ℝ≥0∞) (c : ℕ → ℝ≥0∞) {W : Ω → ℝ≥0∞} {J : ι → ι → ℕ → Ω → ℝ≥0∞} (hW : Measurable W)
    (hJ : ∀ a m mm, Measurable (J a m mm)) (D₀ : ℝ≥0∞) (Dm : ℕ → ℝ≥0∞) (h0 : ∫⁻ ω, W ω ∂μ ≤ D₀)
    (hm : ∀ a ∈ A, ∀ m ∈ S, ∀ mm ∈ R, ∫⁻ ω, W ω * J a m mm ω ∂μ ≤ Dm mm) :
    ∫⁻ ω, W ω * ∑ a ∈ A, ∑ m ∈ S, (B + ∑ mm ∈ R, c mm * J a m mm ω) ∂μ ≤
      (A.card * S.card : ℝ≥0∞) * (D₀ * B + ∑ mm ∈ R, c mm * Dm mm) := by
  have hin : ∀ a, Measurable fun ω => ∑ m ∈ S, (B + ∑ mm ∈ R, c mm * J a m mm ω) := fun a =>
    Finset.measurable_sum _ fun m _ => measurable_const.add
      (Finset.measurable_sum _ fun mm _ => (hJ a m mm).const_mul (c mm))
  rw [lintegral_mul_finset_sum μ A hW (fun a _ => hin a)]
  have hterm : ∀ a ∈ A, ∫⁻ ω, W ω * ∑ m ∈ S, (B + ∑ mm ∈ R, c mm * J a m mm ω) ∂μ ≤
      (S.card : ℝ≥0∞) * (D₀ * B + ∑ mm ∈ R, c mm * Dm mm) := by
    intro a ha
    have hgm : ∀ m, Measurable fun ω => B + ∑ mm ∈ R, c mm * J a m mm ω := fun m =>
      measurable_const.add (Finset.measurable_sum _ fun mm _ => (hJ a m mm).const_mul (c mm))
    rw [lintegral_mul_finset_sum μ S hW (fun m _ => hgm m)]
    calc ∑ m ∈ S, ∫⁻ ω, W ω * (B + ∑ mm ∈ R, c mm * J a m mm ω) ∂μ
        ≤ ∑ m ∈ S, (D₀ * B + ∑ mm ∈ R, c mm * Dm mm) := by
          refine Finset.sum_le_sum fun m hmS => ?_
          rw [lintegral_mul_scale_sum μ R B c hW (fun mm => hJ a m mm)]
          gcongr with mm hmm
          exact hm a ha m hmS mm hmm
      _ = (S.card : ℝ≥0∞) * (D₀ * B + ∑ mm ∈ R, c mm * Dm mm) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ a ∈ A, ∫⁻ ω, W ω * ∑ m ∈ S, (B + ∑ mm ∈ R, c mm * J a m mm ω) ∂μ
      ≤ ∑ a ∈ A, (S.card : ℝ≥0∞) * (D₀ * B + ∑ mm ∈ R, c mm * Dm mm) := Finset.sum_le_sum hterm
    _ = (A.card * S.card : ℝ≥0∞) * (D₀ * B + ∑ mm ∈ R, c mm * Dm mm) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

theorem four_term_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (x₁ x₂ p₁ p₂ Q Z : Ω → ℝ≥0∞)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hQ : Measurable Q) (hZ : Measurable Z) (bound : ℝ≥0∞)
    (h : ∀ X P : Ω → ℝ≥0∞, (X = x₁ ∨ X = x₂) → (P = p₁ ∨ P = p₂) →
      ∫⁻ ω, X ω * (P ω * Q ω) * Z ω ∂μ ≤ bound) :
    ∫⁻ ω, (x₁ ω + x₂ ω) * ((p₁ ω + p₂ ω) * Q ω * Z ω) ∂μ ≤ 4 * bound := by
  have e : ∀ ω, (x₁ ω + x₂ ω) * ((p₁ ω + p₂ ω) * Q ω * Z ω) =
      x₁ ω * (p₁ ω * Q ω) * Z ω + x₁ ω * (p₂ ω * Q ω) * Z ω + x₂ ω * (p₁ ω * Q ω) * Z ω +
        x₂ ω * (p₂ ω * Q ω) * Z ω := fun ω => by ring
  have m11 : Measurable fun ω => x₁ ω * (p₁ ω * Q ω) * Z ω := (hx₁.mul (hp₁.mul hQ)).mul hZ
  have m12 : Measurable fun ω => x₁ ω * (p₂ ω * Q ω) * Z ω := (hx₁.mul (hp₂.mul hQ)).mul hZ
  have m21 : Measurable fun ω => x₂ ω * (p₁ ω * Q ω) * Z ω := (hx₂.mul (hp₁.mul hQ)).mul hZ
  have m2 : Measurable fun ω => x₁ ω * (p₁ ω * Q ω) * Z ω + x₁ ω * (p₂ ω * Q ω) * Z ω := m11.add m12
  have m3 : Measurable fun ω => x₁ ω * (p₁ ω * Q ω) * Z ω + x₁ ω * (p₂ ω * Q ω) * Z ω +
      x₂ ω * (p₁ ω * Q ω) * Z ω := m2.add m21
  have s1 := lintegral_add_left m11 (fun ω => x₁ ω * (p₂ ω * Q ω) * Z ω) (μ := μ)
  have s2 := lintegral_add_left m2 (fun ω => x₂ ω * (p₁ ω * Q ω) * Z ω) (μ := μ)
  have s3 := lintegral_add_left m3 (fun ω => x₂ ω * (p₂ ω * Q ω) * Z ω) (μ := μ)
  have b11 := h x₁ p₁ (Or.inl rfl) (Or.inl rfl)
  have b12 := h x₁ p₂ (Or.inl rfl) (Or.inr rfl)
  have b21 := h x₂ p₁ (Or.inr rfl) (Or.inl rfl)
  have b22 := h x₂ p₂ (Or.inr rfl) (Or.inr rfl)
  calc ∫⁻ ω, (x₁ ω + x₂ ω) * ((p₁ ω + p₂ ω) * Q ω * Z ω) ∂μ
      = ∫⁻ ω, (x₁ ω * (p₁ ω * Q ω) * Z ω + x₁ ω * (p₂ ω * Q ω) * Z ω + x₂ ω * (p₁ ω * Q ω) * Z ω) +
          x₂ ω * (p₂ ω * Q ω) * Z ω ∂μ := lintegral_congr e
    _ = (∫⁻ ω, x₁ ω * (p₁ ω * Q ω) * Z ω ∂μ + ∫⁻ ω, x₁ ω * (p₂ ω * Q ω) * Z ω ∂μ +
          ∫⁻ ω, x₂ ω * (p₁ ω * Q ω) * Z ω ∂μ) + ∫⁻ ω, x₂ ω * (p₂ ω * Q ω) * Z ω ∂μ := by
        rw [s3, s2, s1]
    _ ≤ bound + bound + bound + bound := add_le_add (add_le_add (add_le_add b11 b12) b21) b22
    _ = 4 * bound := by ring

theorem rem_sum_abstract {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A S : Finset ι) (R : Finset ℕ)
    (B : ℝ≥0∞) (c : ℕ → ℝ≥0∞) (x₁ x₂ p₁ p₂ Q : Ω → ℝ≥0∞) (J : ι → ι → ℕ → Ω → ℝ≥0∞)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hQ : Measurable Q) (hJ : ∀ a m mm, Measurable (J a m mm)) (D₀ : ℝ≥0∞) (Dm : ℕ → ℝ≥0∞)
    (h0 : ∀ X P : Ω → ℝ≥0∞, (X = x₁ ∨ X = x₂) → (P = p₁ ∨ P = p₂) →
      ∫⁻ ω, X ω * (P ω * Q ω) ∂μ ≤ D₀)
    (hm : ∀ X P : Ω → ℝ≥0∞, (X = x₁ ∨ X = x₂) → (P = p₁ ∨ P = p₂) →
      ∀ a ∈ A, ∀ m ∈ S, ∀ mm ∈ R, ∫⁻ ω, X ω * (P ω * Q ω) * J a m mm ω ∂μ ≤ Dm mm) :
    ∫⁻ ω, (x₁ ω + x₂ ω) * ((p₁ ω + p₂ ω) * Q ω *
        ∑ a ∈ A, ∑ m ∈ S, (B + ∑ mm ∈ R, c mm * J a m mm ω)) ∂μ ≤
      4 * ((A.card * S.card : ℝ≥0∞) * (D₀ * B + ∑ mm ∈ R, c mm * Dm mm)) := by
  have hmeas : ∀ X P : Ω → ℝ≥0∞, (X = x₁ ∨ X = x₂) → (P = p₁ ∨ P = p₂) → Measurable fun ω => X ω * (P ω * Q ω) := by
    intro X P hX hP
    have hXm : Measurable X := by rcases hX with rfl | rfl <;> assumption
    have hPm : Measurable P := by rcases hP with rfl | rfl <;> assumption
    exact hXm.mul (hPm.mul hQ)
  have hZ : Measurable fun ω => ∑ a ∈ A, ∑ m ∈ S, (B + ∑ mm ∈ R, c mm * J a m mm ω) :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun m _ => measurable_const.add
      (Finset.measurable_sum _ fun mm _ => (hJ a m mm).const_mul (c mm))
  have hone : ∀ X P : Ω → ℝ≥0∞, (X = x₁ ∨ X = x₂) → (P = p₁ ∨ P = p₂) →
      ∫⁻ ω, X ω * (P ω * Q ω) * ∑ a ∈ A, ∑ m ∈ S, (B + ∑ mm ∈ R, c mm * J a m mm ω) ∂μ ≤
        (A.card * S.card : ℝ≥0∞) * (D₀ * B + ∑ mm ∈ R, c mm * Dm mm) := fun X P hX hP =>
    rem_sum_term μ A S R B c (hmeas X P hX hP) hJ D₀ Dm (h0 X P hX hP)
      (fun a ha m hmS mm hmm => hm X P hX hP a ha m hmS mm hmm)
  exact four_term_split μ x₁ x₂ p₁ p₂ Q _ hx₁ hx₂ hp₁ hp₂ hQ hZ _ hone

/-- Tonelli for one label variable and three time variables. -/
theorem lintegral_swap_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (ν : Measure ℝ)
    [SFinite ν] (F : Ω → ℝ → ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable fun q : ((Ω × ℝ) × ℝ) × ℝ => F q.1.1.1 q.1.1.2 q.1.2 q.2) :
    ∫⁻ Y, ∫⁻ u, ∫⁻ u', ∫⁻ v, F Y u u' v ∂ν ∂ν ∂ν ∂μ =
      ∫⁻ u, ∫⁻ u', ∫⁻ v, ∫⁻ Y, F Y u u' v ∂μ ∂ν ∂ν ∂ν := by
  -- measurability of the partial integrals
  have h1 : Measurable fun q : (Ω × ℝ) × ℝ => ∫⁻ v, F q.1.1 q.1.2 q.2 v ∂ν :=
    hF.lintegral_prod_right'
  have h2 : Measurable fun q : Ω × ℝ => ∫⁻ u', ∫⁻ v, F q.1 q.2 u' v ∂ν ∂ν := h1.lintegral_prod_right'
  have e1 : ∫⁻ Y, ∫⁻ u, ∫⁻ u', ∫⁻ v, F Y u u' v ∂ν ∂ν ∂ν ∂μ =
      ∫⁻ u, ∫⁻ Y, ∫⁻ u', ∫⁻ v, F Y u u' v ∂ν ∂ν ∂μ ∂ν :=
    lintegral_lintegral_swap h2.aemeasurable
  rw [e1]
  refine lintegral_congr fun u => ?_
  have h1u : Measurable fun q : Ω × ℝ => ∫⁻ v, F q.1 u q.2 v ∂ν :=
    h1.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have e2 : ∫⁻ Y, ∫⁻ u', ∫⁻ v, F Y u u' v ∂ν ∂ν ∂μ = ∫⁻ u', ∫⁻ Y, ∫⁻ v, F Y u u' v ∂ν ∂μ ∂ν :=
    lintegral_lintegral_swap h1u.aemeasurable
  rw [e2]
  refine lintegral_congr fun u' => ?_
  have hFu : Measurable fun q : Ω × ℝ => F q.1 u u' q.2 :=
    hF.comp (((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk measurable_snd)
  exact lintegral_lintegral_swap hFu.aemeasurable

end KineticRiesz.Impl.LaneC.PropGradientAux
