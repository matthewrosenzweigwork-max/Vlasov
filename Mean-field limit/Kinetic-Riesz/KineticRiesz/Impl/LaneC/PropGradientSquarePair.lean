module

public import KineticRiesz.Impl.LaneC.PropGradientSquare
public import KineticRiesz.Impl.LaneC.PropGradientMarg

/-!
# prop:gradient G4e/G7f helper (author E, at B's request; reviewer C): the pair conditional mean as an iterated integral

`cmean μ {i, j} F Z = ∫ a, ∫ b, F (update (update Z i a) j b) ∂μ j ∂μ i` for `i ≠ j`, `F` measurable and bounded
(form fixed by B in G7_ANSWERS B-5). Proof: shift `F` by its bound to make it nonnegative, compute the `pi` lintegral through the
`{i, j}`-marginal (`lintegral_pi_eq_lintegral_lmarginal`, `lmarginal_insert`, `lmarginal_singleton`), and return to Bochner
integrals one coordinate at a time.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Function
open scoped ENNReal

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [MeasurableSpace E]

omit [Fintype ι] [MeasurableSpace E] in
theorem resample_pair_update {i j : ι} (hij : i ≠ j) (Z x : ι → E) (a b : E) :
    resample {i, j} Z (update (update x i a) j b) = update (update Z i a) j b := by
  funext l
  by_cases hlj : l = j
  · subst hlj
    rw [resample_of_mem _ _ (by simp), update_self, update_self]
  · by_cases hli : l = i
    · subst hli
      rw [resample_of_mem _ _ (by simp), update_of_ne hlj, update_of_ne hlj, update_self, update_self]
    · have hmem : l ∉ ({i, j} : Finset ι) := by simp [hli, hlj]
      rw [resample_of_not_mem _ _ hmem, update_of_ne hlj, update_of_ne hli]

omit [Fintype ι] in
theorem measurable_update_update (Z : ι → E) (i j : ι) :
    Measurable (fun p : E × E => update (update Z i p.1) j p.2) :=
  measurable_update'.comp ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk
    measurable_snd)

/-- **Pair conditional mean** (B-5 form, with `cmean` unfolded: `cmean μ {i,j} F Z` is by definition the left side). -/
theorem integral_pi_resample_pair (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] {i j : ι}
    (hij : i ≠ j) {F : (ι → E) → ℝ} {C : ℝ} (hF : Measurable F) (hb : ∀ Z, |F Z| ≤ C) (Z : ι → E) :
    ∫ Y, F (resample {i, j} Z Y) ∂Measure.pi μ =
      ∫ a, ∫ b, F (update (update Z i a) j b) ∂μ j ∂μ i := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hb Z)
  -- the integrand of `cmean` and its shift
  have hFr : Measurable (fun Y : ι → E => F (resample {i, j} Z Y)) :=
    hF.comp ((measurable_resample {i, j}).comp (measurable_const.prodMk measurable_id))
  set f : (ι → E) → ℝ≥0∞ := fun Y => ENNReal.ofReal (F (resample {i, j} Z Y) + C) with hfdef
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (hFr.add_const C)
  have hlow : ∀ W, 0 ≤ F W + C := fun W => by have := (abs_le.1 (hb W)).1; linarith
  -- inner and outer one-dimensional integrals
  have hHm : Measurable (fun p : E × E => F (update (update Z i p.1) j p.2)) :=
    hF.comp (measurable_update_update Z i j)
  have hin : ∀ a, Integrable (fun b => F (update (update Z i a) j b)) (μ j) := fun a =>
    Integrable.of_bound (hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact hb _)
  set g : E → ℝ := fun a => ∫ b, F (update (update Z i a) j b) ∂μ j with hgdef
  have hgm : Measurable g := hHm.stronglyMeasurable.integral_prod_right'.measurable
  have hgb : ∀ a, |g a| ≤ C := fun a => by
    have h := norm_integral_le_of_norm_le_const (μ := μ j)
      (f := fun b => F (update (update Z i a) j b)) (C := C)
      (Filter.Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact hb _)
    simpa [Real.norm_eq_abs] using h
  have hgi : Integrable g (μ i) :=
    Integrable.of_bound hgm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hgb a)
  have hglow : ∀ a, 0 ≤ g a + C := fun a => by have := (abs_le.1 (hgb a)).1; linarith
  have hinner : ∀ a, ∫⁻ b, ENNReal.ofReal (F (update (update Z i a) j b) + C) ∂μ j =
      ENNReal.ofReal (g a + C) := fun a => by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun b => F (update (update Z i a) j b) + C)
      ((hin a).add (integrable_const C))
      (Filter.Eventually.of_forall fun b => hlow _), integral_add (hin a) (integrable_const C),
      integral_const, probReal_univ, one_smul]
  have houter : ∫⁻ a, ENNReal.ofReal (g a + C) ∂μ i = ENNReal.ofReal ((∫ a, g a ∂μ i) + C) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun a => g a + C) (hgi.add (integrable_const C))
      (Filter.Eventually.of_forall hglow), integral_add hgi (integrable_const C),
      integral_const, probReal_univ, one_smul]
  -- the marginal over `{i, j}` is the double integral, at every point
  have hmarg : ∀ x, (∫⋯∫⁻_{i, j}, f ∂μ) x = ENNReal.ofReal ((∫ a, g a ∂μ i) + C) := fun x => by
    have hij' : i ∉ ({j} : Finset ι) := by simp [hij]
    rw [lmarginal_insert (μ := μ) f hfm hij' x]
    simp only [lmarginal_singleton]
    rw [← houter]
    refine lintegral_congr fun a => ?_
    rw [← hinner a]
    refine lintegral_congr fun b => ?_
    simp only [hfdef, resample_pair_update hij]
  have hpi : ∫⁻ Y, f Y ∂Measure.pi μ = ENNReal.ofReal ((∫ a, g a ∂μ i) + C) := by
    rw [lintegral_pi_eq_lintegral_lmarginal μ {i, j} hfm]
    simp only [hmarg, lintegral_const, measure_univ, mul_one]
  have hFi : Integrable (fun Y => F (resample {i, j} Z Y)) (Measure.pi μ) :=
    Integrable.of_bound hFr.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun Y => by rw [Real.norm_eq_abs]; exact hb _)
  have hshift : ∫ Y, (F (resample {i, j} Z Y) + C) ∂Measure.pi μ = (∫ a, g a ∂μ i) + C := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun Y => hlow _)
      (hFr.add_const C).aestronglyMeasurable]
    change (∫⁻ Y, f Y ∂Measure.pi μ).toReal = _
    rw [hpi, ENNReal.toReal_ofReal]
    have h0 : 0 ≤ ∫ a, (g a + C) ∂μ i := integral_nonneg hglow
    rwa [integral_add hgi (integrable_const C), integral_const, probReal_univ, one_smul] at h0
  rw [integral_add hFi (integrable_const C), integral_const, probReal_univ, one_smul] at hshift
  linarith

end KineticRiesz.Impl.LaneC.PropGradientAux
