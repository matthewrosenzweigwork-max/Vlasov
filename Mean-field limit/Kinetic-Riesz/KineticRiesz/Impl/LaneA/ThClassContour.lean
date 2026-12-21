module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# th:class TC-17a layer 2 (author A): contour shift by periodicity, and Fubini on the box `[0,2π]^q`

This is the step "Taking `η_ℓ = -cb sgn(k_ℓ)` and shifting the contours by periodicity" of eq:strip (l.4676-4683).
The source shifts every coordinate. Here we shift only one coordinate `ℓ` with `|k_ℓ| ≥ |k|₁/q`, which gives decay
`e^{-cb|k|₁/q}`. The constant `c/q` is absorbed into `c`. Two pieces:
- `intervalIntegral_eq_shift`: for `h` holomorphic on the rectangle `[0,2π] × [0,c]` and `2π`-periodic along it,
  `∫₀^{2π} h(x) dx = ∫₀^{2π} h(x + ic) dx`. This is Cauchy's theorem on the rectangle; the vertical sides cancel.
- `box_fubini`: the box integral is the iterated integral over coordinate `ℓ` (inner) and the others (outer),
  via `MeasurableEquiv.piFinSuccAbove`. `norm_box_le_of_slices` turns slice bounds into a box bound.
Mathlib-only.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Complex intervalIntegral

namespace KineticRiesz.Impl.LaneA.ThClassStrip

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- Contour shift by periodicity (one complex variable). -/
theorem intervalIntegral_eq_shift {h : ℂ → V} {c : ℝ}
    (hd : DifferentiableOn ℂ h (uIcc (0 : ℝ) (2 * Real.pi) ×ℂ uIcc (0 : ℝ) c))
    (hper : ∀ y : ℝ, h ((2 * Real.pi : ℝ) + y * I) = h (y * I)) :
    ∫ x in (0 : ℝ)..2 * Real.pi, h x = ∫ x in (0 : ℝ)..2 * Real.pi, h (x + c * I) := by
  have key := integral_boundary_rect_eq_zero_of_differentiableOn h 0 ⟨2 * Real.pi, c⟩ (by simpa using hd)
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero, zero_add] at key
  have hv : (∫ y in (0 : ℝ)..c, h ((2 * Real.pi : ℝ) + y * I)) = ∫ y in (0 : ℝ)..c, h (y * I) :=
    intervalIntegral.integral_congr (fun y _ => hper y)
  rw [hv] at key
  have : (∫ x in (0 : ℝ)..2 * Real.pi, h x) - ∫ x in (0 : ℝ)..2 * Real.pi, h (x + c * I) = 0 := by
    rw [← key]; abel
  exact sub_eq_zero.1 this

/-- The box `[0,2π]^n`. -/
abbrev tbox (n : ℕ) : Set (Fin n → ℝ) := Set.pi univ (fun _ : Fin n => Icc (0 : ℝ) (2 * Real.pi))

theorem restrict_tbox (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (tbox n) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 (2 * Real.pi))) := by
  rw [volume_pi, Measure.restrict_pi_pi]

/-- Fubini on the box, splitting off coordinate `l`. -/
theorem box_fubini {m : ℕ} (l : Fin (m + 1)) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : (Fin (m + 1) → ℝ) → W} (hF : IntegrableOn F (tbox (m + 1))) :
    Integrable (fun rest : Fin m → ℝ => ∫ t in (0 : ℝ)..2 * Real.pi, F (l.insertNth t rest))
        ((volume : Measure (Fin m → ℝ)).restrict (tbox m)) ∧
      ∫ α in tbox (m + 1), F α =
        ∫ rest in tbox m, ∫ t in (0 : ℝ)..2 * Real.pi, F (l.insertNth t rest) := by
  set μ : Fin (m + 1) → Measure ℝ := fun _ => (volume : Measure ℝ).restrict (Icc 0 (2 * Real.pi)) with hμ
  have hmp := measurePreserving_piFinSuccAbove μ l
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) l with he
  have hF' : Integrable F (Measure.pi μ) := by
    have := hF; rw [IntegrableOn, restrict_tbox] at this; exact this
  have hFe : Integrable (fun p => F (e.symm p))
      ((μ l).prod (Measure.pi fun j => μ (l.succAbove j))) :=
    (hmp.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hF'
  have hrest : (Measure.pi fun j : Fin m => μ (l.succAbove j)) =
      (volume : Measure (Fin m → ℝ)).restrict (tbox m) := by
    rw [restrict_tbox]
  have hsymm : ∀ t (rest : Fin m → ℝ), e.symm (t, rest) = l.insertNth t rest := by
    intro t rest; simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hinner : ∀ rest : Fin m → ℝ, ∫ t, F (e.symm (t, rest)) ∂(μ l) =
      ∫ t in (0 : ℝ)..2 * Real.pi, F (l.insertNth t rest) := by
    intro rest
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]
    simp only [hμ, hsymm]
  constructor
  · have := hFe.integral_prod_right
    rw [hrest] at this
    simpa only [hinner] using this
  · rw [IntegrableOn] at hF
    rw [restrict_tbox, ← (hmp.symm e).integral_comp' F, integral_prod_symm _ hFe, hrest]
    simp only [hinner]

omit [CompleteSpace V] in
/-- Slice bounds give a box bound. -/
theorem norm_box_le_of_slices {m : ℕ} (l : Fin (m + 1)) {F : (Fin (m + 1) → ℝ) → V}
    {G : (Fin (m + 1) → ℝ) → ℝ} {ε : ℝ} (_hε : 0 ≤ ε)
    (hF : IntegrableOn F (tbox (m + 1))) (hG : IntegrableOn G (tbox (m + 1)))
    (h1 : ∀ rest ∈ tbox m, ‖∫ t in (0 : ℝ)..2 * Real.pi, F (l.insertNth t rest)‖ ≤
      ε * ∫ t in (0 : ℝ)..2 * Real.pi, G (l.insertNth t rest)) :
    ‖∫ α in tbox (m + 1), F α‖ ≤ ε * ∫ α in tbox (m + 1), G α := by
  obtain ⟨_, hFe⟩ := box_fubini l hF
  obtain ⟨hGi, hGe⟩ := box_fubini l hG
  rw [hFe, hGe, ← MeasureTheory.integral_const_mul]
  refine norm_integral_le_of_norm_le (hGi.const_mul ε) ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with rest hr
  exact h1 rest hr

end KineticRiesz.Impl.LaneA.ThClassStrip
