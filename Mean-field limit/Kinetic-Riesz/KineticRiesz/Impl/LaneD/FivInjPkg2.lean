module

public import KineticRiesz.Impl.LaneD.FivInjPoly

/-!
# th:failure (iv), node Fiv5g: the cube lemma against F's [PKG] v2 (FIV5_IFACES v2, 68210aed)

[PKG] v2 changes only the collar: `thickening (Nn^(-4)) S ⊆ U` instead of `Nn^(-3)` (F: the coordinate isomorphisms
`fiv5InE` distort norms by a fixed factor; `N^-4 ≪ B = N^-3`). `map_le_of_pkg_v2` is `map_le_of_pkg` (FivInjPoly,
staged, unchanged) with the v2 conjunction verbatim as hypothesis and `4 < J` (the source's `J > max{3, a+b} + 1`
becomes `J ≥ max 4 (a+b+1)`, strict at 4 so that `N^-J < N^-4`). Same proof. Source l.6700-6712.
UNCONDITIONAL. Proof-internal helper for th:failure; no frozen statement.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Metric
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneG.FailEnt

variable {n : ℕ}

/-- **Fiv5g (PKG v2 form).** -/
theorem map_le_of_pkg_v2 {F : (Fin n → ℝ) → (Fin n → ℝ)} {S U : Set (Fin n → ℝ)} {a b Nn : ℝ}
    (hpkg : IsOpen U ∧ S ⊆ U ∧ Metric.thickening (Nn ^ (-(4 : ℝ))) S ⊆ U ∧ ContDiffOn ℝ 2 F U ∧
      (∀ z ∈ S, ∀ v, Nn ^ (-a) * ‖v‖ ≤ ‖fderiv ℝ F z v‖) ∧
      (∀ z ∈ U, ‖iteratedFDeriv ℝ 2 F z‖ ≤ Nn ^ b))
    (hS : MeasurableSet S) {R : ℝ} (hSR : S ⊆ closedBall (0 : Fin n → ℝ) R) {J : ℝ}
    (hN : 2 ≤ Nn) (hJ4 : 4 < J) (hJ : a + b + 1 ≤ J)
    {ρ : (Fin n → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) {M : ℝ≥0} (hρM : ∀ x ∈ S, ρ x ≤ M) :
    ((volume.withDensity ρ).restrict S).map F ≤
      ((((2 * ⌈R * Nn ^ J⌉ + 1).toNat ^ n : ℕ) : ℝ≥0∞) * M * ENNReal.ofReal ((2 * Nn ^ a) ^ n)) • volume := by
  obtain ⟨hU, -, hcol, hcd, hinv, hD2⟩ := hpkg
  have hN1 : 1 < Nn := by linarith
  have hN0 : 0 < Nn := by linarith
  have hcd' := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).1 (by rw [one_add_one_eq_two]; exact hcd)
  have hQU : ∀ z₀ ∈ S, ∀ x, ‖x - z₀‖ ≤ Nn ^ (-J) → x ∈ U := fun z₀ hz₀ x hx => by
    have hlt : Nn ^ (-J) < Nn ^ (-(4 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hN1 (by linarith)
    exact hcol (Metric.mem_thickening_iff.2 ⟨z₀, hz₀, by rw [dist_eq_norm]; linarith⟩)
  refine map_le_poly hS hSR (le_of_lt hN1) hJ zero_le_one (by linarith) hQU
    (F' := fderiv ℝ F) (F'' := fderiv ℝ (fderiv ℝ F))
    (fun x hx => ((hcd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    (fun x hx => ((hcd'.2.2.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    hinv (fun x hx => ?_) hρ hρM
  rw [one_mul, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  exact hD2 x hx

end KineticRiesz.Impl.LaneD.Fiv5
