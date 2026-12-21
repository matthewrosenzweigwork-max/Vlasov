module

public import KineticRiesz.Impl.LaneA.LemEstC1Ref

/-!
# lem:est LE-8h-2b (author A): the reference package for the global Picard step

`pic_ref_pack` packages the reference data of the LE-8 route in the exact hypothesis form of `LemEstPicClose.pic_close`
(8f-3) and of the class `InPicClass` (8h-2a). The data are the reference field
`E t = rieszField s ((pushDensity f₀ Φ t).map Prod.fst)` of the solution `Φ` from `IsCompCutoff`, the reference density
`ft`, and the constants `AE, Af, Rf` and `ℓ = c = e^{(1+AE)T}`. These constants are the reference constants of the
choice order (C-2, step (1)) and depend only on `f₀, Φ, Tst`. The proof is the first half of `LemEstC1Ref.compFlow_C1_ref`
(same carriers: `rieszCharSol_bump_smooth`, `ref_field_C11`, `dens_C11`, `ref_hasDeriv`, `ref_lip`).
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicRef

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstC1Ref

variable {d : ℕ}

/-- **LE-8h-2b.** Reference package (constants of step (1) of the choice order, C-2). -/
theorem pic_ref_pack (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ (ft : ℝ → Phase d → ℝ) (AE Af Rf : ℝ), 0 ≤ AE ∧ 0 ≤ Af ∧
      (∀ z, Φ 0 z = z) ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, HasDerivWithinAt (fun u => Φ u z)
        ((Φ t z).2, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) (Φ t z).1) (Icc 0 Tst) t) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, HasFDerivAt (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))
        (fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x) x) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, ‖fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x‖ ≤ AE) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ x x', ‖fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x -
        fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x'‖ ≤ AE * ‖x - x'‖) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, Measurable (ft t)) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, 0 ≤ ft t y) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, HasFDerivAt (ft t) (fderiv ℝ (ft t) y) y) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ‖fderiv ℝ (ft t) y‖ ≤ Af) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ y y', ‖fderiv ℝ (ft t) y - fderiv ℝ (ft t) y'‖ ≤ Af * ‖y - y'‖) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ft t y ≤ Af) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ w, ft t (Φ t w) = f₀ w) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x =
        ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t))) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w', ‖Φ t w - Φ t w'‖ ≤ Real.exp ((1 + AE) * Tst) * ‖w - w'‖) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w', ‖w - w'‖ ≤ Real.exp ((1 + AE) * Tst) * ‖Φ t w - Φ t w'‖) := by
  have hsd1 : s + 1 < d := by linarith
  have hd1 : 1 ≤ d := by omega
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hf₀ : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  obtain ⟨ft, B, R, hB⟩ := rieszCharSol_bump_smooth hd s hs0 hsd q hq f₀ cb h hbump Tst hTst hΦ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans ((hB 0 h0T).2.2.2.1 0 (by norm_num) 0)
  have hfc := fieldConst_nonneg hsd1 R
  have hsurj := ref_surj hd hs0 hsd hbump hΦ
  have hft0 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, 0 ≤ ft t y := fun t ht y => by
    obtain ⟨w, rfl⟩ := hsurj t ht y
    rw [(hB t ht).2.1 w]
    exact hf₀ w
  have hEq : ∀ t ∈ Icc (0 : ℝ) Tst, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) =
      fun x => ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t)) := fun t ht =>
    funext fun x => LemEstCloseField.rieszField_pushDensity_eq (hB t ht).1 x
  have hFC := fun t (ht : t ∈ Icc (0 : ℝ) Tst) =>
    ref_field_C11 hd1 hs0 hsd1 (hB t ht).2.2.1 (hft0 t ht) (hB t ht).2.2.2.2 (hB t ht).2.2.2.1
  have hDC := fun t (ht : t ∈ Icc (0 : ℝ) Tst) => dens_C11 (hB t ht).2.2.1 (hB t ht).2.2.2.1
  set AE : ℝ := B * fieldConst d s R with hAE
  have hAE0 : 0 ≤ AE := mul_nonneg hB0 hfc
  have hΦ0 : ∀ z, Φ 0 z = z := fun z => by
    have := hΦ.flow_eq z 0 h0T
    simpa using this
  have hΦd := LemEstCloseRef.ref_hasDeriv hd hs0 hsd hbump hΦ
  have hEd : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, HasFDerivAt (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))
      (fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x) x := fun t ht x => by
    rw [hEq t ht]; exact (hFC t ht).1 x
  have hE1 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
      ‖fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x‖ ≤ AE := fun t ht x => by
    rw [hEq t ht]; exact (hFC t ht).2.1 x
  have hE2 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x x',
      ‖fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x -
        fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x'‖ ≤ AE * ‖x - x'‖ :=
    fun t ht x x' => by rw [hEq t ht]; exact (hFC t ht).2.2 x x'
  have hlip := ref_lip hAE0 hΦ0 hΦd (fun t ht x x' => LemEstC1Gap.lip_of_deriv_bound (hEd t ht) (hE1 t ht) x x')
  refine ⟨ft, AE, B, R, hAE0, hB0, hΦ0, hΦd, hEd, hE1, hE2,
    fun t ht => (hB t ht).2.2.1.continuous.measurable, hft0, fun t ht => (hDC t ht).1,
    fun t ht => (hDC t ht).2.1, fun t ht => (hDC t ht).2.2, fun t ht y => ?_, fun t ht => (hB t ht).2.2.2.2,
    fun t ht => (hB t ht).2.1, fun t ht x => by rw [hEq t ht], fun t ht w w' => (hlip t ht w w').1,
    fun t ht w w' => (hlip t ht w w').2⟩
  have h0 := (hB t ht).2.2.2.1 0 (by norm_num) y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  exact (le_abs_self _).trans h0

end KineticRiesz.Impl.LaneA.LemEstPicRef
