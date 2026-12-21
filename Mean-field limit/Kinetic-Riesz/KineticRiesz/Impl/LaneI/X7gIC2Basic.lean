module

public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.PiLp

set_option autoImplicit false

/-!
# X7g IC.2 basics (eq:detlower, source l.8928-8950): the moment matrix and the zero-mass branch

`augVec v = (1, v)` in `R^(1+d)`, and `phaseMat h = A_h = int (1,v) (x) (1,v) h dv` for a phase density `h` on
velocity space `Pos d` (frozen abbrev `EuclideanSpace R (Fin d)`, with volume). Only the definitions and the
zero-mass branch of IC.2 are proved here: if `int h = 0` and `h >= 0` is integrable, then `A_h = 0`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

open MeasureTheory

/-- Augmented velocity `(1, v)` in `R^(1+d)`. -/
noncomputable def augVec {d : ℕ} (v : Pos d) : Fin (d + 1) → ℝ :=
  Fin.cons 1 (fun k : Fin d => v k)

/-- The moment matrix `A_h = ∫ (1,v) ⊗ (1,v) h(v) dv`. -/
noncomputable def phaseMat {d : ℕ} (h : Pos d → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => ∫ v : Pos d, augVec v i * augVec v j * h v

/-- Zero-mass branch: a nonnegative integrable phase density with zero mass has `A_h = 0`. -/
theorem phaseMat_eq_zero_of_mass_zero {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hint : Integrable h volume) (hm : ∫ v, h v = 0) : phaseMat h = 0 := by
  have hae : h =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg h0 hint).1 hm
  have key : ∀ i j : Fin (d + 1), ∫ v : Pos d, augVec v i * augVec v j * h v = 0 := by
    intro i j
    have hcongr : (fun v : Pos d => augVec v i * augVec v j * h v) =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [hae] with v hv
      simp [hv]
    rw [integral_congr_ae hcongr]
    simp
  ext i j
  simp [phaseMat, key]

/-- Zero-mass branch of IC.2: the determinant of `A_h` vanishes when `int h = 0`. -/
theorem det_phaseMat_of_mass_zero {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hint : Integrable h volume) (hm : ∫ v, h v = 0) : (phaseMat h).det = 0 := by
  rw [phaseMat_eq_zero_of_mass_zero h0 hint hm]
  exact Matrix.det_zero

end KineticRiesz.Impl.LaneI.X7gIC2
