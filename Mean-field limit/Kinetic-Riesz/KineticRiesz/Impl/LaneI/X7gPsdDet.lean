module

public import KineticRiesz.Impl.LaneI.X7gIC2Ident
public import KineticRiesz.Impl.LaneI.X7gIC2Detlower
public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive semidefinite helpers for the Serre step (statement-independent)

`phaseMat h` is positive semidefinite for a nonnegative density with finite second moment; `padSpatial S` is positive
semidefinite for `S` positive semidefinite; the determinant is monotone on positive semidefinite sums; hence
`m^{p_*} <= C b^{2/d} (det (A_h + diag(0,S)))^{1/d}` (eq:detlower for the enlarged matrix, source l.8970-8978).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gPsdDet

open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
open scoped MatrixOrder Matrix

theorem integrable_aug_aug {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v) (hint : Integrable h volume)
    (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) (i j : Fin (d + 1)) :
    Integrable (fun v : Pos d => augVec v i * augVec v j * h v) volume := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simpa [augVec_zero] using hint
    | succ l => simpa [augVec_zero, augVec_succ] using integrable_coord_mul h0 hint hint2 l
  | succ k =>
    induction j using Fin.cases with
    | zero => simpa [augVec_zero, augVec_succ] using integrable_coord_mul h0 hint hint2 k
    | succ l => simpa [augVec_succ] using integrable_coord_mul_coord_mul h0 hint hint2 k l

theorem phaseMat_posSemidef {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v) (hint : Integrable h volume)
    (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) : (phaseMat h).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext (fun i j => ?_), fun c => ?_⟩
  · rw [star_trivial]
    simp only [phaseMat, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
  · have hI := integrable_aug_aug h0 hint hint2
    have e1 : ∀ v : Pos d, (∑ i, c i * augVec v i) ^ 2 * h v =
        ∑ i, ∑ j, c i * c j * (augVec v i * augVec v j * h v) := by
      intro v
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have e2 : ∫ v : Pos d, (∑ i, c i * augVec v i) ^ 2 * h v =
        ∑ i, ∑ j, c i * c j * ∫ v : Pos d, augVec v i * augVec v j * h v := by
      simp_rw [e1]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
        (fun j _ => (hI i j).const_mul _))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => (hI i j).const_mul _)]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have e3 : star c ⬝ᵥ (phaseMat h).mulVec c =
        ∑ i, ∑ j, c i * c j * ∫ v : Pos d, augVec v i * augVec v j * h v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, phaseMat, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e3, ← e2]
    exact integral_nonneg fun v => mul_nonneg (sq_nonneg _) (h0 v)

theorem padSpatial_zero_left {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (j : Fin (d + 1)) :
    padSpatial S 0 j = 0 := by
  simp [padSpatial]

theorem padSpatial_succ_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    padSpatial S k.succ 0 = 0 := by
  simp [padSpatial]

theorem padSpatial_succ_succ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k l : Fin d) :
    padSpatial S k.succ l.succ = S k l := by
  simp [padSpatial]

theorem padSpatial_posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (padSpatial S).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext (fun i j => ?_), fun c => ?_⟩
  · rw [star_trivial]
    induction i using Fin.cases with
    | zero =>
      rw [padSpatial_zero_left]
      induction j using Fin.cases with
      | zero => rw [padSpatial_zero_left]
      | succ l => rw [padSpatial_succ_zero]
    | succ k =>
      induction j using Fin.cases with
      | zero => rw [padSpatial_succ_zero, padSpatial_zero_left]
      | succ l =>
        rw [padSpatial_succ_succ, padSpatial_succ_succ]
        have := hS.1.apply k l
        simpa [star_trivial] using this
  · have h := hS.dotProduct_mulVec_nonneg (fun k : Fin d => c k.succ)
    have e : star c ⬝ᵥ (padSpatial S).mulVec c =
        star (fun k : Fin d => c k.succ) ⬝ᵥ S.mulVec (fun k : Fin d => c k.succ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_succ,
        padSpatial_zero_left, padSpatial_succ_zero, padSpatial_succ_succ]
      simp
    rw [e]
    exact h

/-- `det (1 + C) >= 1` for a positive semidefinite `C`. -/
theorem one_le_det_one_add {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) : 1 ≤ (1 + C).det := by
  have hM : (1 + C).IsHermitian := (Matrix.PosSemidef.one.add hC).isHermitian
  rw [hM.det_eq_prod_eigenvalues]
  have h1 : ∀ i, 1 ≤ hM.eigenvalues i := fun i => by
    set v : n → ℝ := ⇑(hM.eigenvectorBasis i) with hv
    have hmul : (1 + C) *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
    have hCv : C *ᵥ v = (hM.eigenvalues i - 1) • v := by
      have : v + C *ᵥ v = hM.eigenvalues i • v := by
        rw [← hmul, Matrix.add_mulVec, Matrix.one_mulVec]
      rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
      exact this
    have hne : v ≠ 0 := by
      intro h0
      have := (hM.eigenvectorBasis.orthonormal.ne_zero i)
      apply this
      ext j
      simpa [hv] using congr_fun h0 j
    have hpos : 0 < star v ⬝ᵥ v := Matrix.dotProduct_star_self_pos_iff.2 hne
    have hq := hC.dotProduct_mulVec_nonneg v
    rw [hCv, dotProduct_smul, smul_eq_mul] at hq
    have : 0 ≤ hM.eigenvalues i - 1 := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.1 hneg) hpos
      linarith
    linarith
  simpa using Finset.one_le_prod₀ (fun i _ => h1 i)

/-- The determinant is monotone on sums of positive semidefinite matrices. -/
theorem det_le_det_add {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : A.det ≤ (A + B).det := by
  by_cases h0 : A.det = 0
  · rw [h0]
    exact (hA.add hB).det_nonneg
  have hA0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.2 hA
  set R : Matrix n n ℝ := CFC.sqrt A with hR
  have hRsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA0
  have hRh : Rᴴ = R := hRsd.isHermitian.eq
  have hdetR : R.det ≠ 0 := by
    intro h
    apply h0
    rw [← hRR, Matrix.det_mul, h, zero_mul]
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.2 hdetR
  set S : Matrix n n ℝ := R⁻¹ with hS
  have hRS : R * S = 1 := Matrix.mul_nonsing_inv R hRu
  have hB' : (Sᴴ * B * S).PosSemidef := hB.conjTranspose_mul_mul_same S
  have key : Sᴴ * (A + B) * S = 1 + Sᴴ * B * S := by
    have e1 : Sᴴ * A * S = 1 := by
      rw [← hRR]
      have : Sᴴ * (R * R) * S = (Sᴴ * Rᴴ) * (R * S) := by rw [hRh]; noncomm_ring
      rw [this, hRS, ← Matrix.conjTranspose_mul, hRS]
      simp
    rw [Matrix.mul_add, Matrix.add_mul, e1]
  have hd := one_le_det_one_add hB'
  rw [← key] at hd
  have hdS : S.det = (R.det)⁻¹ := by
    rw [hS, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hdSh : Sᴴ.det = (R.det)⁻¹ := by
    rw [Matrix.det_conjTranspose, star_trivial, hdS]
  rw [Matrix.det_mul, Matrix.det_mul, hdSh, hdS] at hd
  have hdA : A.det = R.det ^ 2 := by rw [← hRR, Matrix.det_mul, sq]
  have hpos : 0 < R.det ^ 2 := by positivity
  rw [hdA]
  have : 1 ≤ (R.det)⁻¹ * (A + B).det * (R.det)⁻¹ := hd
  have e : (R.det)⁻¹ * (A + B).det * (R.det)⁻¹ = (A + B).det / R.det ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ hpos] at this
  linarith

/-- eq:detlower for the enlarged matrix `A_h + diag(0,S)` (source l.8970-8978: "Since `A >= A_{F_t} >= 0`, the
determinant increases"). -/
theorem rho_pow_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (h : Pos d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef →
      (∀ v, 0 ≤ h v) → (∀ v, h v ≤ b) → Integrable h volume →
      Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume →
      (∫ v, h v) ^ (((d : ℝ) + 3) / d) ≤
        C * b ^ (2 / (d : ℝ)) * (phaseMat h + padSpatial S).det ^ (1 / (d : ℝ)) := by
  obtain ⟨C, hC, hCh⟩ := detlower hd
  refine ⟨C, hC, fun b h S hS h0 hb hint hint2 => ?_⟩
  have hb0 : 0 ≤ b := le_trans (h0 0) (hb 0)
  refine (hCh b h h0 hb hint hint2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (Real.rpow_nonneg hb0 _))
  exact Real.rpow_le_rpow (det_phaseMat_nonneg h0 hint hint2)
    (det_le_det_add (phaseMat_posSemidef h0 hint hint2) (padSpatial_posSemidef hS))
    (by positivity)

end KineticRiesz.Impl.LaneI.X7gPsdDet
