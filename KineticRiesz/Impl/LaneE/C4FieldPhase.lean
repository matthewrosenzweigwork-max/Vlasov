module

public import KineticRiesz.Impl.LaneE.C4C1Dens
public import KineticRiesz.Impl.LaneE.C4FieldC1

/-!
# th:main approximation chain, C4.2 node H2.boot input: field `C¹` bound from phase `C¹` bounds (source l.5368-5372, 5376-5377)

For a `C¹` phase function `h` supported in the phase ball of radius `R` with `|h| ≤ M`, `‖Dh‖ ≤ G`, the field `E[h]` and its
derivative are bounded by `C_R M` and `C_R G`, `C_R = ‖lsmul.flip‖ (nearConst + |B_R|) |B_R|` (moving the derivative onto the
spatial density, C4FieldC1, with the spatial density bounds of C4C1Dens on the velocity ball).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric

variable {d : ℕ}

/-- The constant `C_R`. -/
noncomputable def fieldC1Const (d : ℕ) (s R : ℝ) : ℝ :=
  ‖((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pos d →L[ℝ] Pos d).flip)‖ *
    (LaneA.nearConst d s + (volume : Measure (Pos d)).real (closedBall 0 R)) *
      (volume : Measure (Pos d)).real (closedBall 0 R)

theorem field_c1_of_phase {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {h : Phase d → ℝ} (hh : ContDiff ℝ 1 h)
    {R G M : ℝ} (hR : ∀ z, h z ≠ 0 → ‖z‖ ≤ R) (hG : ∀ z, ‖fderiv ℝ h z‖ ≤ G) (hM : ∀ z, |h z| ≤ M) (x : Pos d) :
    ‖rieszFieldSmooth s h x‖ ≤ fieldC1Const d s R * M ∧
      ‖fderiv ℝ (rieszFieldSmooth s h) x‖ ≤ fieldC1Const d s R * G := by
  have hρ1 := contDiff_spatialDensity hh hR hG hM
  have hS : ∀ y v, (y, v) ∈ tsupport h → v ∈ closedBall (0 : Pos d) R := fun y v hyv => by
    have := mem_closedBall_zero_iff.1 (tsupport_subset_ball hR hyv)
    exact mem_closedBall_zero_iff.2 ((norm_snd_le (y, v)).trans this)
  have hS' : ∀ y v, h (y, v) ≠ 0 → v ∈ closedBall (0 : Pos d) R := fun y v hyv =>
    hS y v (subset_tsupport h hyv)
  have hvol : (volume : Measure (Pos d)) (closedBall 0 R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hρ0 : ∀ y, |spatialDensity h y| ≤ M * volume.real (closedBall (0 : Pos d) R) := fun y =>
    abs_spatialDensity_le (S := fun _ => closedBall 0 R) hM (fun _ => measurableSet_closedBall) (fun _ => hvol)
      hS' y
  have hρd : ∀ y, ‖fderiv ℝ (spatialDensity h) y‖ ≤ G * volume.real (closedBall (0 : Pos d) R) := fun y =>
    norm_fderiv_spatialDensity_le (S := fun _ => closedBall 0 R) hh hR hG hM (fun _ => measurableSet_closedBall)
      (fun _ => hvol) hS y
  have hρR : ∀ y : Pos d, R < ‖y‖ → spatialDensity h y = 0 := fun y hy => by
    have : ∀ v, h (y, v) = 0 := fun v => by
      by_contra hne
      have := (norm_fst_le (y, v)).trans (hR _ hne)
      exact absurd this (not_le.2 hy)
    simp [spatialDensity, this]
  set V := (volume : Measure (Pos d)).real (closedBall 0 R)
  have hV0 : 0 ≤ V := measureReal_nonneg
  constructor
  · have := norm_iteratedFDeriv_field_le_of_rho hs0 hsd 0 hρ1 (hρ1.of_le (by norm_num)) hρR
      (A := M * V) (fun y => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hρ0 y) x
    rw [norm_iteratedFDeriv_zero] at this
    refine this.trans_eq ?_
    simp only [fieldC1Const, V]; ring
  · have := norm_iteratedFDeriv_field_le_of_rho hs0 hsd 1 hρ1 hρ1 hρR
      (A := G * V) (fun y => by rw [norm_iteratedFDeriv_one]; exact hρd y) x
    rw [norm_iteratedFDeriv_one] at this
    refine this.trans_eq ?_
    simp only [fieldC1Const, V]; ring

end KineticRiesz.Impl.LaneE.C4
