module

public import KineticRiesz.LaneG.FailureBump
public import KineticRiesz.LaneG.Sec5Symmetry
public import KineticRiesz.Frozen.LaneG.IsSec5CapData

/-!
# th:failure, node F5b: the cap density of `n₋` about `e_d`

Source l.5841-5843: "independent unit vectors `n₋, n₊` in small caps about `e_d, e_1` …
smooth densities, rotationally symmetric in the caps, interchanged by `S`". The density is the
bump on `B(e_d, ε)` normalised on the sphere; it satisfies the frozen `IsSec5CapData` with
`U = B(e_d, ε)` and the rotations fixing `e_d` (the form used by `fcirc_invariant_src`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG

variable {d : ℕ}

/-- `e_d` (the last coordinate vector). -/
@[expose] def eLast (d : ℕ) (hd : 2 ≤ d) : Pos d := EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1

/-- Cap density: bump on `B(e_d, ε)` normalised for the surface measure. -/
@[expose] def capDens (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (x : Pos d) : ℝ :=
  (∫ y : Metric.sphere (0 : Pos d) 1, bumpE (eLast d hd) ε (y : Pos d)
      ∂((volume : Measure (Pos d)).toSphere))⁻¹ * bumpE (eLast d hd) ε x

theorem norm_eLast (hd : 2 ≤ d) : ‖eLast d hd‖ = 1 := by simp [eLast]

theorem integral_sphere_bump_pos (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : Metric.sphere (0 : Pos d) 1, bumpE (eLast d hd) ε (y : Pos d)
      ∂((volume : Measure (Pos d)).toSphere) := by
  have hc : Continuous fun y : Metric.sphere (0 : Pos d) 1 => bumpE (eLast d hd) ε (y : Pos d) :=
    (contDiff_bumpE (eLast d hd) ε (n := 0)).continuous.comp continuous_subtype_val
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := ⟨eLast d hd, by simp [norm_eLast hd]⟩) hc (HasCompactSupport.of_compactSpace _)
    (fun y => bumpE_nonneg _ _ _) ?_
  exact (bumpE_pos (by simpa using hε)).ne'

theorem capDens_isSec5CapData (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * ε < 1) :
    IsSec5CapData (srcS d) (capDens d hd ε) ε
      (Metric.ball (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) ε)
      {R | R (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
        EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1} := by
  have hI := integral_sphere_bump_pos hd hε
  refine ⟨isSec5Symmetry_srcS d, hε, hε2, contDiff_const.mul (contDiff_bumpE _ _),
    fun x => mul_nonneg (inv_nonneg.2 hI.le) (bumpE_nonneg _ _ _), fun x hx => ?_, ?_, ?_, ?_⟩
  · have h0 : bumpE (eLast d hd) ε x ≠ 0 := fun h => hx (by simp [capDens, h])
    rw [Metric.mem_ball, dist_eq_norm]
    exact (bumpE_ne_zero_iff hε.le).1 h0
  · simp only [capDens]
    rw [integral_const_mul, inv_mul_cancel₀ hI.ne']
  · intro R hR x
    simp only [mem_ofPred_eq] at hR
    have hn : ‖R x - EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)‖ =
        ‖x - EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)‖ := by
      conv_lhs => rw [← hR]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    simp only [capDens, bumpE, eLast]
    rw [hn]
  · intro a b ha hb haU hbU
    rw [Metric.mem_ball, dist_eq_norm] at haU hbU
    exact srcS_cap_angle hd ε a b hb haU hbU

end KineticRiesz.Impl.LaneG.Failure
