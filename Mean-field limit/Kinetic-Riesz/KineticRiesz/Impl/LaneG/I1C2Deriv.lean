module

public import KineticRiesz.Impl.LaneG.I1C2Psi

/-!
# I1-C2, node C2-4 (formulas): `p`-derivatives of the logarithmic orbit (lane F)

Source l.5960-5974 ("These same formulas give, through order two in the indicated parameters, the
crude bounds eq:logcrude"). With `r = r₀(p)`, `u = u₀ + t√κ/r`, `a = p/κ`, `W = (u-u₀)Y'(u) - Y(u)`:
`∂_p r = -a r`, `∂_p u = a (u-u₀)`,
`∂_p (rY(u)) = a r W`, `∂_p² (rY(u)) = (1/κ - a²) r W + a² r (u-u₀)² Y''(u)`,
`∂_p (√κ Y'(u)) = √κ a (u-u₀) Y''(u)` (the source's `∂_p y' = (p/√κ)(u-u₀) Y/|Y|²`), and
`∂_p² (√κ Y'(u)) = √κ (1/κ + a²)(u-u₀) Y''(u) + √κ a² (u-u₀)² Y'''(u)`,
with `Y'' = |Y|⁻² Y` and `Y''' = |Y|⁻² Y' - 2⟪Y, Y'⟫|Y|⁻⁴ Y`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

/-- `Y'''` along a unit log pair. -/
@[expose] def logY3 (Y Y' : ℝ → ℂ) (u : ℝ) : ℂ :=
  (((‖Y u‖ ^ 2)⁻¹ : ℝ) : ℂ) * Y' u +
    ((-(2 * inner ℝ (Y u) (Y' u)) / (‖Y u‖ ^ 2) ^ 2 : ℝ) : ℂ) * Y u

/-- First `p`-derivative of the planar position. -/
@[expose] def lposD1 (Y Y' : ℝ → ℂ) (κ u₀ t p : ℝ) : ℂ :=
  ((p / κ * lr κ p : ℝ) : ℂ) *
    (((lu κ u₀ t p - u₀ : ℝ) : ℂ) * Y' (lu κ u₀ t p) - Y (lu κ u₀ t p))

/-- Second `p`-derivative of the planar position. -/
@[expose] def lposD2 (Y Y' : ℝ → ℂ) (κ u₀ t p : ℝ) : ℂ :=
  ((1 / κ * lr κ p - (p / κ) ^ 2 * lr κ p : ℝ) : ℂ) *
      (((lu κ u₀ t p - u₀ : ℝ) : ℂ) * Y' (lu κ u₀ t p) - Y (lu κ u₀ t p)) +
    (((p / κ) ^ 2 * lr κ p * (lu κ u₀ t p - u₀) ^ 2 : ℝ) : ℂ) * logField 1 (Y (lu κ u₀ t p))

/-- First `p`-derivative of the planar velocity. -/
@[expose] def lvelD1 (Y : ℝ → ℂ) (κ u₀ t p : ℝ) : ℂ :=
  ((Real.sqrt κ * (p / κ) * (lu κ u₀ t p - u₀) : ℝ) : ℂ) * logField 1 (Y (lu κ u₀ t p))

/-- Second `p`-derivative of the planar velocity. -/
@[expose] def lvelD2 (Y Y' : ℝ → ℂ) (κ u₀ t p : ℝ) : ℂ :=
  ((Real.sqrt κ * (1 / κ + (p / κ) ^ 2) * (lu κ u₀ t p - u₀) : ℝ) : ℂ) *
      logField 1 (Y (lu κ u₀ t p)) +
    ((Real.sqrt κ * (p / κ) ^ 2 * (lu κ u₀ t p - u₀) ^ 2 : ℝ) : ℂ) * logY3 Y Y' (lu κ u₀ t p)

theorem hasDerivAt_lr {κ : ℝ} (hκ : 0 < κ) (p : ℝ) : HasDerivAt (lr κ) (-(p / κ) * lr κ p) p := by
  have h := ((hasDerivAt_pow 2 p).neg.div_const (2 * κ)).exp
  show HasDerivAt (fun p => Real.exp (-(p ^ 2) / (2 * κ))) _ p
  convert h using 1
  rw [lr]
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem hasDerivAt_lu {κ : ℝ} (hκ : 0 < κ) (u₀ t p : ℝ) :
    HasDerivAt (lu κ u₀ t) (p / κ * (lu κ u₀ t p - u₀)) p := by
  have e : lu κ u₀ t = fun p => u₀ + t * Real.sqrt κ * (lr κ p)⁻¹ := by
    funext p; simp only [lu, div_eq_mul_inv]
  have h := (((hasDerivAt_lr hκ p).inv (lr_pos κ p).ne').const_mul (t * Real.sqrt κ)).const_add u₀
  rw [e]
  convert h using 1
  have := (lr_pos κ p).ne'
  simp only [add_sub_cancel_left]
  field_simp

section pderiv

variable {b κ u₀ t : ℝ} {Y Y' : ℝ → ℂ}

theorem hasDerivAt_lpos_p (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) (p : ℝ) :
    HasDerivAt (lpos Y κ u₀ t) (lposD1 Y Y' κ u₀ t p) p := by
  have h1 := (hasDerivAt_lr hκ p).ofReal_comp
  have h2 := (hY.dz (lu κ u₀ t p)).scomp p (hasDerivAt_lu hκ u₀ t p)
  refine (h1.mul h2).congr_deriv ?_
  rw [lposD1, Complex.real_smul]
  simp only [Function.comp_apply]
  push_cast
  ring

theorem hasDerivAt_lposD1 (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) (p : ℝ) :
    HasDerivAt (lposD1 Y Y' κ u₀ t) (lposD2 Y Y' κ u₀ t p) p := by
  have hc := (((hasDerivAt_id p).div_const κ).mul (hasDerivAt_lr hκ p)).ofReal_comp
  have hm := ((hasDerivAt_lu hκ u₀ t p).sub_const u₀).ofReal_comp
  have h1 := (hY.ddz (lu κ u₀ t p)).scomp p (hasDerivAt_lu hκ u₀ t p)
  have h2 := (hY.dz (lu κ u₀ t p)).scomp p (hasDerivAt_lu hκ u₀ t p)
  have h := hc.mul ((hm.mul h1).sub h2)
  refine h.congr_deriv ?_
  rw [lposD2, Complex.real_smul, Complex.real_smul, logField]
  simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id]
  push_cast
  ring

theorem hasDerivAt_lvel_p (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) (p : ℝ) :
    HasDerivAt (lvel Y' κ u₀ t) (lvelD1 Y κ u₀ t p) p := by
  have h1 := ((hY.ddz (lu κ u₀ t p)).scomp p (hasDerivAt_lu hκ u₀ t p)).const_mul
    ((Real.sqrt κ : ℝ) : ℂ)
  refine h1.congr_deriv ?_
  rw [lvelD1, Complex.real_smul, logField]
  push_cast
  ring

theorem hasDerivAt_logField_comp (hY : PairAngle.IsLogPair 1 1 b Y Y') (u : ℝ) :
    HasDerivAt (fun u => logField 1 (Y u)) (logY3 Y Y' u) u := by
  have hn : ‖Y u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hY.ne u))
  have h1 := (((hY.dz u).norm_sq.inv hn).const_mul 1).ofReal_comp
  refine (h1.mul (hY.dz u)).congr_deriv ?_
  rw [logY3]
  simp only [Pi.inv_apply]
  push_cast
  ring

theorem hasDerivAt_lvelD1 (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) (p : ℝ) :
    HasDerivAt (lvelD1 Y κ u₀ t) (lvelD2 Y Y' κ u₀ t p) p := by
  have hg := ((((hasDerivAt_id p).div_const κ).const_mul (Real.sqrt κ)).mul
    ((hasDerivAt_lu hκ u₀ t p).sub_const u₀)).ofReal_comp
  have hF := (hasDerivAt_logField_comp hY (lu κ u₀ t p)).scomp p (hasDerivAt_lu hκ u₀ t p)
  refine (hg.mul hF).congr_deriv ?_
  rw [lvelD2, Complex.real_smul]
  simp only [Function.comp_apply, Pi.mul_apply, id]
  push_cast
  ring

theorem deriv_lpos (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) :
    deriv (lpos Y κ u₀ t) = lposD1 Y Y' κ u₀ t :=
  funext fun p => (hasDerivAt_lpos_p hY hκ p).deriv

theorem iteratedDeriv_two_lpos (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) (p : ℝ) :
    iteratedDeriv 2 (lpos Y κ u₀ t) p = lposD2 Y Y' κ u₀ t p := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_lpos hY hκ]
  exact (hasDerivAt_lposD1 hY hκ p).deriv

theorem deriv_lvel (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) :
    deriv (lvel Y' κ u₀ t) = lvelD1 Y κ u₀ t :=
  funext fun p => (hasDerivAt_lvel_p hY hκ p).deriv

theorem iteratedDeriv_two_lvel (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) (p : ℝ) :
    iteratedDeriv 2 (lvel Y' κ u₀ t) p = lvelD2 Y Y' κ u₀ t p := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_lvel hY hκ]
  exact (hasDerivAt_lvelD1 hY hκ p).deriv

end pderiv

end KineticRiesz.Impl.LaneG.I1C2
