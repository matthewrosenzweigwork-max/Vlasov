module
public import KineticRiesz.Pro.MainCClipParams
public import KineticRiesz.Pro.MainPBound

/-! The source exponent in the common parameter choice agrees with the
one in the integrated estimate for the third range. -/
set_option autoImplicit false
@[expose] public section
open KineticRiesz.Impl.LaneC.LemFieldderAux
namespace KineticRiesz.Pro.MainC

theorem shiftM_eq_posM {d : ℕ} {xs c₀ c₁ N r : ℝ} (hN : 1 < N) (hr : 0 < r)
    (h : r < N^(-c₁)) :
    shiftM d xs c₀ c₁ (-Real.log r / Real.log N) = posM d := by
  have he : N ^ (-(-Real.log r / Real.log N)) = r := rpow_neg_logdiv hN hr
  have hc : c₁ < -Real.log r / Real.log N := by
    rw [← he] at h
    have := (Real.rpow_lt_rpow_left_iff hN).mp h
    linarith
  rw [shiftM,if_neg (not_le.mpr hc)]
  rfl

#print axioms shiftM_eq_posM
end KineticRiesz.Pro.MainC
