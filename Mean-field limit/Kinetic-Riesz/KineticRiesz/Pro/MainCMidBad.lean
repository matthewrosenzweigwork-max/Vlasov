module
public import KineticRiesz.Pro.MainCOmitBadPow
public import KineticRiesz.Impl.LaneC.PropGradientInterQEndU
public import KineticRiesz.Impl.LaneC.PropGradientDischarge
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneB.Vacuum

theorem mid_bad {N Ar Ab U Y e S : ℝ} {m : ℝ≥0∞} (hN : 1 ≤ N) (he : 0 ≤ e)
    (hU : 0 ≤ U) (hY : 0 ≤ Y) (hS : 0 ≤ S) (hb : N^(-Ab) ≤ b) (hb1 : b ≤ 1)
    (hH : 0 < H) (hH1 : H ≤ 1) (hr : N^(-Ar) ≤ r) (hm : m ≤ 1)
    (hB : m ≤ ENNReal.ofReal (S * N^(-(1+d*Ar+4*Ab+Y*2))))
    {k : ℕ} (hk : k ≤ 4) :
    ENNReal.ofReal (b⁻¹ ^ k * (U * N^Y)^2) * m ≤
      ENNReal.ofReal (U^2*S*r^d*(N^(-(1/2:ℝ))*H^(-e))^2) := by
  have hn : 0 < N := by linarith
  have hb0 := (Real.rpow_pos_of_pos hn _).trans_le hb
  have hr0 := (Real.rpow_pos_of_pos hn _).trans_le hr
  have h := bad_power (A:=1+d*Ar) hN (q:=1) one_pos le_rfl
    (by rw [mul_one]) (show 0 ≤ Y * 2 by positivity) hb (le_rfl (a:=(0:ℝ))) (sq_nonneg U) hS hm hB
  rw [zero_add,Real.rpow_one,ENNReal.ofReal_zero,mul_zero,zero_add] at h
  rw [ENNReal.ofReal_mul (by positivity),mul_assoc,mul_comm _ m]
  refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (pow_le_pow_right₀ (one_le_inv₀ hb0 |>.2 hb1) hk)) ?_) (h.trans ?_)
  · rw [mul_pow,← Real.rpow_natCast (N^Y) 2, ← Real.rpow_mul hn.le]
    simp
  · apply ENNReal.ofReal_le_ofReal
    have Hge : 1 ≤ H ^ (-e) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH hH1 (by linarith)
    calc
      _ = U^2*S*(N^(-Ar))^d*(N^(-(1/2:ℝ))*1)^2 := by
        rw [mul_one,← Real.rpow_natCast (N^(-Ar)) d,← Real.rpow_natCast (N^(-(1/2:ℝ))) 2,
          ← Real.rpow_mul hn.le,← Real.rpow_mul hn.le,mul_assoc (U^2*S),← Real.rpow_add hn]
        congr 2; push_cast; ring
      _ ≤ _ := by gcongr

theorem Afield_exclude (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (J : Finset (Fin N)) (i j : Fin N) (Z : Config d N) (t : ℝ) (A : Bool) :
    Afield K χ r₀ M δ H α f Zf (J.filter fun k => k ≠ i ∧ k ≠ j) Z i j t A =
      Afield K χ r₀ M δ H α f Zf J Z i j t A := by
  simp [Afield, Vshift, Ushift, Bfield, Finset.filter_filter]

#print axioms mid_bad
end KineticRiesz.Pro.MainC
