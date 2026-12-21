module
public import KineticRiesz.Pro.MainCCanonKernel

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

variable {Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {h₀ C : ℝ} {Cp : ℝ → ℝ} {N₀ i : ℕ}

/-- A scalar of uniformly bounded magnitude suffices on this range.
We can therefore keep its measurability in time out of the tail estimate. -/
theorem clip_square_stat {ν : Measure (Phase d)} [IsProbabilityMeasure ν]
    {U W : Phase d → Phase d → ℝ} {D A x m : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hm : 0 ≤ m) (hx : |x| ≤ m)
    (hu : IsCentered ν ν U) (hw : IsCentered ν ν W)
    (hu₂ : eLpNorm (Function.uncurry U) 2 (ν.prod ν) ≤ ENNReal.ofReal A)
    (hw₂ : eLpNorm (Function.uncurry W) 2 (ν.prod ν) ≤ ENNReal.ofReal D) :
    eLpNorm (fun z : Config d N => ustat U z - ustat W z - x) 2
      (Measure.pi fun _ : Fin N => ν) ≤ ENNReal.ofReal (2*A+2*D+m) := by
  change eLpNorm (ustat U - ustat W - fun _ : Config d N => x) 2 _ ≤ _
  rw [ENNReal.ofReal_add (by positivity) hm,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add
    ((eLpNorm_sub_le (by norm_num)).trans (add_le_add
      (((lem_stats (d := d)).1 N ν U hu).trans (mul_le_mul_right hu₂ _))
      (((lem_stats (d := d)).1 N ν W hw).trans (mul_le_mul_right hw₂ _)))) ?_)
  rw [eLpNorm_const _ (by norm_num) (NeZero.ne _),measure_univ,ENNReal.one_rpow,mul_one,
    Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hx

theorem clip_square_cost {D A δ m : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) :
    2*(A*r^(-e))+2*(D*r^δ)+m ≤ (2*A+2*D+m)*r^(-|e|) := by
  rw [add_mul,add_mul,← mul_assoc,← mul_assoc 2 D]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
      (neg_le_neg (le_abs_self _))) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
      (by linarith [abs_nonneg e])) (by positivity))) ?_
  refine le_mul_of_one_le_right hm ?_
  simpa using (Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_nonpos.mpr (abs_nonneg e)))

#print axioms clip_square_stat
#print axioms clip_square_cost
end KineticRiesz.Pro.MainC
