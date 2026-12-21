module
public import KineticRiesz.Pro.MainCClipNumeric
public import KineticRiesz.Pro.MainCClipPowers
public import KineticRiesz.Pro.MainCClipped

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

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S V : X → ℝ} {l D M' : ℝ}

noncomputable def clipMajor (R E ξ r m : ℝ) (z : ℝ≥0∞) :=
  let D := r^(-(2*E+1)) * Real.exp (6*m)
  ENNReal.ofReal (D⁻¹ * (R*r^(-E))^2) + ENNReal.ofReal (D/(m*r^ξ/2))*z

theorem clip_exp_major {E m L A R : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hr : 0 < r) (hr1 : r ≤ 1) (hE : 0 ≤ E) (hm : 1 ≤ m)
    (hq : A * (L*r^(2*ξ)) * clipQ E r m ≤ m * r^ξ/2) {z : ℝ≥0∞}
    (hz : z ≤ ENNReal.ofReal (2 * (A * (L*r^(2*ξ)) * Real.exp (-(clipQ E r m))))) :
    clipMajor R E ξ r m z ≤ ENNReal.ofReal (((R^2 + 2) * Real.exp (-6*m))*r) := by
  have hq1 := clipQ_ge hE hm hr hr1
  have hle := (le_mul_of_one_le_right (show 0 ≤ A * (L*r^(2*ξ)) by positivity) hq1).trans hq
  let D := r^(-(2*E+1)) * Real.exp (6*m)
  have hD : 0 < D := by unfold D; positivity
  have hE' : D * Real.exp (-(clipQ E r m)) = r * Real.exp (-6*m) := by
    have he : r^(-(2*E+1)) * r^(2*E+2) = r := by
      rw [← Real.rpow_add hr, show -(2*E+1)+(2*E+2)=1 by ring,Real.rpow_one]
    unfold D
    rw [clipQ_exp hr]
    calc
      _ = (r^(-(2*E+1)) * r^(2*E+2)) * (Real.exp (6*m) * Real.exp (-12*m)) := by ring
      _ = _ := by rw [he,← Real.exp_add,show 6*m + -12*m = -6*m by ring]
  have hD' : (D / (m*r^ξ/2)) * (A * (L*r^(2*ξ))) ≤ D :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  unfold clipMajor
  refine (add_le_add le_rfl (mul_le_mul_right hz _)).trans ?_
  change ENNReal.ofReal (D⁻¹ * (R*r^(-E))^2) + ENNReal.ofReal (D/(m*r^ξ/2))*_ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = R^2 * r * Real.exp (-6*m) +
        (D/(m*r^ξ/2)) * (A * (L*r^(2*ξ))) * (2 * Real.exp (-(clipQ E r m))) := by
      rw [show D⁻¹ * (R*r^(-E))^2 = _ from clip_Young_coeff hr E R m]; ring
    _ ≤ R^2 * r * Real.exp (-6*m) + D * (2 * Real.exp (-(clipQ E r m))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hD' (by positivity))
    _ = _ := by rw [mul_left_comm D, hE']; ring

theorem clip_major_limit {E m L A R : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hr : 0 < r) (hr1 : r ≤ 1) (hE : 0 ≤ E) (hm : 1 ≤ m)
    (hq : A * (L*r^(2*ξ)) * clipQ E r m ≤ m * r^ξ/2) {z : ℕ → ℝ≥0∞}
    (hz : limsup z atTop ≤ ENNReal.ofReal (A * (L*r^(2*ξ)) * Real.exp (-(clipQ E r m)))) :
    limsup (fun n => clipMajor R E ξ r m (z n)) atTop ≤
      ENNReal.ofReal (((R^2 + 2) * Real.exp (-6*m))*r) := by
  let y := A * (L*r^(2*ξ)) * Real.exp (-(clipQ E r m))
  have hy : 0 < y := by unfold y; positivity
  have he : limsup z atTop < ENNReal.ofReal (2*y) :=
    hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (show y < 2*y by linarith))
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_lt_of_limsup_lt he] with n hn
  exact clip_exp_major hA hL hr hr1 hE hm hq hn.le

#print axioms clip_major_limit
end KineticRiesz.Pro.MainC
