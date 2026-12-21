module

public import KineticRiesz.Pro.MainCSameMass
public import KineticRiesz.Pro.MainCSameSplit

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {s R α : ℝ}

variable {k : Pos d → ℝ≥0∞} {y : Pos d} {r τ p : ℝ} {C A : ℝ≥0∞} {F : Phase d → ℝ≥0∞}

def diagConst (C A : ℝ≥0∞) := C*A + C*A

theorem diag_short (hK : PairDecay k y C α) (hF : HitMass d F A r τ p)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ z, k z.1 * F z ≤ diagConst C A * ENNReal.ofReal (r^d * r^(-α)) := by
  refine (current_split hK hF.meas hF.fiber hF.mass hr hr1).trans_eq ?_
  rw [diagConst, add_mul, ENNReal.ofReal_mul (by positivity)]
  ac_rfl

theorem diag_long (hK : PairDecay k y C α) (hF : HitMass d F A r τ 0)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hr : 0 < r) :
    ∫⁻ z, k z.1 * F z ≤ diagConst C A * ENNReal.ofReal (r^d * τ^(-α)) := by
  refine (current_split hK hF.meas (hF.single rfl) hF.mass ht ht1).trans_eq ?_
  have he : (τ^d * τ^(-α)) * (r/τ)^d = r^d * τ^(-α) := by rw [div_pow]; field_simp
  rw [diagConst, add_mul]
  congr 1
  · rw [← he,ENNReal.ofReal_mul (show 0 ≤ τ^d*τ^(-α) by positivity)]
    ac_rfl
  · rw [ENNReal.ofReal_mul (show 0 ≤ r^d by positivity)]
    ac_rfl

theorem diag_plane (hK : PairDecay k y C α) (hF : HitMass d F A r τ 0)
    (hR : 0 < R) (hR1 : R ≤ 1) (hk : ∀ x, 2*R < ‖x-y‖ → k x = 0) :
    ∫⁻ z, k z.1 * F z ≤ diagConst C A * ENNReal.ofReal ((R^d * R^(-α)) * (r/τ)^d) := by
  have he : (closedBall y (2*R)).indicator k = k := by
    funext x
    by_cases h : x ∈ closedBall y (2*R)
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hk x (by simpa [mem_closedBall,dist_eq_norm] using h)]
  have hb := current_near hK hF.meas (hF.single rfl) hR hR1
  rw [he] at hb
  unfold diagConst
  refine hb.trans (le_trans ?_ (mul_le_mul' (le_add_right (le_rfl : C*A ≤ C*A)) le_rfl))
  rw [ENNReal.ofReal_mul (show 0 ≤ R^d*R^(-α) by positivity)]
  exact le_of_eq (by ac_rfl)

#print axioms diag_long
#print axioms diag_plane
end KineticRiesz.Pro.MainC
