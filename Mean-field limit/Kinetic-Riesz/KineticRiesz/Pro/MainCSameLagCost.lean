module

public import KineticRiesz.Pro.MainCSameForceLag
public import KineticRiesz.Pro.MainCSameLag

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {s R α : ℝ}

variable {P : Phase d × Phase d → ℝ → Phase d × Phase d} {u r τ δ : ℝ}
  {z : Phase d} {wt : Phase d → ℝ} {C A D : ℝ≥0∞}

def lagCost (P : Phase d × Phase d → ℝ → Phase d × Phase d) (z : Phase d)
    (u τ r : ℝ) (wt : Phase d → ℝ) (w : Phase d) :=
  hitWt P z u r 0 wt w * (1 + ENNReal.ofReal (τ/r) + ‖relV P z u w‖ₑ⁻¹)

theorem lag_cost_le {kernel : Pos d → ℝ≥0∞} (hK : PairDecay kernel z.1 C α)
    (hχ : d = 2 → ∀ x, 2*r^(0.46:ℝ) < ‖x-z.1‖ → kernel x = 0) (hF : HitMass d (hitWt P z u r 0 wt) A r τ 0)
    (hV : HitMass d (hitWt P z u r (2-δ) wt) D r τ (2-δ))
    (hd : 2 ≤ d) (hg : SameGap d α δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : 0 < τ) (ht1 : τ ≤ 1) :
    ∫⁻ w : Phase d, kernel w.1 * lagCost P z u τ r wt w ≤
      (3 * diagConst C A + diagConst C D) * ENNReal.ofReal (sameRate r τ α δ) := by
  let B := ENNReal.ofReal (τ/r)
  let E := ENNReal.ofReal ((r/τ)^(1-δ))
  let k := kernel
  let F := fun w : Phase d => k w.1 * hitWt P z u r 0 wt w
  let G := fun w : Phase d => k w.1 * hitWt P z u r (2-δ) wt w
  have hm : Measurable F := (hK.1.comp measurable_fst).mul hF.meas
  have hm' : Measurable G := (hK.1.comp measurable_fst).mul hV.meas
  have he (w) : k w.1 * lagCost P z u τ r wt w ≤
      F w + B*F w + B*F w + E*G w := by
    rw [lagCost,← mul_assoc]
    change F w * _ ≤ _
    refine (mul_le_mul' le_rfl (add_le_add le_rfl
      (speed_split hg.small hr ht (relV P z u w)))).trans_eq ?_
    rw [mul_add,mul_add,mul_add,mul_one,← add_assoc]
    unfold F G B E hitWt
    rw [neg_zero,ENNReal.rpow_zero,mul_one]
    ac_rfl
  refine (lintegral_mono he).trans ?_
  have hbm : Measurable (fun w => B*F w) := hm.const_mul _
  have hem : Measurable (fun w => E*G w) := hm'.const_mul _
  rw [lintegral_add_right _ hem,lintegral_add_right _ hbm,lintegral_add_right _ hbm,
    lintegral_const_mul _ hm,lintegral_const_mul _ hm',add_mul]
  obtain ⟨h₀,h₁⟩ := lag_force hK hχ hF hd hg hr hr1 ht ht1
  refine add_le_add ?_ (lag_inverse hK hV hg hr hr1 ht)
  exact (add_le_add (add_le_add h₀ h₁) h₁).trans_eq (by ring)

#print axioms lag_cost_le

end KineticRiesz.Pro.MainC
