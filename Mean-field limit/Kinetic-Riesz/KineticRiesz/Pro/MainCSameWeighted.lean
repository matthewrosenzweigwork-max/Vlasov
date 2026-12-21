module
public import KineticRiesz.Frozen.Shared.densMeas

public import KineticRiesz.Pro.MainCSameMajorant
public import KineticRiesz.Pro.MainCSameTime

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {r α δ : ℝ} {wt S g : Phase d → ℝ} {C A B W V : ℝ≥0∞}
  {D : Phase d × Phase d → ℝ≥0∞}

theorem same_weighted (w z : Phase d) (hr : 0 < r) (hu : u ≤ t)
    (hg : 0 ≤ g w) (hS : 0 ≤ S w)
    (h₁ : ENNReal.ofReal (g w * S w) ≤ W * ENNReal.ofReal (wt w))
    (h₂ : ENNReal.ofReal (g w * S w^2) ≤ W * ENNReal.ofReal (wt w)) :
    ENNReal.ofReal (g w) * majorant P r t u S (w,z) ≤ W * lagCost P z u (t-u) r wt w := by
  let Y := ‖relV P z u w‖ₑ⁻¹
  let X := (closedBall (0:Pos d) (3*r)).indicator (1 : Pos d → ℝ≥0∞) (relX P z u w)
  let E := ENNReal.ofReal (wt w)
  have hτ : 0 ≤ (t-u)/r := div_nonneg (sub_nonneg.mpr hu) hr.le
  unfold lagCost hitWt
  rw [neg_zero,ENNReal.rpow_zero,mul_one,majorant,
    ENNReal.ofReal_add (mul_nonneg hS hτ) (sq_nonneg _),
    ENNReal.ofReal_mul hS]
  change ENNReal.ofReal _ * (X * (_ + ENNReal.ofReal _ * Y)) ≤ W * (X * E * (1+_+Y))
  calc
    _ = X * (ENNReal.ofReal (g w * S w^2) +
        ENNReal.ofReal (g w * S w) * ENNReal.ofReal ((t-u)/r) +
        ENNReal.ofReal (g w * S w)*Y) := by
      rw [ENNReal.ofReal_mul hg, ENNReal.ofReal_mul hg]
      ring
    _ ≤ X * (W*E + W*E*ENNReal.ofReal ((t-u)/r) + W*E*Y) :=
      mul_le_mul' le_rfl (add_le_add (add_le_add h₂ (mul_le_mul' h₁ le_rfl))
        (mul_le_mul' h₁ le_rfl))
    _ = _ := by ring

theorem deriv_force_l1 (z : Phase d)
    (hD : SameMajorized D P u₀ t r α S B)
    {kernel : Pos d → ℝ≥0∞} (hK : PairDecay kernel z.1 C α)
    (hχ : d = 2 → ∀ x, 2*r^(0.46:ℝ) < ‖x-z.1‖ → kernel x = 0)
    (hF : ∀ u ∈ Icc u₀ t, u < t → HitMass d (hitWt P z u r 0 wt) A r (t-u) 0)
    (hV : ∀ u ∈ Icc u₀ t, u < t → HitMass d (hitWt P z u r (2-δ) wt) V r (t-u) (2-δ))
    (hd : 2 ≤ d) (hgap : SameGap d α δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hut : u₀ ≤ t) (htu : t-u₀ ≤ 1) (hwt : Measurable wt)
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t))
    (hg : ∀ w, 0 ≤ g w) (hgm : Measurable g) (hS : ∀ w, 0 ≤ S w)
    (h₁ : ∀ w, ENNReal.ofReal (g w * S w) ≤ W * ENNReal.ofReal (wt w))
    (h₂ : ∀ w, ENNReal.ofReal (g w * S w^2) ≤ W * ENNReal.ofReal (wt w))
    (hB : B ≠ ⊤) (hW : W ≠ ⊤) (hfin : ∀ x, kernel x ≠ ⊤) :
    ∫⁻ w, kernel w.1 * D (w,z) ∂densMeas g ≤
      B*W * ((3 * diagConst C A + diagConst C V) * ENNReal.ofReal (1 / δ)) *
        ENNReal.ofReal (r^δ) := by
  let k := kernel
  let J := ENNReal.ofReal (r^(-α))*B
  have hJ : J ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have ht := lag_cost_integral z hK hχ hF hV hd hgap hr hr1 hut htu hwt hPc
  have hi := mul_le_mul' (le_refl (J*W)) ht
  rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _ hgm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine le_trans ?_ (hi.trans_eq ?_)
  · rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hJ hW)]
    refine lintegral_mono (fun w => ?_)
    refine le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hD (w,z)))) ?_
    have hk : k w.1 ≠ ⊤ := hfin _
    rw [← lintegral_const_mul' _ _ hJ,← lintegral_const_mul' _ _ hk,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hJ hW)]
    refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
    have h := mul_le_mul' (le_refl (J*k w.1))
      (same_weighted (P:=P) w z hr hu.2 (hg w) (hS w) (h₁ w) (h₂ w))
    exact le_trans (le_of_eq (by unfold J k; ac_rfl)) (h.trans_eq (by unfold J k; ac_rfl))
  · have he : ENNReal.ofReal (r^δ) = ENNReal.ofReal (r^(-α)) * ENNReal.ofReal (r^(α+δ)) := by
      rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_add hr,neg_add_cancel_left]
    rw [he]
    unfold J
    ac_rfl

#print axioms deriv_force_l1

end KineticRiesz.Pro.MainC
