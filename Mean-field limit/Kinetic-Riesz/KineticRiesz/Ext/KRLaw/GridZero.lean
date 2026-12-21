module
public import KineticRiesz.Ext.KRLaw.Safe
public import KineticRiesz.Ext.KRLaw.CoreMass
public import KineticRiesz.Ext.KRLaw.Numeric
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.Round KineticRiesz.Impl.LaneG.Perturb

theorem volume_zero {D r : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ᶠ N in atTop, 0 < D N) (hr : ∀ᶠ N in atTop, 0 ≤ r N)
    (hz : Tendsto r atTop (𝓝 0))
    (h : Tendsto (fun N => r N / D N) atTop (𝓝 0)) :
    Tendsto (fun N => volume (badGrid d (D N) (r N) R)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N => (2 * (R + r N) / D N + 1) * (2 * r N)) atTop (𝓝 0) := by
    have h1 := ((((hz.const_add R).const_mul 4).mul h).add (hz.const_mul 2))
    simp only [mul_zero,add_zero] at h1
    refine h1.congr fun N => ?_
    ring
  have hm := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hm
  have hn := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2*R)^(d-1)) hm (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  rw [zero_mul] at hn
  have hp := ENNReal.Tendsto.const_mul (a := (d:ℝ≥0∞)) hn (Or.inr (by simp))
  rw [mul_zero] at hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hD,hr] with N hp hn using grid_vol hp hn hR

@[expose] def Dx (b u : ℝ) (N : ℕ) := (N:ℝ)^(-b) / u
@[expose] def Dv (a b u : ℝ) (N : ℕ) := (N:ℝ)^(a-b) / u

variable {s a b c η R V u : ℝ} (H : Powers d s a b c η)
include H

theorem Powers.grid_zero {E : ℕ → ℝ} (hR : 0 ≤ R) (hu : 0 < u)
    (hE : ∀ᶠ N in atTop, 0 ≤ E N)
    (hz : Tendsto E atTop (𝓝 0))
    (he : Tendsto (fun N => stepH a N * E N / sepB c N) atTop (𝓝 0)) :
    Tendsto (fun N => volume (badGrid d (Dx b u N) (stepH a N * E N) R)) atTop (𝓝 0) ∧
    Tendsto (fun N => volume (badGrid d (Dv a b u N) (E N) R)) atTop (𝓝 0) := by
  have ht := tendsto_grid_rate H.hbc (inv_pos.mpr hu) (inv_pos.mpr hu) he
  have h1 : Tendsto (fun N => stepH a N * E N / Dx b u N + E N / Dv a b u N) atTop (𝓝 0) := by
    refine ht.congr fun N => ?_
    simp only [stepH,Dx,Dv,div_eq_mul_inv,mul_comm]
  have hDx : ∀ᶠ N in atTop, 0 < Dx b u N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    unfold Dx; positivity
  have hDv : ∀ᶠ N in atTop, 0 < Dv a b u N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    unfold Dv; positivity
  have hhs : ∀ᶠ N in atTop, 0 ≤ stepH a N * E N := by
    filter_upwards [hE] with N hN
    unfold stepH; positivity
  have hX : Tendsto (fun N => stepH a N * E N) atTop (𝓝 0) := by
    simpa only [stepH,mul_zero] using (tendsto_nat_rpow_neg (neg_neg_of_pos H.ha)).mul hz
  constructor
  · apply volume_zero hR hDx hhs hX
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    · filter_upwards [hhs,hDx] with N hs hx using div_nonneg hs hx.le
    · filter_upwards [hE,hDv] with N hs hx using le_add_of_nonneg_right (div_nonneg hs hx.le)
  · apply volume_zero hR hDv hE hz
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    · filter_upwards [hE,hDv] with N hs hx using div_nonneg hs hx.le
    · filter_upwards [hhs,hDx] with N hs hx using le_add_of_nonneg_left (div_nonneg hs hx.le)

end KineticRiesz.Pro.Round
