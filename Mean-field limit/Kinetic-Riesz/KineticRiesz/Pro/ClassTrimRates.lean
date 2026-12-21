module
public import KineticRiesz.Pro.ClassFixed
public import KineticRiesz.Impl.LaneA.ThClassFbGrowth
public import KineticRiesz.Impl.LaneA.ThClassFbAsym

/-! Rates for trimmed product representatives and the total number of vertices. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassFbAsym KineticRiesz.Impl.LaneA.ThClassFbGrowth
attribute [local instance] phaseHaar configHaar
variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c θ β η lam : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}


def trimScale (n : ℕ) := ((n:ℝ)⁻¹)^2
def jitScale (n : ℕ) (θ : ℝ) := Real.exp (-(n:ℝ)^θ) / 2

theorem trim_limit (hb : BumpWith q hq c h μ) (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop) :
    Tendsto (fun N => massKept μ (trimScale (nG N))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun N => trimScale (nG N)) atTop (𝓝 0) := by
    simpa only [trimScale,Function.comp_def,zero_pow (show 2 ≠ 0 by norm_num)] using
      (tendsto_inv_atTop_zero.comp hn).pow 2
  have h1 : Tendsto (fun N => 1 - 2*trimScale (nG N)*volume.real (tsupport μ)) atTop (𝓝 1) := by
    simpa only [mul_zero,zero_mul,sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ((h0.const_mul 2).mul_const (volume.real (tsupport μ)))
  have he := hn.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [he] with N hN using (mass_bounds hb (u := trimScale (nG N)) (by unfold trimScale; positivity)).1
  · filter_upwards [he] with N hN using (mass_bounds hb (u := trimScale (nG N)) (by unfold trimScale; positivity)).2.le

theorem trim_power (hb : BumpWith q hq c h μ) (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop) :
    ∀ᶠ N in atTop, 1/2 ≤ massKept μ (trimScale (nG N)) ^ nG N := by
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hn.eventually_ge_atTop (4 * volume.real (tsupport μ)),
    (trim_limit hb hn).eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with N hN hv hm
  let M := massKept μ (trimScale (nG N))
  have h0 : 0 < M := hm
  have h1 := one_add_mul_le_pow (a := M-1) (by linarith) (nG N)
  rw [show 1 + (M-1) = M by ring] at h1
  refine le_trans ?_ h1
  have hl : 1 - 2*trimScale (nG N)*volume.real (tsupport μ) ≤ M :=
    (mass_bounds hb (by unfold trimScale; positivity)).1
  have hsmall : (nG N:ℝ) * (2*trimScale (nG N)*volume.real (tsupport μ)) ≤ 1/2 := by
    unfold trimScale
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_left hl hN.le]

theorem trim_margin (hb : BumpWith q hq c h μ) (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hθ : 0 < θ) : ∀ᶠ N in atTop, ∀ z v, ‖v‖ ≤ 2*jitScale (nG N) θ →
    |μ z - μ (z+v)| ≤ trimScale (nG N)/2 := by
  obtain ⟨K,hK⟩ := (bump_contDiff hb (n := 1)).lipschitzWith_of_hasCompactSupport
    (bump_hasCompactSupport hb) one_ne_zero
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hn.eventually (ev_mul_rpow_le_exp hθ one_pos (2*K) 2)] with N hN hExp
  intro z v hv
  have h := hK.dist_le_mul z (z+v)
  rw [Real.dist_eq,dist_self_add_right] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hv K.coe_nonneg).trans ?_)
  rw [one_mul,Real.rpow_two] at hExp
  rw [jitScale,trimScale,Real.exp_neg]
  field_simp
  linarith

theorem vertex_bound (hG : IsGridFamily q β η lam nG m side) (hβ : 0 < β)
    (hlam : 0 < lam) (hl : lam ≤ β/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ (nG N:ℝ)^B := by
  have hn := tendsto_nG hG hβ hlam
  obtain ⟨C,hev⟩ := hG.2
  refine ⟨1+(β+1)*q,by positivity,?_⟩
  filter_upwards [hev,side_bounds_ev hG,hn.eventually_ge_atTop 1,
    hn.eventually (ev_rpow_le (show β < β+1 by linarith) (2+3*|C|))] with N hN hm hn1 hpow
  obtain ⟨_, hsum, spec, exc, _, _, _, hord, hsp, hex⟩ := hN
  have hn0 : 0 < (nG N:ℝ) := zero_lt_one.trans_le hn1
  have hside (i) (l) : (side N i l : ℝ) ≤ (nG N:ℝ)^(β+1) := by
    refine (side_le_of_clause spec exc hord hsp hex i l).trans (le_trans ?_ hpow)
    have hs := (sqrt_le_two_rpow_half hn0 hm.2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1
        (show β/2 ≤ β by linarith)) (by norm_num))
    have h' := Real.rpow_le_rpow_of_exponent_le hn1 (show lam ≤ β by linarith)
    linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg C),mul_le_mul_of_nonneg_left h' (abs_nonneg C),hm.2]
  have hc := congrArg (Nat.cast (R := ℝ)) hsum
  push_cast at hc
  rw [← hc,Real.rpow_add hn0,Real.rpow_one,Real.rpow_mul_natCast hn0.le]
  calc
    _ ≤ ∑ _i : Fin (nG N), ∏ _l : Fin q, (nG N:ℝ)^(β+1) := by
      refine Finset.sum_le_sum fun i _ => Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
      exact fun l _ => hside i l
    _ = _ := by simp [nsmul_eq_mul]

end KineticRiesz.Pro.Class
