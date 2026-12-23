module
public import KineticRiesz.Ext.KRTraj.Compare
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z v a : ℝ → E} {s c ℓ T D : ℝ}

theorem vel_tail {V : E} (hs : 0 < s) (hc : 0 ≤ c) (hl : 0 < ℓ) (ht : 0 ≤ T)
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (a t) t)
    (ha : ContinuousOn a (Ici 0))
    (hacc : ∀ t, 0 ≤ t → ‖a t‖ ≤ c * ℓ^s * (ℓ+t)^(-s-1))
    (hvV : Tendsto v atTop (𝓝 V)) :
    ‖v T - V‖ ≤ (c/s) * (ℓ / (ℓ+T))^s := by
  let r (y : ℝ) := -(c/s * ℓ^s) * (ℓ+y)^(-s)
  let q (y : ℝ) := c * ℓ^s * (ℓ+y)^(-s-1)
  rw [norm_sub_rev, Real.div_rpow hl.le (by positivity), div_eq_mul_inv (ℓ^s), ← Real.rpow_neg (by positivity)]
  refine le_of_tendsto (hvV.sub_const (v T) |>.norm) ?_
  filter_upwards [eventually_ge_atTop T] with u hu
  have h : ‖v u - v T‖ ≤ r u - r T := by
    refine majorant (a := a) (q := q) hu (fun y hy => hv y (ht.trans hy.1)) ?_
      (ha.mono (fun t h => ht.trans h.1)) ?_ (fun y hy => hacc y (ht.trans hy.1))
    · intro y hy
      have hr := ((hasDerivAt_id' y).const_add ℓ).rpow_const
        (p := -s) (Or.inl (by linarith [hy.1]))
      refine (hr.const_mul (-(c/s * ℓ^s))).congr_deriv ?_
      unfold q
      field_simp
      <;> ring
    · exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_id' _)).rpow_const
        (fun t hy => Or.inl (by change ℓ + t ≠ 0; linarith [hy.1])))
  refine h.trans ?_
  have hr : r u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
    (Real.rpow_nonneg (by linarith) _)
  unfold r at *
  linarith

def loss (s h ℓ : ℝ) := (ℓ/h)^min (s/2) (1/2 : ℝ)

variable {h : ℝ}

theorem loss_bounds (hs : 0 < s) (hl : 0 < ℓ) (hh : 0 < h) (hlh : ℓ ≤ h) :
    ℓ ≤ h * loss s h ℓ ∧ 0 < loss s h ℓ ∧ loss s h ℓ ≤ 1 ∧
    (ℓ / (h * loss s h ℓ))^s ≤ loss s h ℓ := by
  set x := ℓ/h
  let α : ℝ := min (s/2) (1/2)
  have ha : 0 ≤ α := by unfold α; positivity
  have hs1 : α ≤ s/2 := min_le_left _ _
  have hs2 : α ≤ 1/2 := min_le_right _ _
  have hx1 : x ≤ 1 := (div_le_one hh).mpr hlh
  have hx : 0 < x := div_pos hl hh
  have hE : 0 < x^α := Real.rpow_pos_of_pos hx _
  refine ⟨?_, hE, Real.rpow_le_one hx.le hx1 ha, ?_⟩
  · rw [mul_comm, ← div_le_iff₀ hh]
    change x ≤ x^α
    simpa using Real.rpow_le_rpow_of_exponent_ge hx hx1 (show α ≤ (1:ℝ) by linarith)
  · rw [← div_div, show (ℓ/h)/(loss s h ℓ) = x^(1-α) by
      rw [Real.rpow_sub hx,Real.rpow_one]; rfl, ← Real.rpow_mul hx.le]
    apply Real.rpow_le_rpow_of_exponent_ge hx hx1
    change α ≤ _
    nlinarith

theorem velocity_small (hs : 0 < s) (hl : 0 < ℓ) (hh : 0 < h) (hlh : ℓ ≤ h)
    (ht : h * loss s h ℓ ≤ T) : (ℓ / (ℓ+T))^s ≤ loss s h ℓ := by
  obtain ⟨-,hE,-,he⟩ := loss_bounds hs hl hh hlh
  refine le_trans ?_ he
  have hT := (mul_pos hh hE).trans_le ht
  gcongr
  linarith

theorem pos_tail {V : E} (hs : 0 < s) (hc : 0 ≤ c) (hl : 0 < ℓ) (hh : 0 < h) (hlh : ℓ ≤ h)
    (ht : 0 ≤ T) (ht' : T ≤ 2*h)
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (v t) t)
    (hv : ∀ t, 0 ≤ t → ‖v t - V‖ ≤ c * (ℓ/(ℓ+t))^s) :
    ‖z T - T • V‖ ≤ ‖z 0‖ + 3 * c * h * loss s h ℓ := by
  let X (u : ℝ) := z u - u • V
  let Y (u : ℝ) := v u - V
  have hX (u : ℝ) (hu : 0 ≤ u) : HasDerivAt X (Y u) u := by
    exact ((hz u hu).sub ((hasDerivAt_id' u).smul_const V)).congr_deriv (by simp [Y])
  let M := h * loss s h ℓ
  let u := min T M
  have hM : 0 ≤ M := mul_nonneg hh.le (loss_bounds hs hl hh hlh).2.1.le
  have hu : 0 ≤ u := le_min ht hM
  have ht1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := u)
    (f' := Y) (C := c)
    (fun t ht => (hX t ht.1).hasDerivWithinAt)
    (fun t ht => (hv t ht.1).trans (mul_le_of_le_one_right hc
      (Real.rpow_le_one (div_nonneg hl.le (by linarith [ht.1]))
        ((div_le_one (by linarith [ht.1] : 0 < ℓ+t)).mpr (by linarith [ht.1])) hs.le))) u ⟨hu,le_rfl⟩
  have ht2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := u) (b := T)
    (f' := Y) (C := c * loss s h ℓ)
    (fun t ht => (hX t (hu.trans ht.1)).hasDerivWithinAt)
    (fun t ht => (hv t (hu.trans ht.1)).trans (mul_le_mul_of_nonneg_left
      (velocity_small hs hl hh hlh ((min_le_iff.mp ht.1).resolve_left (not_le.mpr ht.2))) hc))
    T ⟨min_le_left _ _,le_rfl⟩
  have h0 : X 0 = z 0 := by simp [X]
  change ‖X T‖ ≤ _
  have h1 := mul_le_mul_of_nonneg_left (show u ≤ M from min_le_right _ _) hc
  unfold M at h1
  rw [h0] at ht1
  linarith [norm_le_norm_sub_add (X u) (z 0),norm_le_norm_sub_add (X T) (X u),
    mul_le_mul_of_nonneg_left (show T-u ≤ 2*h by linarith)
      (mul_nonneg hc (loss_bounds hs hl hh hlh).2.1.le)]

