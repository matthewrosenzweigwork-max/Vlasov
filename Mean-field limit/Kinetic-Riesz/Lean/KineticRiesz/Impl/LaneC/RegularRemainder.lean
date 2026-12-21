module

public import KineticRiesz.Impl.LaneC.RegularPositive
public import Mathlib.Analysis.MeanInequalitiesPow

/-! A single pointwise estimate for the log and all power remainders:
0 ≤ T(r) ≤ δ^θ r^(-s-2θ) / (2θ). Choose θ before choosing δ. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Radial
open Real Filter Topology

variable {s δ r θ : ℝ}

def val (s r : ℝ) : ℝ := if s = 0 then -Real.log r else r ^ (-s) / s

def reg (s δ r : ℝ) : ℝ :=
  if s = 0 then (1/2) * (-Real.log (r^2+δ)) else s⁻¹ * ((r^2+δ)^(-(s/2)))

def gap (s δ r : ℝ) : ℝ := if r = 0 then 0 else val s r - reg s δ r

def scale (θ δ : ℝ) : ℝ := δ ^ θ / (2*θ)

theorem log_one_small (hθ : 0 < θ) (ht : θ ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1+u) ≤ u ^ θ / θ := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+u) ^ θ by positivity)
  rw [Real.log_rpow (by positivity)] at h
  have h' := Real.rpow_add_le_add_rpow zero_le_one hu hθ.le ht
  rw [Real.one_rpow] at h'
  rw [le_div_iff₀ hθ]
  linarith

theorem gap_log (hs : 0 ≤ s) (hδ : 0 < δ) (hr : 0 < r) :
    0 ≤ gap s δ r ∧ gap s δ r ≤ r ^ (-s) * Real.log (1 + δ/r^2) / 2 := by
  let u := 1 + δ/r^2
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hu0 := zero_lt_one.trans_le hu
  have he : r ^ 2 + δ = r ^ 2 * u := by
    unfold u; field_simp
  unfold gap val reg
  rw [ite_eq_right hr.ne',he]
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [ite_eq_left rfl,ite_eq_left rfl,Real.log_mul (by positivity) hu0.ne',Real.log_pow,
      neg_zero,Real.rpow_zero]
    rw [one_mul,Nat.cast_ofNat]
    change _ ∧ _ ≤ Real.log u / 2
    constructor <;> linarith [Real.log_nonneg hu]
  · rw [ite_eq_right h.ne',ite_eq_right h.ne',Real.mul_rpow (sq_nonneg _) hu0.le,
      ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat,
      show (2 : ℝ) * (-(s/2)) = -s by ring]
    have hL := Real.rpow_le_one_of_one_le_of_nonpos hu (show -(s/2) ≤ 0 by linarith)
    have hR : 1 - u^(-(s/2)) ≤ s * Real.log u / 2 := by
      rw [Real.rpow_def_of_pos hu0]
      linarith [Real.add_one_le_exp (Real.log u * -(s/2))]
    have hr' : 0 ≤ r^(-s) := by positivity
    constructor
    · rw [sub_nonneg, div_eq_inv_mul (r ^ (-s)) s]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr' hL) (by positivity)
    · change _ ≤ r^(-s) * Real.log u / 2
      have H := mul_le_mul_of_nonneg_left hR hr'
      field_simp
      linarith

theorem gap_rate (hs : 0 ≤ s) (hδ : 0 < δ) (hθ : 0 < θ) (ht : θ ≤ 1) (hr : 0 ≤ r) :
    0 ≤ gap s δ r ∧ gap s δ r ≤ scale θ δ * r ^ (-(s+2*θ)) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [gap,ite_eq_left rfl]
    exact ⟨le_rfl, by unfold scale; positivity⟩
  obtain ⟨ha,hb⟩ := gap_log hs hδ h
  refine ⟨ha,hb.trans ?_⟩
  calc
    _ ≤ r ^ (-s) * ((δ/r^2) ^ θ / θ) / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_one_small hθ ht (by positivity)) (by positivity))
        (by positivity)
    _ = _ := by
      rw [Real.div_rpow hδ.le (sq_nonneg _), ← Real.rpow_natCast_mul h.le,
        Nat.cast_ofNat,show -(s+2*θ) = -s - 2*θ by ring,Real.rpow_sub h]
      unfold scale
      ring

theorem gap_rate_square (hs : 0 ≤ s) (hδ : 0 < δ) (hθ : 0 < θ)
    (ht : θ ≤ 1) (hr : 0 ≤ r) :
    gap s δ r ^ 2 ≤ scale θ δ ^ 2 * r ^ (-(2*s + 4*θ)) := by
  obtain ⟨ha,hb⟩ := gap_rate hs hδ hθ ht hr
  refine (pow_le_pow_left₀ ha hb 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hr, Nat.cast_ofNat,
    show -(s+2*θ)*2 = -(2*s+4*θ) by ring]

theorem choose_scale {C ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ scale θ δ ^ 2 * C ≤ ε ^ 2 := by
  have h : Tendsto (fun δ : ℝ => scale θ δ ^ 2 * C) (𝓝[>] 0) (𝓝 0) := by
    have hp := (Real.continuous_rpow_const hθ.le).continuousAt (x := (0 : ℝ))
    have ht : Tendsto (fun δ : ℝ => δ ^ θ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hθ.ne'] using
        hp.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [scale] using ((ht.div_const (2*θ)).pow 2).mul_const C
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ'⟩ := (hpos.and (h.eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  exact ⟨δ,hδ,hδ'.le⟩

end KineticRiesz.Impl.LaneC.Radial
