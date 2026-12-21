module
public import KineticRiesz.Frozen.Shared.EqRange
public import Mathlib.Topology.Order.Basic
/-! Manuscript lines 3593–3608. The common small perturbation is chosen
before taking the particle-number limit. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Set Topology
namespace KineticRiesz.Pro.Tagged

structure TaggedPowers (d : ℕ) (s α β ε p γ : ℝ) : Prop where
  hs : 1+s ≤ α
  hα : α < ((d : ℝ)+1)/2
  hβ : 0 < β
  hβ' : β < (d : ℝ)+1 - 2*α
  hβ1 : β < 1
  hε : 0 < ε
  hp : 4/3 < p
  hp' : p < 2
  hpd : α*p < d
  hγ : 0 < γ
  hscale : ∀ c ∈ Icc (0:ℝ) ((1+ε)/(2*(d-α))),
    -(1:ℝ)/2 ≤ -γ ∧
    -(1:ℝ)/2 - c * (d-α-1) ≤ -γ ∧
    -(1:ℝ)/2 - c * (d-2*α-1/100) ≤ -γ ∧
    2/p - 3/2 - c * (((d:ℝ)-1)/p - α + β*(1+1/p)) ≤ -γ

theorem endpoint_pos {d : ℕ} {s : ℝ} (hr : EqRange d s) :
    let α := max (1+s) ((d:ℝ)/2)
    let e := α - (d:ℝ)/2
    e < 1/2 ∧ 0 < (d:ℝ)/2 - 3*e - 1/100 ∧ 0 < 1 + (d:ℝ)/2 - 6*e + 2*e^2/d := by
  dsimp
  have h22 : (4.69:ℝ) < Real.sqrt 22 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 22 by norm_num), Real.sqrt_nonneg 22]
  rcases hr with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hd,h⟩
  · have hm : max (1+s) ((2:ℝ)/2) ≤ 1.31 := max_le (by linarith) (by norm_num)
    push_cast; refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (max (1+s) ((2:ℝ)/2)-2/2)]
  · have hm : max (1+s) ((3:ℝ)/2) ≤ 1.902 := max_le (by linarith) (by norm_num)
    push_cast; refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (max (1+s) ((3:ℝ)/2)-3/2)]
  · have hm : max (1+s) ((4:ℝ)/2) ≤ 2.455 := max_le (by linarith) (by norm_num)
    push_cast; refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (max (1+s) ((4:ℝ)/2)-4/2)]
  · have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
    have hm : max (1+s) ((d:ℝ)/2) < ((d:ℝ)+1)/2 := max_lt (by linarith) (by linarith)
    have hq : (0:ℝ) ≤ 2*(max (1+s) ((d:ℝ)/2)-d/2)^2/d := by positivity
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem affine_upper {A B C γ c : ℝ} (h0 : A ≤ -γ) (h1 : A - C*B ≤ -γ)
    (hc : c ∈ Icc 0 C) : A - c*B ≤ -γ := by
  rcases le_total 0 B with h | h
  · linarith [mul_nonneg hc.1 h]
  · linarith [mul_le_mul_of_nonpos_right hc.2 h]

theorem choose_tagged_powers {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hr : EqRange d s) :
    ∃ α β ε p γ : ℝ, TaggedPowers d s α β ε p γ := by
  let α := max (1+s) ((d:ℝ)/2)
  let ρ := (d:ℝ)-α
  let b := (d:ℝ) + 1 - 2*α
  let t := α/d
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  obtain ⟨he,hweak,hend⟩ := endpoint_pos hr
  have hα : α < ((d:ℝ)+1)/2 := by unfold α; linarith
  have hα' : (d:ℝ)/2 ≤ α := le_max_right _ _
  have hρ : 1/2 < ρ := by unfold ρ; linarith
  have hρ' : 0 < 2*ρ := by linarith
  have hb : 0 < b := by unfold b; linarith
  have ht : 1/2 ≤ t := by unfold t; rw [le_div_iff₀ hd0]; linarith
  have ht' : t < 3/4 := by unfold t; rw [div_lt_iff₀ hd0]; linarith
  let C (u : ℝ) := (1+u)/(2*ρ)
  let B (u : ℝ) := ((d:ℝ)-1)*(t+u)-α + (b-u)*(1+(t+u))
  have htr : 2*ρ*(3/2-2*t) + B 0 > 0 := by
    have heq : 2*ρ*(3/2-2*t) + B 0 =
        1 + (d:ℝ)/2 - 6*(α-d/2) + 2*(α-d/2)^2 / d := by
      unfold B ρ b t; field_simp; ring
    rw [heq]; exact hend
  have he1 : 0 < 1/2 + C 0*(ρ-1) := by
    unfold C; rw [div_mul_eq_mul_div, ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hρ']; linarith
  have he2 : 0 < 3/2-2*(t+0) + C 0*B 0 := by
    unfold C; rw [div_mul_eq_mul_div, ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hρ']; linarith
  have he3 : 0 < 1/2 + C 0*(d-2*α-1/100) := by
    unfold C; rw [div_mul_eq_mul_div, ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hρ']
    change 0 < (d:ℝ)/2 - 3*(α-d/2) - 1/100 at hweak
    unfold ρ; linarith
  have h3 : ContinuousAt (fun u => 1/2 + C u*(d-2*α-1/100)) 0 := by unfold C; fun_prop
  have h1 : ContinuousAt (fun u => 1/2 + C u*(ρ-1)) 0 := by unfold C; fun_prop
  have h2 : ContinuousAt (fun u => 3/2-2*(t+u) + C u*B u) 0 := by unfold C B; fun_prop
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 b ∧ u < 3/4-t ∧
      0 < 1/2 + C u*(ρ-1) ∧ 0 < 1/2 + C u*(d-2*α-1/100) ∧ 0 < 3/2-2*(t+u) + C u*B u := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (show 0 < 3/4-t by linarith)).filter_mono nhdsWithin_le_nhds,
      (h1.eventually (eventually_gt_nhds he1)).filter_mono nhdsWithin_le_nhds,
      (h3.eventually (eventually_gt_nhds he3)).filter_mono nhdsWithin_le_nhds,
      (h2.eventually (eventually_gt_nhds he2)).filter_mono nhdsWithin_le_nhds]
      with u hu hub hut h1u h3u h2u
    exact ⟨⟨hu,hub⟩,hut,h1u,h3u,h2u⟩
  obtain ⟨u,⟨hu0,hub⟩,hut,h1u,h3u,h2u⟩ := hu.exists
  let p := 1/(t+u)
  have htu : 0 < t+u := by linarith
  have ht2 : 0 < 3/2-2*(t+u) := by linarith
  let γ := min (min (1/2) (1/2 + C u*(ρ-1))) (min (3/2-2*(t+u)) (min (3/2-2*(t+u) + C u*B u) (1/2 + C u*(d-2*α-1/100))))
  have hγ : 0 < γ := lt_min (lt_min (by norm_num) h1u) (lt_min ht2 (lt_min h2u h3u))
  have hγ1 : γ ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hγ2 : γ ≤ 1/2 + C u*(ρ-1) := (min_le_left _ _).trans (min_le_right _ _)
  have hγ3 : γ ≤ 3/2-2*(t+u) := (min_le_right _ _).trans (min_le_left _ _)
  have hγ4 : γ ≤ 3/2-2*(t+u) + C u*B u := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ5 : γ ≤ 1/2 + C u*(d-2*α-1/100) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨α,b-u,u,p,γ,le_max_left _ _,hα,sub_pos.mpr hub,?_,?_,hu0,?_,?_,?_,hγ,?_⟩
  · exact sub_lt_self b hu0
  · unfold b; linarith
  · unfold p; rw [lt_div_iff₀ htu]; linarith
  · unfold p; rw [div_lt_iff₀ htu]; linarith
  · unfold p; rw [← mul_div_assoc,div_lt_iff₀ htu]
    linarith [mul_pos hd0 hu0, show (d:ℝ)*t = α by unfold t; field_simp]
  · intro c hc
    change c ∈ Icc 0 (C u) at hc
    refine ⟨by linarith, affine_upper (by linarith) ?_ hc, affine_upper (by linarith) ?_ hc, affine_upper ?_ ?_ hc⟩
    · change -(1:ℝ)/2 - C u*(ρ-1) ≤ -γ; linarith
    · linarith
    · rw [show 2/p = 2*(t+u) by unfold p; field_simp]; linarith
    · rw [show 2/p = 2*(t+u) by unfold p; field_simp,
        show ((d:ℝ)-1)/p = (d-1)*(t+u) by unfold p; field_simp,
        show 1/p = t+u by unfold p; field_simp]
      unfold B at hγ4; linarith

#print axioms choose_tagged_powers
end KineticRiesz.Pro.Tagged
