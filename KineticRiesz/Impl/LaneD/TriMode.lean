module

public import KineticRiesz.Impl.LaneD.TriCompare
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# th:failure (i), node Fi7 part b: the mode equation has `a'(+∞) ≠ 0`

Author: worker-D. Reviewer: worker-B. Route PRD-49 (accepted), item 2.

Source: claim l.6081-6127. With `r'' = c r^{-s-1}`, `r(0) = 1`, `r'(0) = 0`, `c = 1 + 2^{-s-1}`, and
`a'' = -k r^{-s-2} a` (`k = 3(s+1)`), `a(0) = 1`, `a'(0) = 0`:
* `b = ((3s+2) r^{-s} - 2(s+1))/s` solves `b'' = -k_* r^{-s-2} b`, `k_* = (3s+2)c` (energy identity);
* `k < k_*` (convexity: `2^s ≤ 1 + s`);
* the Wronskian `W = a b' - a' b` has `W' = (k - k_*) r^{-s-2} a b`;
* `a` has the sign structure of the source (one sign change at most, after `b` changed sign);
* `mode_alpha`: `a'(t)` converges to some `α ≠ 0`.

The route (PRD-49) replaces the source's boundedness step by `W(T) → 0` (from `|a| ≤ C(1+t)` and
`b' = O(t^{-s-1})`) and runs the final contradiction through `J = W/(k-k_*) + b(t_a) a'/k`, whose
derivative is `r^{-s-2} a (b - b(t_a)) ≥ 0`.

All statements are in hypothesis form on `t ≥ 0`; the hypotheses are discharged for the reference
triple in `TriLinear` (lane D), never by another lane.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.FailTriple

open Set Filter Topology

/-! ### the reference gap `r` -/

theorem mode_mul_rpow {c t p : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (c * (1 + t)) ^ p = c ^ p * (1 + t) ^ p := Real.mul_rpow hc.le (by linarith)

/-- `c = 1 + 2^{-s-1}` -/
@[expose] def refC (s : ℝ) : ℝ := 1 + 2 ^ (-(s + 1))

theorem refC_pos (s : ℝ) : 0 < refC s := by unfold refC; positivity

theorem ref_facts {s c₀ : ℝ} (hs : 0 < s) (hc₀ : 0 < c₀) {r v V : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (V t) t)
    (hV : ∀ t, 0 ≤ t → V t = refC s * r t ^ (-(s + 1))) (hr0 : r 0 = 1) (hv0 : v 0 = 0)
    (hrl : ∀ t, 0 ≤ t → c₀ * (1 + t) ≤ r t) :
    ∀ t, 0 ≤ t → 1 ≤ r t ∧ 0 ≤ v t ∧ (0 < t → 0 < v t) ∧
      v t ^ 2 = 2 * refC s * (1 - r t ^ (-s)) / s := by
  have hrp : ∀ t, 0 ≤ t → 0 < r t := fun t ht =>
    lt_of_lt_of_le (mul_pos hc₀ (by linarith)) (hrl t ht)
  have hVp : ∀ t, 0 ≤ t → 0 < V t := fun t ht => by
    rw [hV t ht]; exact mul_pos (refC_pos s) (Real.rpow_pos_of_pos (hrp t ht) _)
  have hvmono : StrictMonoOn v (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun x _ => (hv x).continuousAt.continuousWithinAt)
      (fun x _ => (hv x).hasDerivWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; exact hVp x (le_of_lt hx))
  have hvnn : ∀ t, 0 ≤ t → 0 ≤ v t := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hv0]
    · rw [← hv0]; exact (hvmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) h).le
  have hrmono : MonotoneOn r (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hr x).continuousAt.continuousWithinAt)
      (fun x _ => (hr x).hasDerivWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; exact hvnn x (le_of_lt hx))
  set E : ℝ → ℝ := fun t => v t ^ 2 - 2 * refC s * (1 - r t ^ (-s)) / s with hEdef
  have hE : ∀ t, 0 ≤ t → HasDerivAt E 0 t := by
    intro t ht
    have h1 := (hv t).pow 2
    have h2 := (hr t).rpow_const (p := -s) (Or.inl (hrp t ht).ne')
    have h3 := h1.sub (((h2.const_sub 1).const_mul (2 * refC s)).div_const s)
    convert h3 using 1
    rw [hV t ht, show -s - 1 = -(s + 1) by ring]
    field_simp
    ring
  intro t ht
  refine ⟨?_, hvnn t ht, fun h => ?_, ?_⟩
  · rw [← hr0]; exact hrmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  · rw [← hv0]; exact hvmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) h
  · have := constant_of_has_deriv_right_zero (f := E) (a := 0) (b := t)
      (fun x hx => (hE x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hE x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simp only [hEdef, hr0, hv0, Real.one_rpow] at this
    norm_num at this
    linarith

/-! ### the comparison solution `b` -/

/-- `b = ((3s+2) r^{-s} - 2(s+1))/s` -/
@[expose] def modeB (s : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ := ((3 * s + 2) * r t ^ (-s) - 2 * (s + 1)) / s

/-- `b' = -(3s+2) r^{-s-1} r'` -/
@[expose] def modeB' (s : ℝ) (r v : ℝ → ℝ) (t : ℝ) : ℝ := -(3 * s + 2) * r t ^ (-(s + 1)) * v t

theorem hasDerivAt_modeB {s : ℝ} (hs : 0 < s) {r v : ℝ → ℝ} (hr : ∀ t, HasDerivAt r (v t) t)
    {t : ℝ} (hrt : 0 < r t) : HasDerivAt (modeB s r) (modeB' s r v t) t := by
  have h2 := (hr t).rpow_const (p := -s) (Or.inl hrt.ne')
  have h3 := ((h2.const_mul (3 * s + 2)).sub_const (2 * (s + 1))).div_const s
  show HasDerivAt (fun x => ((3 * s + 2) * r x ^ (-s) - 2 * (s + 1)) / s) _ t
  refine h3.congr_deriv ?_
  simp only [modeB']
  rw [show -s - 1 = -(s + 1) by ring]
  field_simp

theorem rpow_neg_succ {r x : ℝ} (hr : 0 < r) : r ^ (-(x + 1)) = r ^ (-x) * r⁻¹ := by
  rw [show -(x + 1) = -x + -1 by ring, Real.rpow_add hr, Real.rpow_neg_one]

theorem hasDerivAt_modeB' {s c₀ : ℝ} (hs : 0 < s) (hc₀ : 0 < c₀) {r v V : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (V t) t)
    (hV : ∀ t, 0 ≤ t → V t = refC s * r t ^ (-(s + 1))) (hr0 : r 0 = 1) (hv0 : v 0 = 0)
    (hrl : ∀ t, 0 ≤ t → c₀ * (1 + t) ≤ r t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (modeB' s r v)
      (-((3 * s + 2) * refC s) * r t ^ (-(s + 2)) * modeB s r t) t := by
  have hrt : 0 < r t := lt_of_lt_of_le (mul_pos hc₀ (by linarith)) (hrl t ht)
  obtain ⟨-, -, -, hE⟩ := ref_facts hs hc₀ hr hv hV hr0 hv0 hrl t ht
  have h2 := (hr t).rpow_const (p := -(s + 1)) (Or.inl hrt.ne')
  have h3 := (h2.const_mul (-(3 * s + 2))).mul (hv t)
  show HasDerivAt (fun x => -(3 * s + 2) * r x ^ (-(s + 1)) * v x) _ t
  refine h3.congr_deriv ?_
  rw [hV t ht, show -(s + 1) - 1 = -(s + 2) by ring]
  simp only [modeB]
  have e1 : r t ^ (-(s + 1)) = r t ^ (-s) * (r t)⁻¹ := rpow_neg_succ hrt
  have e2 : r t ^ (-(s + 2)) = r t ^ (-s) * (r t)⁻¹ * (r t)⁻¹ := by
    rw [show -(s + 2) = -(s + 1) + -1 by ring, Real.rpow_add hrt, Real.rpow_neg_one, e1]
  rw [e1, e2]
  linear_combination (norm := skip) ((3 * s + 2) * (s + 1) * r t ^ (-s) * (r t)⁻¹ * (r t)⁻¹) * hE
  field_simp
  ring

theorem modeB_bounds {s c₀ : ℝ} (hs : 0 < s) (hc₀ : 0 < c₀) {r v V : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (V t) t)
    (hV : ∀ t, 0 ≤ t → V t = refC s * r t ^ (-(s + 1))) (hr0 : r 0 = 1) (hv0 : v 0 = 0)
    (hrl : ∀ t, 0 ≤ t → c₀ * (1 + t) ≤ r t) :
    modeB s r 0 = 1 ∧ modeB' s r v 0 = 0 ∧ StrictAntiOn (modeB s r) (Ici 0) ∧
      (∀ t, 0 ≤ t → |modeB s r t| ≤ 1 + 2 * (s + 1) / s) ∧
      ∀ t, 0 ≤ t → |modeB' s r v t| ≤
        (3 * s + 2) * Real.sqrt (2 * refC s / s) * c₀ ^ (-(s + 1)) * (1 + t) ^ (-(s + 1)) := by
  have hF := ref_facts hs hc₀ hr hv hV hr0 hv0 hrl
  have hrp : ∀ t, 0 ≤ t → 0 < r t := fun t ht =>
    lt_of_lt_of_le (mul_pos hc₀ (by linarith)) (hrl t ht)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [modeB, hr0, Real.one_rpow]; field_simp; ring
  · simp [modeB', hv0]
  · refine strictAntiOn_of_hasDerivWithinAt_neg (f' := modeB' s r v) (convex_Ici 0)
      (fun x hx => (hasDerivAt_modeB hs hr (hrp x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ici] at hx
      exact (hasDerivAt_modeB hs hr (hrp x (le_of_lt hx))).hasDerivWithinAt
    · rw [interior_Ici] at hx
      have h1 := (hF x (le_of_lt hx)).2.2.1 hx
      have h2 := Real.rpow_pos_of_pos (hrp x (le_of_lt hx)) (-(s + 1))
      simp only [modeB']
      have : 0 < (3 * s + 2) * r x ^ (-(s + 1)) * v x := by positivity
      linarith
  · intro t ht
    have hR0 : 0 ≤ r t ^ (-s) := Real.rpow_nonneg (hrp t ht).le _
    have hR1 : r t ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hF t ht).1 (by linarith)
    simp only [modeB]
    rw [abs_le]
    have e : (1 + 2 * (s + 1) / s) * s = s + 2 * (s + 1) := by field_simp
    have h3 : 0 ≤ (3 * s + 2) * r t ^ (-s) := by positivity
    have h4 : (3 * s + 2) * r t ^ (-s) ≤ 3 * s + 2 :=
      mul_le_of_le_one_right (by positivity) hR1
    constructor
    · rw [le_div_iff₀ hs, neg_mul, e]; linarith
    · rw [div_le_iff₀ hs, e]; linarith
  · intro t ht
    obtain ⟨h1, h2, -, hE⟩ := hF t ht
    have hv2 : v t ≤ Real.sqrt (2 * refC s / s) := by
      rw [Real.le_sqrt h2 (by have := refC_pos s; positivity)]
      rw [hE]
      have : 0 ≤ r t ^ (-s) := Real.rpow_nonneg (hrp t ht).le _
      have hc := refC_pos s
      rw [div_le_div_iff_of_pos_right hs]
      nlinarith
    have hR : r t ^ (-(s + 1)) ≤ c₀ ^ (-(s + 1)) * (1 + t) ^ (-(s + 1)) := by
      rw [← mode_mul_rpow hc₀ ht]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (by linarith)) (hrl t ht) (by linarith)
    have hR0 : 0 ≤ r t ^ (-(s + 1)) := Real.rpow_nonneg (hrp t ht).le _
    simp only [modeB']
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 3 * s + 2),
      abs_of_nonneg hR0, abs_of_nonneg h2]
    calc (3 * s + 2) * r t ^ (-(s + 1)) * v t
        ≤ (3 * s + 2) * (c₀ ^ (-(s + 1)) * (1 + t) ^ (-(s + 1))) *
            Real.sqrt (2 * refC s / s) := by gcongr
      _ = _ := by ring

/-! ### the mode `a` -/

theorem mode_bound {s c₀ : ℝ} (hs : 0 < s) (hc₀ : 0 < c₀) {r a w A : ℝ → ℝ}
    (hrl : ∀ t, 0 ≤ t → c₀ * (1 + t) ≤ r t)
    (ha : ∀ t, HasDerivAt a (w t) t) (hw : ∀ t, HasDerivAt w (A t) t)
    (hA : ∀ t, 0 ≤ t → A t = -(3 * (s + 1)) * r t ^ (-(s + 2)) * a t) (ha0 : a 0 = 1)
    (hw0 : w 0 = 0) :
    (∀ t, 0 ≤ t → |a t| ≤ (1 + t) * Real.exp (3 * (s + 1) * c₀ ^ (-(s + 2)) / s)) ∧
      ∃ α, Tendsto w atTop (𝓝 α) := by
  have hf : ∀ t, 0 ≤ t → ‖A t‖ ≤ 3 * (s + 1) * c₀ ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) * ‖a t‖ +
      0 * (1 + t) ^ (-(s + 1)) := by
    intro t ht
    have hR : r t ^ (-(s + 2)) ≤ c₀ ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) := by
      rw [← mode_mul_rpow hc₀ ht]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (by linarith)) (hrl t ht) (by linarith)
    have hR0 : 0 ≤ r t ^ (-(s + 2)) :=
      Real.rpow_nonneg ((mul_pos hc₀ (by linarith)).le.trans (hrl t ht)) _
    rw [hA t ht, zero_mul, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by linarith : (0 : ℝ) < 3 * (s + 1)), abs_of_nonneg hR0]
    have h3 : (0 : ℝ) ≤ 3 * (s + 1) := by linarith
    calc 3 * (s + 1) * r t ^ (-(s + 2)) * |a t|
        ≤ 3 * (s + 1) * (c₀ ^ (-(s + 2)) * (1 + t) ^ (-(s + 2))) * |a t| := by gcongr
      _ = _ := by ring
  have hb := cmp_bound (E := ℝ) hs (by positivity) le_rfl ha hw hf
  obtain ⟨α, hα, -⟩ := cmp_tendsto (E := ℝ) hs (by positivity) le_rfl ha hw hf
  refine ⟨fun t ht => ?_, α, hα⟩
  have := (hb t ht).2
  simpa [ha0, hw0] using this

theorem modeK_lt {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : 3 * (s + 1) < (3 * s + 2) * refC s := by
  have hP := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hs.le hs1.le
  norm_num at hP
  have hP0 : 0 < (2 : ℝ) ^ s := by positivity
  have e : refC s = 1 + ((2 : ℝ) ^ s * 2)⁻¹ := by
    simp only [refC]
    rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
  rw [e]
  have h1 : 1 < (3 * s + 2) * ((2 : ℝ) ^ s * 2)⁻¹ := by
    rw [← div_eq_mul_inv, one_lt_div (by positivity)]; linarith
  nlinarith

/-- the Wronskian `W = a b' - a' b` -/
@[expose] def modeW (s : ℝ) (r v a w : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t * modeB' s r v t - w t * modeB s r t

theorem hasDerivAt_modeW {s c₀ : ℝ} (hs : 0 < s) (hc₀ : 0 < c₀) {r v V a w A : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (V t) t)
    (hV : ∀ t, 0 ≤ t → V t = refC s * r t ^ (-(s + 1))) (hr0 : r 0 = 1) (hv0 : v 0 = 0)
    (hrl : ∀ t, 0 ≤ t → c₀ * (1 + t) ≤ r t)
    (ha : ∀ t, HasDerivAt a (w t) t) (hw : ∀ t, HasDerivAt w (A t) t)
    (hA : ∀ t, 0 ≤ t → A t = -(3 * (s + 1)) * r t ^ (-(s + 2)) * a t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (modeW s r v a w)
      ((3 * (s + 1) - (3 * s + 2) * refC s) * r t ^ (-(s + 2)) * a t * modeB s r t) t := by
  have hrt : 0 < r t := lt_of_lt_of_le (mul_pos hc₀ (by linarith)) (hrl t ht)
  have h1 := (ha t).mul (hasDerivAt_modeB' hs hc₀ hr hv hV hr0 hv0 hrl ht)
  have h2 := (hw t).mul (hasDerivAt_modeB hs hr hrt)
  show HasDerivAt (fun t => a t * modeB' s r v t - w t * modeB s r t) _ t
  refine (h1.sub h2).congr_deriv ?_
  rw [hA t ht]; ring

theorem mode_first_zero {a w : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (w t) t) (ha0 : a 0 = 1)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (hat0 : a t0 ≤ 0) :
    ∃ ta, 0 < ta ∧ a ta = 0 ∧ (∀ t, 0 ≤ t → t < ta → 0 < a t) ∧ w ta ≤ 0 := by
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  set S := Ici (0 : ℝ) ∩ {t | a t ≤ 0} with hS
  have hScl : IsClosed S := isClosed_Ici.inter (isClosed_le hac continuous_const)
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hta : sInf S ∈ S := hScl.csInf_mem ⟨t0, ht0, hat0⟩ hbdd
  set ta := sInf S
  have hbefore : ∀ t, 0 ≤ t → t < ta → 0 < a t := by
    intro t ht htt
    by_contra! h
    exact absurd (csInf_le hbdd ⟨ht, h⟩) (not_le.2 htt)
  have hta0 : 0 < ta := by
    rcases hta.1.eq_or_lt with h | h
    · have h2 : a ta ≤ 0 := hta.2
      rw [← h, ha0] at h2; norm_num at h2
    · exact h
  have hata : a ta = 0 := by
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hta0.le hac.continuousOn
      (show (0 : ℝ) ∈ Icc (a ta) (a 0) from ⟨hta.2, by rw [ha0]; norm_num⟩)
    have hzS : z ∈ S := ⟨hz.1, le_of_eq hz0⟩
    have : z = ta := le_antisymm hz.2 (csInf_le hbdd hzS)
    rw [← this, hz0]
  refine ⟨ta, hta0, hata, hbefore, ?_⟩
  have hsl : Tendsto (slope a ta) (𝓝[<] ta) (𝓝 (w ta)) :=
    (hasDerivAt_iff_tendsto_slope.1 (ha ta)).mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_lt (mem_Iio.1 hx))
  refine le_of_tendsto hsl ?_
  filter_upwards [Ioo_mem_nhdsLT hta0] with x hx
  rw [slope_def_field, hata, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hbefore x hx.1.le hx.2).le (by linarith [hx.2])

/-- PRD-49: `a'(+∞) ≠ 0` -/
theorem mode_alpha {s c₀ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hc₀ : 0 < c₀) {r v V a w A : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (V t) t)
    (hV : ∀ t, 0 ≤ t → V t = refC s * r t ^ (-(s + 1))) (hr0 : r 0 = 1) (hv0 : v 0 = 0)
    (hrl : ∀ t, 0 ≤ t → c₀ * (1 + t) ≤ r t)
    (ha : ∀ t, HasDerivAt a (w t) t) (hw : ∀ t, HasDerivAt w (A t) t)
    (hA : ∀ t, 0 ≤ t → A t = -(3 * (s + 1)) * r t ^ (-(s + 2)) * a t) (ha0 : a 0 = 1)
    (hw0 : w 0 = 0) :
    ∃ α : ℝ, α ≠ 0 ∧ Tendsto w atTop (𝓝 α) := by
  obtain ⟨hbd, α, hα⟩ := mode_bound hs hc₀ hrl ha hw hA ha0 hw0
  refine ⟨α, fun hα0 => ?_, hα⟩
  rw [hα0] at hα
  have hrp : ∀ t, 0 ≤ t → 0 < r t := fun t ht =>
    lt_of_lt_of_le (mul_pos hc₀ (by linarith)) (hrl t ht)
  have hρ : ∀ t, 0 ≤ t → 0 < r t ^ (-(s + 2)) := fun t ht => Real.rpow_pos_of_pos (hrp t ht) _
  have hk := modeK_lt hs hs1
  set k := 3 * (s + 1) with hkdef
  set ks := (3 * s + 2) * refC s with hksdef
  have hk0 : 0 < k := by rw [hkdef]; linarith
  obtain ⟨hb0, hb'0, hbanti, hbB, hb'B⟩ := modeB_bounds hs hc₀ hr hv hV hr0 hv0 hrl
  set b := modeB s r with hbdef
  set W := modeW s r v a w with hWdef
  have hW : ∀ t, 0 ≤ t → HasDerivAt W ((k - ks) * r t ^ (-(s + 2)) * a t * b t) t := fun t ht =>
    hasDerivAt_modeW hs hc₀ hr hv hV hr0 hv0 hrl ha hw hA ht
  have hW0 : W 0 = 0 := by simp [hWdef, modeW, ha0, hw0, hb'0]
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  by_cases hpos : ∀ t, 0 ≤ t → 0 < a t
  · -- no zero: `a' (T) ≤ a'(1) < 0`
    have hwanti : StrictAntiOn w (Ici 0) :=
      strictAntiOn_of_hasDerivWithinAt_neg (f' := A) (convex_Ici 0)
        (fun x _ => (hw x).continuousAt.continuousWithinAt) (fun x _ => (hw x).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          rw [hA x (le_of_lt hx)]
          have := mul_pos (mul_pos hk0 (hρ x (le_of_lt hx))) (hpos x (le_of_lt hx))
          linarith)
    have h1 : w 1 < 0 := by
      rw [← hw0]; exact hwanti (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
    have h2 : (0 : ℝ) ≤ w 1 := le_of_tendsto hα (eventually_atTop.2 ⟨1, fun t ht =>
      hwanti.antitoneOn (mem_Ici.2 zero_le_one) (mem_Ici.2 (zero_le_one.trans ht)) ht⟩)
    linarith
  simp only [not_forall, not_lt] at hpos
  obtain ⟨t0, ht0, hat0⟩ := hpos
  obtain ⟨ta, hta0, hata, hbefore, hwta⟩ := mode_first_zero ha ha0 ht0 hat0
  have hbd' : ∀ t, 0 ≤ t → HasDerivAt b (modeB' s r v t) t := fun t ht =>
    hasDerivAt_modeB hs hr (hrp t ht)
  -- `b(t_a) < 0`
  have hbta : b ta < 0 := by
    by_contra! hb
    have hWanti : StrictAntiOn W (Icc 0 ta) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 ta)
        (fun x hx => (hW x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Icc] at hx; exact (hW x hx.1.le).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          have hbx : b ta < b x := hbanti (mem_Ici.2 hx.1.le) (mem_Ici.2 hta0.le) hx.2
          have := mul_pos (mul_pos (hρ x hx.1.le) (hbefore x hx.1.le hx.2)) (by linarith : 0 < b x)
          have hkk : k - ks < 0 := by linarith
          have e : (k - ks) * r x ^ (-(s + 2)) * a x * b x =
              (k - ks) * (r x ^ (-(s + 2)) * a x * b x) := by ring
          rw [e]; exact mul_neg_of_neg_of_pos hkk this)
    have h1 : W ta < W 0 := hWanti ⟨le_rfl, hta0.le⟩ ⟨hta0.le, le_rfl⟩ hta0
    have h2 : W ta = -(w ta * b ta) := by
      simp only [hWdef, modeW, hata, zero_mul, zero_sub, hbdef]
    rw [hW0, h2] at h1
    have := mul_nonpos_of_nonpos_of_nonneg hwta hb
    linarith
  have hbneg : ∀ t, ta ≤ t → b t < 0 := fun t ht =>
    lt_of_le_of_lt (hbanti.antitoneOn (mem_Ici.2 hta0.le) (mem_Ici.2 (hta0.le.trans ht)) ht) hbta
  -- `a ≤ 0` on `[t_a, ∞)`
  have hanp : ∀ t, ta ≤ t → a t ≤ 0 := by
    -- `-a W / b` is nondecreasing, so `a W ≥ 0`
    have hG : ∀ t, ta ≤ t → HasDerivAt (fun t => -(a t * W t) / b t)
        ((W t ^ 2 + (ks - k) * r t ^ (-(s + 2)) * a t ^ 2 * b t ^ 2) / b t ^ 2) t := by
      intro t ht
      have htt : 0 ≤ t := hta0.le.trans ht
      have h := (((ha t).mul (hW t htt)).neg).div (hbd' t htt) (hbneg t ht).ne
      refine h.congr_deriv ?_
      have hbn : b t ≠ 0 := (hbneg t ht).ne
      simp only [hWdef, modeW, hbdef, Pi.neg_apply, Pi.mul_apply] at hbn ⊢
      field_simp
      ring
    have hGmono : MonotoneOn (fun t => -(a t * W t) / b t) (Ici ta) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ta)
        (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Ici] at hx; exact (hG x (le_of_lt hx)).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          have := hρ x (hta0.le.trans (le_of_lt hx))
          have hkk : 0 ≤ ks - k := by linarith
          positivity)
    have haW : ∀ t, ta ≤ t → 0 ≤ a t * W t := by
      intro t ht
      have h1 := hGmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      simp only [hata, zero_mul, neg_zero, zero_div] at h1
      have hb := hbneg t ht
      have hbn : b t ≠ 0 := hb.ne
      have e : a t * W t = -(a t * W t) / b t * (-b t) := by field_simp
      rw [e]; exact mul_nonneg h1 (by linarith)
    have hW2 : MonotoneOn (fun t => W t ^ 2) (Ici ta) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ta)
        (fun x hx => ((hW x (hta0.le.trans hx)).pow 2).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          exact ((hW x (hta0.le.trans (le_of_lt hx))).pow 2).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          have hx' := le_of_lt hx
          have h1 := haW x hx'
          have h2 := hρ x (hta0.le.trans hx')
          have h3 := hbneg x hx'
          have hkk : 0 ≤ ks - k := by linarith
          have e : ((2 : ℕ) : ℝ) * W x ^ (2 - 1) * ((k - ks) * r x ^ (-(s + 2)) * a x * b x) =
              2 * (ks - k) * r x ^ (-(s + 2)) * (-b x) * (a x * W x) := by ring
          rw [e]
          have : 0 ≤ -b x := by linarith
          positivity)
    have hWta : W ta = -(w ta * b ta) := by
      simp only [hWdef, modeW, hata, zero_mul, zero_sub, hbdef]
    by_cases hWz : W ta = 0
    · -- zero data at `t_a`: `a ≡ 0` afterwards
      have hwz : w ta = 0 := by
        rw [hWta, neg_eq_zero] at hWz
        exact (mul_eq_zero.1 hWz).resolve_right hbta.ne
      have hcb := cmp_bound (E := ℝ) (L := 3 * (s + 1) * c₀ ^ (-(s + 2))) (β := 0) hs
        (by positivity) le_rfl (p := fun t => a (t + ta)) (q := fun t => w (t + ta))
        (f := fun t => A (t + ta)) (fun t => (ha (t + ta)).comp_add_const t ta)
        (fun t => (hw (t + ta)).comp_add_const t ta)
        (fun t ht => by
          have htt : 0 ≤ t + ta := by linarith
          have hR : r (t + ta) ^ (-(s + 2)) ≤ c₀ ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) := by
            rw [← mode_mul_rpow hc₀ ht]
            exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (by linarith))
              ((mul_le_mul_of_nonneg_left (by linarith) hc₀.le).trans (hrl _ htt)) (by linarith)
          have hR0 := (hρ _ htt).le
          rw [hA _ htt, zero_mul, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 3 * (s + 1)), abs_of_nonneg hR0]
          calc 3 * (s + 1) * r (t + ta) ^ (-(s + 2)) * |a (t + ta)|
              ≤ 3 * (s + 1) * (c₀ ^ (-(s + 2)) * (1 + t) ^ (-(s + 2))) * |a (t + ta)| := by
                gcongr
            _ = _ := by ring)
      intro t ht
      have := (hcb (t - ta) (by linarith)).2
      simp only [sub_add_cancel, zero_add, hata, hwz, norm_zero, zero_div, add_zero, zero_mul,
        mul_zero] at this
      have := norm_le_zero_iff.1 this
      rw [this]
    · have hWneg : W ta < 0 := by
        rw [hWta]
        have := mul_nonneg_of_nonpos_of_nonpos hwta hbta.le
        rcases (neg_nonpos.2 this).lt_or_eq with h | h
        · exact h
        · exact absurd (hWta.trans h) hWz
      intro t ht
      have hWt : W t < 0 := by
        by_contra! hc
        have hcont : ContinuousOn W (Icc ta t) := fun x hx =>
          (hW x (hta0.le.trans hx.1)).continuousAt.continuousWithinAt
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc ht hcont ⟨hWneg.le, hc⟩
        have h1 := hW2 (mem_Ici.2 le_rfl) (mem_Ici.2 hz.1) hz.1
        simp only [hz0] at h1
        have : 0 < W ta ^ 2 := by positivity
        linarith
      by_contra! hc
      have := haW t ht
      have := mul_neg_of_pos_of_neg hc hWt
      linarith
  -- the functional `J`
  set J : ℝ → ℝ := fun t => W t / (k - ks) + b ta * w t / k with hJ
  have hkks : k - ks ≠ 0 := by linarith
  have hJd : ∀ t, 0 ≤ t → HasDerivAt J (r t ^ (-(s + 2)) * a t * (b t - b ta)) t := by
    intro t ht
    have h := ((hW t ht).div_const (k - ks)).add (((hw t).const_mul (b ta)).div_const k)
    refine h.congr_deriv ?_
    rw [hA t ht]
    field_simp
    ring
  have hJ'nn : ∀ t, 0 ≤ t → 0 ≤ r t ^ (-(s + 2)) * a t * (b t - b ta) := by
    intro t ht
    rcases lt_or_ge t ta with h | h
    · have hb := hbanti.antitoneOn (mem_Ici.2 ht) (mem_Ici.2 hta0.le) h.le
      have := hbefore t ht h
      have := hρ t ht
      have : 0 ≤ b t - b ta := by linarith
      positivity
    · have hb := hbanti.antitoneOn (mem_Ici.2 hta0.le) (mem_Ici.2 ht) h
      have h1 := hanp t h
      have h2 := (hρ t ht).le
      have e : r t ^ (-(s + 2)) * a t * (b t - b ta) =
          r t ^ (-(s + 2)) * ((-a t) * (b ta - b t)) := by ring
      rw [e]
      have : 0 ≤ -a t := by linarith
      have : 0 ≤ b ta - b t := by linarith
      positivity
  have hJ0 : J 0 = 0 := by simp [hJ, hW0, hw0]
  have hJmono : MonotoneOn J (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hJd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; exact (hJd x (le_of_lt hx)).hasDerivWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; exact hJ'nn x (le_of_lt hx))
  have hJpos : 0 < J ta := by
    have hsm : StrictMonoOn J (Icc 0 ta) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ta)
        (fun x hx => (hJd x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Icc] at hx; exact (hJd x hx.1.le).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          have hb : b ta < b x := hbanti (mem_Ici.2 hx.1.le) (mem_Ici.2 hta0.le) hx.2
          have := hbefore x hx.1.le hx.2
          have := hρ x hx.1.le
          have : 0 < b x - b ta := by linarith
          positivity)
    have := hsm ⟨le_rfl, hta0.le⟩ ⟨hta0.le, le_rfl⟩ hta0
    rwa [hJ0] at this
  -- `J → 0` when `α = 0`
  have hab' : Tendsto (fun t => a t * modeB' s r v t) atTop (𝓝 0) := by
    set C := Real.exp (3 * (s + 1) * c₀ ^ (-(s + 2)) / s) *
      ((3 * s + 2) * Real.sqrt (2 * refC s / s) * c₀ ^ (-(s + 1)))
    have hg : Tendsto (fun t : ℝ => C * (1 + t) ^ (-s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (1 + t) ^ (-s)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      simpa using h1.const_mul C
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨0, fun t ht => ?_⟩) hg
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hbd t ht
    have h2 := hb'B t ht
    have hp : (1 + t) * (1 + t) ^ (-(s + 1)) = (1 + t) ^ (-s) := by
      rw [mul_comm, ← Real.rpow_add_one (by linarith : (1 + t) ≠ 0)]; congr 1; ring
    calc |a t| * |modeB' s r v t|
        ≤ ((1 + t) * Real.exp (3 * (s + 1) * c₀ ^ (-(s + 2)) / s)) *
          ((3 * s + 2) * Real.sqrt (2 * refC s / s) * c₀ ^ (-(s + 1)) * (1 + t) ^ (-(s + 1))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = C * ((1 + t) * (1 + t) ^ (-(s + 1))) := by ring
      _ = C * (1 + t) ^ (-s) := by rw [hp]
  have hwb : Tendsto (fun t => w t * b t) atTop (𝓝 0) := by
    have hg : Tendsto (fun t => ‖w t‖ * (1 + 2 * (s + 1) / s)) atTop (𝓝 0) := by
      simpa using (hα.norm.mul_const (1 + 2 * (s + 1) / s))
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨0, fun t ht => ?_⟩) hg
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hbB t ht) (norm_nonneg _)
  have hWlim : Tendsto W atTop (𝓝 0) := by
    have h := hab'.sub hwb
    rw [sub_zero] at h
    exact h
  have hJlim : Tendsto J atTop (𝓝 0) := by
    simpa [hJ] using (hWlim.div_const (k - ks)).add ((hα.const_mul (b ta)).div_const k)
  have := ge_of_tendsto hJlim (eventually_atTop.2 ⟨ta, fun t ht =>
    hJmono (mem_Ici.2 hta0.le) (mem_Ici.2 (hta0.le.trans ht)) ht⟩)
  linarith

end KineticRiesz.Impl.LaneD.FailTriple
