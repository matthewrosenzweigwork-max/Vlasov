import Mathlib

/-!
# Comparison lemmas for the barrier argument (`cmp_barrier`, the corresponding source passage)

* `le_of_deriv_sub_le`: derivative-form one-sided comparison on `[a, b]`.
* `le_of_integral_sub_le`: integrated-form comparison: `h = f − F` continuous with
  `h(s) = h(0) + ∫₀ˢ k`, `k` only interval integrable, and `k ≤ L h` a.e. where `h > 0`;
  this is the form consumed when the `L^q` identity comes integrated in time with a bounded
  measurable integrand.
* `barrier_algebra`: the comparison algebra of the corresponding source passage at a time where `M_k` exceeds its barrier.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology

/-- **One-sided comparison, derivative form**: if `f(a) ≤ F(a)` and `f' − F' ≤ L(f − F)` wherever
`F < f`, then `f ≤ F` on `[a, b]`. -/
theorem le_of_deriv_sub_le {f F f' F' : ℝ → ℝ} {a b L : ℝ} (hf : ContinuousOn f (Icc a b))
    (hF : ContinuousOn F (Icc a b)) (hf' : ∀ s ∈ Ico a b, HasDerivWithinAt f (f' s) (Ici s) s)
    (hF' : ∀ s ∈ Ico a b, HasDerivWithinAt F (F' s) (Ici s) s) (h0 : f a ≤ F a)
    (hbd : ∀ s ∈ Ico a b, F s < f s → f' s - F' s ≤ L * (f s - F s)) :
    ∀ s ∈ Icc a b, f s ≤ F s := by
  intro s hs
  have key : ∀ ε : ℝ, 0 < ε → f s - F s ≤ ε * Real.exp ((|L| + 1) * (s - a)) := by
    intro ε hε
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => f x - F x)
      (hf.sub hF) (fun x hx => (hf' x hx).sub (hF' x hx))
      (by simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith)
      (B := fun x => ε * Real.exp ((|L| + 1) * (x - a)))
      (B' := fun x => ε * (Real.exp ((|L| + 1) * (x - a)) * (|L| + 1)))
      (by fun_prop) (fun x _ => ?_) (fun x hx hfx => ?_) hs
    · have h1 : HasDerivAt (fun x => (|L| + 1) * (x - a)) (|L| + 1) x := by
        simpa using ((hasDerivAt_id x).sub_const a).const_mul (|L| + 1)
      exact (h1.exp.const_mul ε).hasDerivWithinAt
    · have hpos : 0 < ε * Real.exp ((|L| + 1) * (x - a)) := by positivity
      have hlt : F x < f x := by linarith
      have h := hbd x hx hlt
      show f' x - F' x < ε * (Real.exp ((|L| + 1) * (x - a)) * (|L| + 1))
      rw [hfx] at h
      have : L * (ε * Real.exp ((|L| + 1) * (x - a))) <
          (|L| + 1) * (ε * Real.exp ((|L| + 1) * (x - a))) :=
        mul_lt_mul_of_pos_right (by linarith [le_abs_self L]) hpos
      nlinarith
  by_contra hcon
  push Not at hcon
  have hd : 0 < f s - F s := by linarith
  have := key ((f s - F s) / (2 * Real.exp ((|L| + 1) * (s - a)))) (by positivity)
  rw [div_mul_eq_mul_div, mul_div_mul_comm, div_self (Real.exp_pos _).ne', mul_one] at this
  linarith

open MeasureTheory in
/-- **One-sided comparison, integrated form** (the corresponding source passage): let `h = f − F` be continuous on `[0, t]`
with `h(s) = h(0) + ∫₀ˢ k` (`k` interval integrable, e.g. `k = qR − F'` with `R` only bounded
measurable), `h(0) ≤ 0`, and, for a.e. `r ∈ (0, t]` with `F(r) < f(r)`, `k(r) ≤ L h(r)`
Then `f ≤ F` on `[0, t]`. -/
theorem le_of_integral_sub_le {f F k : ℝ → ℝ} {t L : ℝ}
    (hf : ContinuousOn f (Icc 0 t)) (hF : ContinuousOn F (Icc 0 t))
    (hk : IntervalIntegrable k volume 0 t)
    (hrep : ∀ s ∈ Icc 0 t, f s - F s = f 0 - F 0 + ∫ r in (0 : ℝ)..s, k r)
    (h0 : f 0 ≤ F 0) (hbd : ∀ᵐ r, r ∈ Ioc 0 t → F r < f r → k r ≤ L * (f r - F r)) :
    ∀ s ∈ Icc 0 t, f s ≤ F s := by
  intro s hs
  by_contra hcon
  push Not at hcon
  have ht : 0 ≤ t := hs.1.trans hs.2
  set h : ℝ → ℝ := fun x => f x - F x with hh
  have hc : ContinuousOn h (Icc 0 t) := hf.sub hF
  have hs0 : 0 < h s := by simp only [hh]; linarith
  set S : Set ℝ := Icc 0 s ∩ h ⁻¹' Iic 0 with hS
  have hSc : IsClosed S :=
    (hc.mono (Icc_subset_Icc le_rfl hs.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hs.1⟩, by simp only [hh, mem_preimage, mem_Iic]; linarith⟩
  have hSb : BddAbove S := ⟨s, fun x hx => hx.1.2⟩
  set s1 := sSup S
  have hs1S : s1 ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
  have hs1s : s1 < s := by
    rcases hs1S.1.2.lt_or_eq with h1 | h1
    · exact h1
    · have := hs1S.2; rw [h1] at this; simp only [mem_preimage, mem_Iic] at this; linarith
  have hs10 : 0 ≤ s1 := hs1S.1.1
  have hpos : ∀ x ∈ Ioc s1 s, 0 < h x := by
    intro x hx
    by_contra hn; push Not at hn
    have : x ≤ s1 := le_csSup hSb ⟨⟨hs10.trans hx.1.le, hx.2⟩, hn⟩
    linarith [hx.1]
  -- continuous extension
  set H : ℝ → ℝ := fun x => h (projIcc 0 t ht x) with hH
  have hHc : Continuous H := hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x => (projIcc 0 t ht x).2
  have hHeq : ∀ x ∈ Icc 0 t, H x = h x := fun x hx => by
    simp only [hH, projIcc_of_mem ht hx]
  set u : ℝ → ℝ := fun x => ∫ r in s1..x, H r with hu
  have hud : ∀ x, HasDerivAt u (H x) x := fun x =>
    (hHc.integral_hasStrictDerivAt s1 x).hasDerivAt
  have hst : s ≤ t := hs.2
  have hkI : ∀ a b, a ∈ Icc 0 t → b ∈ Icc 0 t → IntervalIntegrable k volume a b := fun a b ha hb =>
    hk.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le ht]) (by rwa [uIcc_of_le ht]))
  have hclaim : ∀ x ∈ Icc s1 s, H x ≤ L * u x := by
    intro x hx
    have hx0 : x ∈ Icc 0 t := ⟨hs10.trans hx.1, hx.2.trans hst⟩
    have hs1t : s1 ∈ Icc 0 t := ⟨hs10, hs1s.le.trans hst⟩
    have e : h x = h s1 + ∫ r in s1..x, k r := by
      have a1 := hrep x hx0
      have a2 := hrep s1 hs1t
      have a3 := intervalIntegral.integral_interval_sub_left (hkI 0 x ⟨le_rfl, ht⟩ hx0)
        (hkI 0 s1 ⟨le_rfl, ht⟩ hs1t)
      simp only [hh] at a1 a2 ⊢
      linarith
    have hmono : ∫ r in s1..x, k r ≤ ∫ r in s1..x, L * H r := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      refine setIntegral_mono_ae_restrict (hkI s1 x hs1t hx0).1
        ((continuous_const.mul hHc).integrableOn_Ioc) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hbd] with r hr hrI
      have hr0 : r ∈ Icc 0 t := ⟨hs10.trans hrI.1.le, hrI.2.trans (hx.2.trans hst)⟩
      have hpr := hpos r ⟨hrI.1, hrI.2.trans hx.2⟩
      rw [hHeq r hr0]
      exact hr ⟨hs10.trans_lt hrI.1, hrI.2.trans (hx.2.trans hst)⟩ (by simp only [hh] at hpr; linarith)
    have hhs1 : h s1 ≤ 0 := hs1S.2
    rw [hHeq x hx0, e, show u x = ∫ r in s1..x, H r from rfl, ← intervalIntegral.integral_const_mul]
    linarith
  have hule := le_of_deriv_sub_le (f := u) (F := fun _ => 0) (f' := H) (F' := fun _ => 0)
    (a := s1) (b := s) (L := L) (fun x _ => (hud x).continuousAt.continuousWithinAt)
    continuousOn_const (fun x _ => (hud x).hasDerivWithinAt)
    (fun x _ => hasDerivWithinAt_const _ _ _) (by simp [hu])
    (fun x hx _ => by simpa using hclaim x (Ico_subset_Icc_self hx)) s ⟨hs1s.le, le_rfl⟩
  have hupos : 0 < u s := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hHc.intervalIntegrable _ _) (fun x hx => by
      rw [hHeq x ⟨hs10.trans hx.1.le, hx.2.le.trans hst⟩]
      exact hpos x ⟨hx.1, hx.2.le⟩) hs1s
  linarith

/-- The algebra of the comparison step (the corresponding source passage): at a time where the level-`k` norm exceeds
its barrier `Φ`, the right side of `eq:normineq` minus `Φ'` is at most `Ck(M_k − Φ)`. Here
`Y = B r` with `B` the level ratio of the barrier and `r` the ratio of the extra weights. -/
theorem barrier_algebra {Mk Mk1 Mk2 Φ Y YT C kk Q κ A1 NN D b Cs : ℝ}
    (hΦ : 0 < Φ) (hlt : Φ < Mk) (h1 : 0 ≤ Mk1) (h1b : Mk1 ≤ Φ * Y)
    (h2b : Mk2 ≤ Φ * Y ^ 2) (hY0 : 0 ≤ Y) (hYT : Y ≤ YT) (hC : 0 ≤ C) (hk : 0 ≤ kk)
    (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (hA : 0 ≤ A1) (hN : 0 ≤ NN) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hsmall : C * Q * κ ^ 2 * YT ^ 2 + C * κ * A1 * YT ≤ 1)
    (hCs : C * (YT + YT ^ 2) * D ≤ Cs * D) :
    C * kk * Mk + C * kk * Q * κ ^ 2 * Mk1 ^ 2 / Mk + C * kk * κ * A1 * Mk1 +
        C * NN * D * (κ * Mk2 + b * Mk1) -
      (Φ * (Cs * NN * (D * (κ + b))) + Φ * (kk * (C + 2))) ≤ C * kk * (Mk - Φ) := by
  have hMk : 0 < Mk := hΦ.trans hlt
  have hYT0 : 0 ≤ YT := hY0.trans hYT
  have hsq : Mk1 ^ 2 ≤ Φ ^ 2 * YT ^ 2 := by
    have := mul_le_mul_of_nonneg_left hYT hΦ.le
    nlinarith
  have t2 : C * kk * Q * κ ^ 2 * Mk1 ^ 2 / Mk ≤ kk * Φ * (C * Q * κ ^ 2 * YT ^ 2) := by
    rw [div_le_iff₀ hMk]
    have hc : 0 ≤ C * kk * Q * κ ^ 2 := by positivity
    have e1 : C * kk * Q * κ ^ 2 * Mk1 ^ 2 ≤ C * kk * Q * κ ^ 2 * (Φ ^ 2 * YT ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hc
    have e2 : C * kk * Q * κ ^ 2 * (Φ ^ 2 * YT ^ 2) ≤ kk * Φ * (C * Q * κ ^ 2 * YT ^ 2) * Mk := by
      have : C * kk * Q * κ ^ 2 * YT ^ 2 * Φ * Φ ≤ C * kk * Q * κ ^ 2 * YT ^ 2 * Φ * Mk :=
        mul_le_mul_of_nonneg_left hlt.le (by positivity)
      nlinarith
    linarith
  have t3 : C * kk * κ * A1 * Mk1 ≤ kk * Φ * (C * κ * A1 * YT) := by
    have : Mk1 ≤ Φ * YT := h1b.trans (mul_le_mul_of_nonneg_left hYT hΦ.le)
    have hc : 0 ≤ C * kk * κ * A1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have t23 : kk * Φ * (C * Q * κ ^ 2 * YT ^ 2) + kk * Φ * (C * κ * A1 * YT) ≤ kk * Φ := by
    rw [← mul_add]
    exact mul_le_of_le_one_right (by positivity) hsmall
  have t4 : C * NN * D * (κ * Mk2 + b * Mk1) ≤ Φ * (Cs * NN * (D * (κ + b))) := by
    have hY2 : Y ^ 2 ≤ YT ^ 2 := pow_le_pow_left₀ hY0 hYT 2
    have e1 : κ * Mk2 + b * Mk1 ≤ Φ * (κ + b) * (YT + YT ^ 2) := by
      have a1 : κ * Mk2 ≤ κ * (Φ * YT ^ 2) :=
        mul_le_mul_of_nonneg_left (h2b.trans (mul_le_mul_of_nonneg_left hY2 hΦ.le)) hκ
      have a2 : b * Mk1 ≤ b * (Φ * YT) :=
        mul_le_mul_of_nonneg_left (h1b.trans (mul_le_mul_of_nonneg_left hYT hΦ.le)) hb
      have : 0 ≤ κ * Φ * YT + b * Φ * YT ^ 2 := by positivity
      nlinarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ C * NN * D)
    have e3 : C * NN * D * (Φ * (κ + b) * (YT + YT ^ 2)) =
        NN * Φ * (κ + b) * (C * (YT + YT ^ 2) * D) := by ring
    have e4 := mul_le_mul_of_nonneg_left hCs (by positivity : 0 ≤ NN * Φ * (κ + b))
    nlinarith
  nlinarith [mul_nonneg hk hΦ.le]

end TerminalFieldCoulomb.Hierarchy
