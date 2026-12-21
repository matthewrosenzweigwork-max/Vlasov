module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.LaneH.Packet.Scalar
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false

public section

/-!
# lem:packet S-D1 `ysmall_support` (lane P, Sonnet 5.5)

Source: l.7341-7350 (eq:Ysmall, support part): from
`Y_u - ξ - u w = λ ∫_0^u (u-v) a(v) E_v(Y_v) dv` and `‖E_v‖ ≤ C M (1-v)^(-δ)`,
`|Y_u - ξ - u w| ≤ C λ M ∫_0^u (1-v) a(v) (1-v)^(-δ) dv ≤ C λ M/(s-δ)` (eq:integrability, staged
`Packet.integral_one_sub_rpow_le`), so the spatial support stays in a fixed ball.
Statement: Workers/H/notes/P12_P16_SPLIT.txt (c81ea916), S-D1.

* `ysmall_bound`: hypotheses `CkB 1 (M (1-v)^(-δ)) (E v)` on `[0,u*]` (`u* < 1`, `δ < s`) and the integral
  equation on `[0,u*]` (`a(v) = (1-v)^(s-2)`); conclusion `‖Y u - ξ - u w‖ ≤ |λ| M/(s-δ)` (constant `C = 1`).
* `ysmall_support`: `‖ξ‖ ≤ Rξ`, `‖w‖ ≤ Rw` give `‖Y u‖ ≤ Rξ + Rw + |λ| M/(s-δ)` (with `Rw = 1` this is the plan's
  `R0 + 1 + C λ M/(s-δ)`); `ysmall_support_phase`: initial phase in `closedBall 0 R0 ⊂ Phase d` gives
  `closedBall 0 (2 R0 + |λ| M/(s-δ))`.
* `IE_of_ode`, `ysmall_bound_of_ode`: the integral equation is DERIVED from the second-order system
  `Y'' = λ a(u) E_u(Y_u)`, `Y(0) = ξ`, `Y'(0) = w` (`derivWithin` on `Icc 0 u*`, `Y` of class `C²` there),
  so no hypothesis beyond the source's ODE is added.  `taylor_IE` is the Taylor formula with integral remainder.
`CkB k B f := ContDiff ℝ k f ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B` (amended section 0), written out.
No frozen statement; proof-internal helper for lem:packet.
-/

namespace KineticRiesz.Impl.LaneP.YSmallSupport

open MeasureTheory intervalIntegral Set KineticRiesz

variable {d : ℕ}

/-- Pointwise integrand bound: for `v ≤ u < 1` and `‖E‖ ≤ M (1-v)^(-δ)`,
`‖(u - v) • ((1-v)^(s-2) • E)‖ ≤ M (1-v)^(s-1-δ)`. -/
theorem integrand_le {s δ M u v : ℝ} (hvu : v ≤ u) (hu1 : u < 1)
    {F : Pos d} (hF : ‖F‖ ≤ M * (1 - v) ^ (-δ)) :
    ‖(u - v) • ((1 - v) ^ (s - 2) • F)‖ ≤ M * (1 - v) ^ (s - 1 - δ) := by
  have hpos : 0 < 1 - v := by linarith
  have hM : 0 ≤ M * (1 - v) ^ (-δ) := (norm_nonneg _).trans hF
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ u - v), abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have h1 : (u - v) * ((1 - v) ^ (s - 2) * ‖F‖) ≤ (1 - v) * ((1 - v) ^ (s - 2) * (M * (1 - v) ^ (-δ))) := by
    have h2 : 0 ≤ (1 - v) ^ (s - 2) := Real.rpow_nonneg hpos.le _
    gcongr
  refine h1.trans (le_of_eq ?_)
  have e : (1 - v) * (1 - v) ^ (s - 2) * (1 - v) ^ (-δ) = (1 - v) ^ (s - 1 - δ) := by
    have h3 : (1 - v) ^ (s - 1 - δ) = (1 - v) ^ (1 : ℝ) * (1 - v) ^ (s - 2) * (1 - v) ^ (-δ) := by
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
      congr 1
      ring
    rw [h3, Real.rpow_one]
  calc (1 - v) * ((1 - v) ^ (s - 2) * (M * (1 - v) ^ (-δ)))
      = M * ((1 - v) * (1 - v) ^ (s - 2) * (1 - v) ^ (-δ)) := by ring
    _ = M * (1 - v) ^ (s - 1 - δ) := by rw [e]

/-- **S-D1 core (`eq:Ysmall`, support part, l.7341-7350).**  Let `E_v` (`0 ≤ v ≤ u*`, `u* < 1`) satisfy
`CkB 1 (M (1-v)^(-δ)) (E_v)`, `δ < s`, and let `Y` satisfy the integral equation
`Y_u = ξ + u w + λ ∫_0^u (u-v) a(v) E_v(Y_v) dv`, `a(v) = (1-v)^(s-2)`, on `[0,u*]`.
Then `‖Y_u - ξ - u w‖ ≤ |λ| M/(s-δ)` for every `u ∈ [0,u*]` (the constant is `C = 1`). -/
theorem ysmall_bound {s δ lam M ustar : ℝ} (hδ : δ < s) (hustar : ustar < 1)
    (E : ℝ → Pos d → Pos d)
    (hE : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ 1 (E v) ∧
      ∀ j ≤ 1, ∀ y, ‖iteratedFDeriv ℝ j (E v) y‖ ≤ M * (1 - v) ^ (-δ))
    (Y : ℝ → Pos d) (ξ w : Pos d)
    (hY : ∀ u ∈ Icc (0 : ℝ) ustar,
      Y u = ξ + u • w + lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v))) :
    ∀ u ∈ Icc (0 : ℝ) ustar, ‖Y u - ξ - u • w‖ ≤ |lam| * M / (s - δ) := by
  intro u hu
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 hustar
  have hsδ : 0 < s - δ := by linarith
  have hM : 0 ≤ M := by
    have h0 := (hE 0 ⟨le_rfl, hu0.trans hu.2⟩).2 0 (by norm_num) 0
    rw [norm_iteratedFDeriv_zero] at h0
    have := (norm_nonneg _).trans h0
    simpa using this
  have hrepr : Y u - ξ - u • w = lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v)) := by
    rw [hY u hu]
    abel
  rw [hrepr, norm_smul, Real.norm_eq_abs]
  have hcont : ContinuousOn (fun v : ℝ => M * (1 - v) ^ (s - 1 - δ)) (uIcc 0 u) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) ?_)
    intro v hv
    left
    rw [uIcc_of_le hu0] at hv
    have : v ≤ u := hv.2
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le hu0
    (f := fun v => (u - v) • ((1 - v) ^ (s - 2) • E v (Y v)))
    (g := fun v => M * (1 - v) ^ (s - 1 - δ)) (μ := volume)
    (Filter.Eventually.of_forall (fun v hv => by
      have hv0 : 0 ≤ v := hv.1.le
      have hvu : v ≤ u := hv.2
      have hEv := (hE v ⟨hv0, hvu.trans hu.2⟩).2 0 (by norm_num) (Y v)
      rw [norm_iteratedFDeriv_zero] at hEv
      exact integrand_le hvu hu1 hEv))
    (hcont.intervalIntegrable)
  have hP1 := KineticRiesz.Impl.LaneH.Packet.integral_one_sub_rpow_le (s := s) (δ := δ) (u := u) hδ hu1.le
  have hmul : ∫ v in (0 : ℝ)..u, M * (1 - v) ^ (s - 1 - δ) =
      M * ∫ v in (0 : ℝ)..u, (1 - v) ^ (s - 1 - δ) := intervalIntegral.integral_const_mul _ _
  have hfin : ‖∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v))‖ ≤ M * (1 / (s - δ)) :=
    hint.trans (by rw [hmul]; exact mul_le_mul_of_nonneg_left hP1 hM)
  calc |lam| * ‖∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v))‖
      ≤ |lam| * (M * (1 / (s - δ))) := mul_le_mul_of_nonneg_left hfin (abs_nonneg _)
    _ = |lam| * M / (s - δ) := by ring

/-- S-D1, support form: if `‖ξ‖ ≤ Rξ` and `‖w‖ ≤ Rw` (initial position and velocity) then the position
stays in `closedBall 0 (Rξ + Rw + |λ| M/(s-δ))` for `u ∈ [0, u*]`. -/
theorem ysmall_support {s δ lam M ustar : ℝ} (hδ : δ < s) (hustar : ustar < 1)
    (E : ℝ → Pos d → Pos d)
    (hE : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ 1 (E v) ∧
      ∀ j ≤ 1, ∀ y, ‖iteratedFDeriv ℝ j (E v) y‖ ≤ M * (1 - v) ^ (-δ))
    (Y : ℝ → Pos d) (ξ w : Pos d) {Rξ Rw : ℝ} (hξ : ‖ξ‖ ≤ Rξ) (hw : ‖w‖ ≤ Rw)
    (hY : ∀ u ∈ Icc (0 : ℝ) ustar,
      Y u = ξ + u • w + lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v))) :
    ∀ u ∈ Icc (0 : ℝ) ustar, ‖Y u‖ ≤ Rξ + Rw + |lam| * M / (s - δ) := by
  intro u hu
  have hb := ysmall_bound hδ hustar E hE Y ξ w hY u hu
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := (hu.2.trans hustar.le)
  have h1 : ‖Y u‖ ≤ ‖Y u - ξ - u • w‖ + ‖ξ‖ + ‖u • w‖ := by
    calc ‖Y u‖ = ‖(Y u - ξ - u • w) + ξ + u • w‖ := by congr 1; abel
      _ ≤ ‖(Y u - ξ - u • w) + ξ‖ + ‖u • w‖ := norm_add_le _ _
      _ ≤ ‖Y u - ξ - u • w‖ + ‖ξ‖ + ‖u • w‖ := by gcongr; exact norm_add_le _ _
  have h2 : ‖u • w‖ ≤ Rw := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
    calc u * ‖w‖ ≤ 1 * ‖w‖ := by gcongr
      _ ≤ Rw := by rw [one_mul]; exact hw
  linarith

/-- Taylor formula with integral remainder on `[0, u*]` for a `C²` function (one-sided derivatives at the
endpoints, `derivWithin` on `Icc 0 u*`):
`Y t = Y 0 + t Y'(0) + ∫_0^t (t - v) Y''(v) dv`. -/
theorem taylor_IE {ustar : ℝ} {Y : ℝ → Pos d} (hust : 0 < ustar)
    (hY : ContDiffOn ℝ 2 Y (Icc (0 : ℝ) ustar)) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ustar) :
    Y t = Y 0 + t • derivWithin Y (Icc (0 : ℝ) ustar) 0 +
      ∫ v in (0 : ℝ)..t, (t - v) • derivWithin (derivWithin Y (Icc (0 : ℝ) ustar)) (Icc (0 : ℝ) ustar) v := by
  set S : Set ℝ := Icc (0 : ℝ) ustar with hSdef
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hust
  have h2 : ContDiffOn ℝ (1 + 1) Y S := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]; exact hY
  have h1 := ((contDiffOn_succ_iff_derivWithin hS).1 h2)
  have hYd : DifferentiableOn ℝ Y S := h1.1
  have hY1 : ContDiffOn ℝ 1 (derivWithin Y S) S := h1.2.2
  have hY'd : DifferentiableOn ℝ (derivWithin Y S) S := hY1.differentiableOn one_ne_zero
  have hY''c : ContinuousOn (derivWithin (derivWithin Y S) S) S :=
    hY1.continuousOn_derivWithin hS le_rfl
  have hsub : uIcc (0 : ℝ) t ⊆ S := by
    rw [uIcc_of_le ht0]; exact Icc_subset_Icc le_rfl ht
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (a := 0) (b := t) (u := fun x : ℝ => t - x) (u' := fun _ => (-1 : ℝ))
    (v := derivWithin Y S) (v' := derivWithin (derivWithin Y S) S)
    (fun x _ => ((hasDerivAt_id x).const_sub t).hasDerivWithinAt)
    (fun x hx => ((hY'd x (hsub hx)).hasDerivWithinAt).mono hsub)
    intervalIntegrable_const ((hY''c.mono hsub).intervalIntegrable)
  have hftc : ∫ x in (0 : ℝ)..t, derivWithin Y S x = Y t - Y 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 ?_ ?_ ?_
    · exact (hYd.continuousOn).mono (Icc_subset_Icc le_rfl ht)
    · intro x hx
      have hxS : x ∈ S := ⟨hx.1.le, hx.2.le.trans ht⟩
      exact ((hYd x hxS).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 ht))
    · exact (hY1.continuousOn.mono hsub).intervalIntegrable
  simp only [sub_self, zero_smul, sub_zero, neg_smul, one_smul, intervalIntegral.integral_neg] at hibp
  rw [hibp, hftc]
  abel

/-- The conformal system in second-order form on `[0,u*]`, as in l.7299-7322 / eq:conformal:
`Y'' = λ a(u) E_u(Y_u)` with `a(u) = (1-u)^(s-2)`, `Y(0) = ξ`, `Y'(0) = w` (derivatives within `Icc 0 u*`).
It implies the integral equation. -/
theorem IE_of_ode {s lam ustar : ℝ} (E : ℝ → Pos d → Pos d) (Y : ℝ → Pos d) (ξ w : Pos d)
    (hY : ContDiffOn ℝ 2 Y (Icc (0 : ℝ) ustar)) (h0 : Y 0 = ξ)
    (h0' : derivWithin Y (Icc (0 : ℝ) ustar) 0 = w)
    (hode : ∀ u ∈ Icc (0 : ℝ) ustar,
      derivWithin (derivWithin Y (Icc (0 : ℝ) ustar)) (Icc (0 : ℝ) ustar) u =
        lam • ((1 - u) ^ (s - 2) • E u (Y u))) :
    ∀ u ∈ Icc (0 : ℝ) ustar,
      Y u = ξ + u • w + lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v)) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with hu0 | hupos
  · subst hu0
    simp [h0]
  · have hust : 0 < ustar := hupos.trans_le hu.2
    have hT := taylor_IE hust hY hu.1 hu.2
    rw [hT, h0, h0']
    have hcongr : ∫ v in (0 : ℝ)..u, (u - v) • derivWithin (derivWithin Y (Icc (0 : ℝ) ustar))
          (Icc (0 : ℝ) ustar) v =
        ∫ v in (0 : ℝ)..u, lam • ((u - v) • ((1 - v) ^ (s - 2) • E v (Y v))) := by
      refine intervalIntegral.integral_congr (fun v hv => ?_)
      rw [uIcc_of_le hu.1] at hv
      have hvS : v ∈ Icc (0 : ℝ) ustar := ⟨hv.1, hv.2.trans hu.2⟩
      simp only [hode v hvS]
      exact smul_comm _ _ _
    rw [hcongr, intervalIntegral.integral_smul]

/-- **S-D1 from the ODE**: the same conclusion as `ysmall_bound`, starting from the second-order
conformal system on `[0,u*]` (`Y` of class `C²` on `[0,u*]`). -/
theorem ysmall_bound_of_ode {s δ lam M ustar : ℝ} (hδ : δ < s) (hustar : ustar < 1)
    (E : ℝ → Pos d → Pos d)
    (hE : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ 1 (E v) ∧
      ∀ j ≤ 1, ∀ y, ‖iteratedFDeriv ℝ j (E v) y‖ ≤ M * (1 - v) ^ (-δ))
    (Y : ℝ → Pos d) (ξ w : Pos d)
    (hY : ContDiffOn ℝ 2 Y (Icc (0 : ℝ) ustar)) (h0 : Y 0 = ξ)
    (h0' : derivWithin Y (Icc (0 : ℝ) ustar) 0 = w)
    (hode : ∀ u ∈ Icc (0 : ℝ) ustar,
      derivWithin (derivWithin Y (Icc (0 : ℝ) ustar)) (Icc (0 : ℝ) ustar) u =
        lam • ((1 - u) ^ (s - 2) • E u (Y u))) :
    ∀ u ∈ Icc (0 : ℝ) ustar, ‖Y u - ξ - u • w‖ ≤ |lam| * M / (s - δ) :=
  ysmall_bound hδ hustar E hE Y ξ w (IE_of_ode E Y ξ w hY h0 h0' hode)

/-- S-D1, support form on the phase space: if the initial phase `(ξ, w)` lies in `closedBall 0 R0`
of `Phase d = Pos d × Pos d` (sup norm), the position stays in
`closedBall 0 (2 R0 + |λ| M/(s-δ))`. -/
theorem ysmall_support_phase {s δ lam M ustar R0 : ℝ} (hδ : δ < s) (hustar : ustar < 1)
    (E : ℝ → Pos d → Pos d)
    (hE : ∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ 1 (E v) ∧
      ∀ j ≤ 1, ∀ y, ‖iteratedFDeriv ℝ j (E v) y‖ ≤ M * (1 - v) ^ (-δ))
    (Y : ℝ → Pos d) (p : Phase d) (hp : p ∈ Metric.closedBall (0 : Phase d) R0)
    (hY : ∀ u ∈ Icc (0 : ℝ) ustar,
      Y u = p.1 + u • p.2 + lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v))) :
    ∀ u ∈ Icc (0 : ℝ) ustar, Y u ∈ Metric.closedBall (0 : Pos d) (2 * R0 + |lam| * M / (s - δ)) := by
  intro u hu
  have hp' : ‖p‖ ≤ R0 := by simpa using hp
  have h1 : ‖p.1‖ ≤ R0 := (norm_fst_le p).trans hp'
  have h2 : ‖p.2‖ ≤ R0 := (norm_snd_le p).trans hp'
  have := ysmall_support hδ hustar E hE Y p.1 p.2 h1 h2 hY u hu
  rw [mem_closedBall_zero_iff]
  linarith

end KineticRiesz.Impl.LaneP.YSmallSupport
