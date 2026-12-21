module

public import KineticRiesz.Impl.LaneH.Packet.Scalar
public import KineticRiesz.Impl.LaneN.Packet.DirichletGreen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # lem:packet S-C3 (`b_star_absorption`), part 1: the sup quotients and the Green-kernel estimate
Author: Lane Y (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: Q.
Plan: Workers/H/notes/P12_P16_SPLIT.txt (S-C3; Amendments 1-8). Source: l.7387-7426 (Step 1).
This file holds the definitions of the source's `b_k^* = sup_{u<τ} g_k(u)/(τ-u)` and the scalar engine of the absorption:
* `gapQuotSet τ g`, `bStar τ g`: the set `{g u/(τ-u) | 0 ≤ u < τ}` and its supremum (the source's `b^*`);
* `le_bStar_mul`, `bStar_le`: the two sup facts used (a quotient is at most the sup; the sup is at most any bound);
* `weight_integral_le`: `∫_0^τ a(v)(1-v)^(-δ) c (τ-v) dv ≤ c/(s-δ)` for `a(v) = (1-v)^(s-2)`
  (source l.7414-7416, via the staged P1 `integral_one_sub_rpow_le`);
* `kernel_norm_le`: `‖∫_0^τ G_τ(u,v) a(v) Φ(v) dv‖ ≤ (τ-u) ∫_0^τ a(v) ‖Φ‖-bound dv` (staged P4 `green_le` through
  `greenKernel_le`, `G_τ ≤ τ-u`).
No frozen statement; no hypothesis beyond those of the lemmas. -/

set_option autoImplicit false

public section

open Set MeasureTheory intervalIntegral

namespace KineticRiesz.Impl.LaneY.Packet

open KineticRiesz.Impl.LaneN.Packet (greenKernel greenKernel_nonneg greenKernel_le)

/-- The quotients `g u / (τ - u)` over `0 ≤ u < τ` (source l.7409: `b_k^* = sup_{u<τ} |D^k Z_u| / (τ-u)`). -/
@[expose] def gapQuotSet (τ : ℝ) (g : ℝ → ℝ) : Set ℝ := (fun u => g u / (τ - u)) '' Ico 0 τ

/-- `b^* = sup_{0 ≤ u < τ} g u / (τ - u)` (finiteness is a separate conjunct `BddAbove (gapQuotSet τ g)`). -/
@[expose] noncomputable def bStar (τ : ℝ) (g : ℝ → ℝ) : ℝ := sSup (gapQuotSet τ g)

/-- Every quotient is at most the sup, in multiplied-out form; at `u = τ` the hypothesis `g τ ≤ 0` is used. -/
theorem le_bStar_mul {τ : ℝ} {g : ℝ → ℝ} (hbdd : BddAbove (gapQuotSet τ g)) (hgτ : g τ ≤ 0)
    {v : ℝ} (hv : v ∈ Icc 0 τ) : g v ≤ bStar τ g * (τ - v) := by
  rcases hv.2.lt_or_eq with hlt | heq
  · have h : g v / (τ - v) ≤ bStar τ g := le_csSup hbdd ⟨v, ⟨hv.1, hlt⟩, rfl⟩
    rwa [div_le_iff₀ (by linarith)] at h
  · subst heq
    simpa using hgτ

/-- A quotient bound for all `u ∈ [0,τ)` bounds the sup. -/
theorem bStar_le {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ} {B : ℝ}
    (h : ∀ u ∈ Ico 0 τ, g u / (τ - u) ≤ B) : bStar τ g ≤ B :=
  csSup_le ⟨_, ⟨0, ⟨le_rfl, hτ⟩, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

/-- The sup of nonnegative quotients is nonnegative. -/
theorem bStar_nonneg {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ} (hbdd : BddAbove (gapQuotSet τ g))
    (hg : ∀ u ∈ Ico 0 τ, 0 ≤ g u) : 0 ≤ bStar τ g :=
  (div_nonneg (hg 0 ⟨le_rfl, hτ⟩) (by linarith)).trans
    (le_csSup hbdd ⟨0, ⟨le_rfl, hτ⟩, rfl⟩)

theorem rpow_continuousOn_one_sub {τ : ℝ} (hτ1 : τ < 1) (e : ℝ) :
    ContinuousOn (fun v : ℝ => (1 - v) ^ e) (Icc 0 τ) :=
  ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    (fun v hv => Or.inl (by linarith [hv.2]))

/-- Source l.7414-7416: `∫_0^τ (τ-v) a(v) (1-v)^(-δ) dv ≤ 1/(s-δ)` for `a(v) = (1-v)^(s-2)` (here with a constant `c`). -/
theorem weight_integral_le {τ s δ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hδ : δ < s) {c : ℝ} (hc : 0 ≤ c) :
    ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * (c * (τ - v))) ≤ c / (s - δ) := by
  have hf : IntervalIntegrable (fun v : ℝ => (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * (c * (τ - v))))
      volume 0 τ :=
    ((rpow_continuousOn_one_sub hτ1 _).mul ((rpow_continuousOn_one_sub hτ1 _).mul
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))).intervalIntegrable_of_Icc hτ.le
  have hg : IntervalIntegrable (fun v : ℝ => c * (1 - v) ^ (s - 1 - δ)) volume 0 τ :=
    (continuousOn_const.mul (rpow_continuousOn_one_sub hτ1 _)).intervalIntegrable_of_Icc hτ.le
  have h1 : ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * (c * (τ - v))) ≤
      ∫ v in (0 : ℝ)..τ, c * (1 - v) ^ (s - 1 - δ) := by
    refine intervalIntegral.integral_mono_on hτ.le hf hg fun v hv => ?_
    have hpos : 0 < 1 - v := by linarith [hv.2]
    have e1 : (1 - v) ^ (s - 2) * (1 - v) ^ (-δ) = (1 - v) ^ (s - 2 - δ) := by
      rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
    have e2 : (1 - v) ^ (s - 1 - δ) = (1 - v) ^ (s - 2 - δ) * (1 - v) := by
      conv_lhs => rw [show s - 1 - δ = (s - 2 - δ) + 1 by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hp : 0 ≤ (1 - v) ^ (s - 2 - δ) := Real.rpow_nonneg hpos.le _
    calc (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * (c * (τ - v)))
        = c * (τ - v) * ((1 - v) ^ (s - 2) * (1 - v) ^ (-δ)) := by ring
      _ = c * (τ - v) * (1 - v) ^ (s - 2 - δ) := by rw [e1]
      _ ≤ c * (1 - v) * (1 - v) ^ (s - 2 - δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hv.2]) hc) hp
      _ = c * (1 - v) ^ (s - 1 - δ) := by rw [e2]; ring
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  calc c * ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 1 - δ) ≤ c * (1 / (s - δ)) :=
        mul_le_mul_of_nonneg_left (KineticRiesz.Impl.LaneH.Packet.integral_one_sub_rpow_le hδ hτ1.le) hc
    _ = c / (s - δ) := by ring

/-- Green-kernel estimate (source l.7399-7416): if `‖Φ v‖ ≤ P (1-v)^(-δ) w(v)` on `[0,τ]` with `w` continuous, then
`‖∫_0^τ G_τ(u,v) a(v) Φ(v) dv‖ ≤ P (τ-u) ∫_0^τ a(v) (1-v)^(-δ) w(v) dv` for `a(v) = (1-v)^(s-2)`, using `G_τ ≤ τ - u`. -/
theorem kernel_norm_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {τ s δ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) {Φ : ℝ → W} {w : ℝ → ℝ} {P : ℝ} (hw : ContinuousOn w (Icc 0 τ))
    (hΦ : ∀ v ∈ Icc (0 : ℝ) τ, ‖Φ v‖ ≤ P * ((1 - v) ^ (-δ) * w v)) {u : ℝ} (hu : u ∈ Icc 0 τ) :
    ‖∫ v in (0 : ℝ)..τ, (greenKernel τ u v * (1 - v) ^ (s - 2)) • Φ v‖ ≤
      P * ((τ - u) * ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)) := by
  have hg : ContinuousOn (fun v : ℝ => P * ((τ - u) * ((1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))))
      (Icc 0 τ) :=
    continuousOn_const.mul (continuousOn_const.mul ((rpow_continuousOn_one_sub hτ1 _).mul
      ((rpow_continuousOn_one_sub hτ1 _).mul hw)))
  have hgi : IntervalIntegrable
      (fun v : ℝ => P * ((τ - u) * ((1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)))) volume 0 τ :=
    hg.intervalIntegrable_of_Icc hτ.le
  have hpt : ∀ v ∈ Ioc (0 : ℝ) τ, ‖(greenKernel τ u v * (1 - v) ^ (s - 2)) • Φ v‖ ≤
      P * ((τ - u) * ((1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))) := by
    intro v hv
    have hv' : v ∈ Icc 0 τ := ⟨hv.1.le, hv.2⟩
    have hG0 := greenKernel_nonneg hτ hu hv'
    have hG1 := greenKernel_le hτ hu hv'
    have ha : 0 ≤ (1 - v) ^ (s - 2) := Real.rpow_nonneg (by linarith [hv.2]) _
    have hτu : 0 ≤ τ - u := by linarith [hu.2]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hG0 ha)]
    calc greenKernel τ u v * (1 - v) ^ (s - 2) * ‖Φ v‖
        ≤ (τ - u) * (1 - v) ^ (s - 2) * ‖Φ v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG1 ha) (norm_nonneg _)
      _ ≤ (τ - u) * (1 - v) ^ (s - 2) * (P * ((1 - v) ^ (-δ) * w v)) :=
          mul_le_mul_of_nonneg_left (hΦ v hv') (mul_nonneg hτu ha)
      _ = P * ((τ - u) * ((1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))) := by ring
  have key := intervalIntegral.norm_integral_le_of_norm_le hτ.le
    (f := fun v => (greenKernel τ u v * (1 - v) ^ (s - 2)) • Φ v)
    (g := fun v => P * ((τ - u) * ((1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))))
    (μ := (volume : Measure ℝ)) (ae_of_all _ hpt) hgi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
  exact key

end KineticRiesz.Impl.LaneY.Packet

end
