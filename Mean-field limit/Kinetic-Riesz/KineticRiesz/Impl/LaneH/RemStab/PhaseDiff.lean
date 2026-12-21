module

public import KineticRiesz.Impl.LaneH.RemStab.DuhPert
public import KineticRiesz.Impl.LaneH.RemStab.InnerPert

/-! # Lane H checked helper: rem:stability node RS5, fork step F4a (weighted phase difference across a window)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b fork of A's uniqueness contraction).
Source: rem:stability l.9859-9868; route PRD-H-R14b.
`phase_step_pert`: for the perturbed member `g` (constant along the curves of its flow `Y`, field `Fl`) and the jointly smooth
reference `f` (field `F'`), on `[c, t] ⊆ [a, b]` with `t - c ≤ 1`, a weighted phase bound `W0 ⟨z⟩^{-2(d+1)}` of `g_c - f_c` and a
sup bound `D` of `Fl - κ F'` give `|g_t - f_t| ≤ W (W0 + (t - c) Kdec D) ⟨z⟩^{-2(d+1)}`.
Proof: F1 `duhamel_point_pert` at `w = Yi t z`, A's `zweight` (LaneA.LocalUniqInner) for the weight transfer along `Y`.
Pure analysis on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- F4a. Weighted phase difference across a window. -/
theorem phase_step_pert {κ a b BF Kdec W0 D : ℝ} (hab : a < b) {f g : ℝ → Phase d → ℝ}
    {Fl F' : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • F' t z.1))) (Icc a b) t)
    (hgY : ∀ w, ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, g u (Y u w) = g u' (Y u' w))
    (hFc : Continuous (fun p : ℝ × Pos d => Fl p.1 p.2))
    (hF' : Continuous (fun p : ℝ × Pos d => F' p.1 p.2))
    (hB0 : ∀ σ x, ‖Fl σ x‖ ≤ BF)
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, Fl u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z)
    (hDpc : Continuous (fun p : ℝ × Phase d => Dp p.1 p.2))
    (hDp : ∀ u ∈ Icc a b, fderiv ℝ (f u) = Dp u)
    (hKdec : ∀ u ∈ Icc a b, ∀ z, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (f u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) (hK0 : 0 ≤ Kdec)
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hct : c ≤ t) (h1 : t - c ≤ 1)
    (hW0 : ∀ z, |g c z - f c z| ≤ W0 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹)
    (hD : ∀ u ∈ Icc c t, ∀ y, ‖Fl u y - κ • F' u y‖ ≤ D) :
    ∀ z, |g t z - f t z| ≤ (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) *
      (W0 + (t - c) * Kdec * D) * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := by
  intro z
  set N := 2 * (d + 1)
  set W := (2 * (1 + |(1 : ℝ)| * BF)) ^ N with hWdef
  have hBF : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
  have hW : 0 ≤ W := by positivity
  have hW00 : 0 ≤ W0 := by
    have := (abs_nonneg _).trans (hW0 0)
    simpa using this
  set w := Yi t z with hwdef
  have hYeq1 := flow_eq_one hYeq
  have hcY : ∀ w, Continuous (fun u => Y u w) := fun w => hYc.comp (continuous_id.prodMk continuous_const)
  have hYd : ∀ w u, HasDerivAt (fun u => Y u w) (((Y u w).2, Fl u (Y u w).1) : Phase d) u := fun w u => by
    have hcont : Continuous (fun σ => (((Y σ w).2, Fl σ (Y σ w).1) : Phase d)) :=
      (continuous_snd.comp (hcY w)).prodMk (hFc.comp (continuous_id.prodMk (continuous_fst.comp (hcY w))))
    have h := (hcont.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add w
    have e : (fun u => Y u w) = fun u => w + ∫ r in (0 : ℝ)..u, (((Y r w).2, Fl r (Y r w).1) : Phase d) :=
      funext fun u => hYeq u w
    rw [e]; exact h
  set Φ : ℝ → Phase d → ℝ := fun u z => Dp u z (0, Fl u z.1 - κ • F' u z.1) with hΦdef
  have hΦc : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) := by
    have h2 : Continuous (fun p : ℝ × Phase d => (((0 : Pos d), Fl p.1 p.2.1 - κ • F' p.1 p.2.1) :
        Phase d)) :=
      continuous_const.prodMk ((hFc.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd))).sub ((hF'.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd))).const_smul κ))
    exact hDpc.clm_apply h2
  have hΦ : ∀ u ∈ Icc a b, ∀ z, fderiv ℝ (f u) z ((z.2, Fl u z.1) - (z.2, κ • F' u z.1)) =
      Φ u z := fun u hu z => by
    rw [hDp u hu]
    congr 1
    ext <;> simp
  have hpt := duhamel_point_pert hab hsm (E := fun u z => (z.2, Fl u z.1)) heq' hYd hgY hΦ
    (fun w => hΦc.comp (continuous_id.prodMk (hcY w))) hc ht hct w
  rw [hwdef, hinv] at hpt
  rw [hpt]
  set ωz := ((1 + ‖z‖) ^ N)⁻¹ with hωz
  have hω0 : 0 ≤ ωz := by positivity
  -- weight transfer along `Y`
  have hz : ∀ u, u ≤ t → t - u ≤ 1 → ((1 + ‖Y u (Yi t z)‖) ^ N)⁻¹ ≤ W * ωz := fun u hut hu1 => by
    have := zweight hFc hYc hYeq1 hB0 (Yi t z) hut hu1 N
    rwa [hinv] at this
  have hI0 : |g c (Y c (Yi t z)) - f c (Y c (Yi t z))| ≤ W0 * (W * ωz) :=
    (hW0 _).trans (mul_le_mul_of_nonneg_left (hz c hct h1) hW00)
  have hΦb : ∀ u ∈ uIoc c t, ‖Φ u (Y u (Yi t z))‖ ≤ Kdec * W * D * ωz := fun u hu => by
    rw [uIoc_of_le hct] at hu
    have huI : u ∈ Icc a b := ⟨hc.1.trans hu.1.le, hu.2.trans ht.2⟩
    have hk := hKdec u huI (Y u (Yi t z)) 1 (by norm_num)
    rw [norm_iteratedFDeriv_one, hDp u huI] at hk
    have hDn := hD u ⟨hu.1.le, hu.2⟩ (Y u (Yi t z)).1
    have hp : ‖(((0 : Pos d), Fl u (Y u (Yi t z)).1 - κ • F' u (Y u (Yi t z)).1) : Phase d)‖ ≤ D :=
      norm_prod_le_iff.2 ⟨by simp; exact (norm_nonneg _).trans hDn, hDn⟩
    have hk' : ‖Dp u (Y u (Yi t z))‖ ≤ Kdec * (W * ωz) :=
      hk.trans (mul_le_mul_of_nonneg_left (hz u hu.2 (by linarith [hu.1])) hK0)
    refine ((Dp u _).le_opNorm _).trans ?_
    calc ‖Dp u (Y u (Yi t z))‖ * ‖(((0 : Pos d), Fl u (Y u (Yi t z)).1 -
          κ • F' u (Y u (Yi t z)).1) : Phase d)‖
        ≤ (Kdec * (W * ωz)) * D := mul_le_mul hk' hp (norm_nonneg _) ((norm_nonneg _).trans hk')
      _ = Kdec * W * D * ωz := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hΦb
  rw [abs_of_nonneg (by linarith : 0 ≤ t - c), Real.norm_eq_abs] at hint
  calc |(g c (Y c (Yi t z)) - f c (Y c (Yi t z))) - ∫ u in c..t, Φ u (Y u (Yi t z))|
      ≤ |g c (Y c (Yi t z)) - f c (Y c (Yi t z))| + |∫ u in c..t, Φ u (Y u (Yi t z))| := abs_sub _ _
    _ ≤ W0 * (W * ωz) + Kdec * W * D * ωz * (t - c) := add_le_add hI0 hint
    _ = W * (W0 + (t - c) * Kdec * D) * ωz := by ring

end KineticRiesz.Impl.LaneH.RemStab
