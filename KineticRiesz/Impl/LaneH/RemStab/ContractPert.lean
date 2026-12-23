module

public import KineticRiesz.Impl.LaneH.RemStab.DuhPert
public import KineticRiesz.Impl.LaneH.RemStab.InnerPert
public import KineticRiesz.Impl.LaneA.LocalUniqMain

/-! # Lane H checked helper: rem:stability node RS5, fork step F3 (quantitative contraction on a short window)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b fork of A's uniqueness contraction).
Source: rem:stability l.9859-9868; route PRD-H-R14b.
Provenance: fork of lane A's `contract` (LaneA.LocalUniqMain) and of the halving in A's `zero_on_step` (LaneA.LocalUniq).
Roles: `g` is the perturbed member (constant along the curves of its own flow `Y`, field `Fl = κ • Fg + X`), `f` is the jointly
smooth reference solution (field `F'`). Changes against A: the values at time `c` may differ (weighted phase bound `W0`), and the
external field `X` (bound `BX`) is a source term.
* `contract_step_pert`: on `[c, t']` with `t' - c ≤ h`, a weighted bound `P` of the density difference improves to
  `Q + P / 2` with `Q = W Kω (W0 + Kdec BX h)`;
* `halving_limit`: iterating such a step from any finite weighted bound gives the bound `2 Q` (as A's halving in
  `zero_on_step`, where `Q = 0`).
`eq:regularavg` enters only as A's binder `hC3` (downstream: lane D's staged `RegularAvg.lemLocal_L3`, as in A's
`LocalUniq.forward_step`). Pure analysis on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- The initial term: `|∫ (g_c - f_c)(Y c (Yi t (x, v))) dv| ≤ W0 W ⟨x⟩^{-(d+1)} Kω`. -/
theorem init_term_bound {BF W0 c t : ℝ} {f g : ℝ → Phase d → ℝ} {Fl : ℝ → Pos d → Pos d}
    {Y Yi : ℝ → Phase d → Phase d}
    (hFc : Continuous (fun p : ℝ × Pos d => Fl p.1 p.2))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, Fl u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hB0 : ∀ σ x, ‖Fl σ x‖ ≤ BF)
    (hW0 : ∀ z, |g c z - f c z| ≤ W0 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹)
    (hct : c ≤ t) (h1 : t - c ≤ 1) (x : Pos d) :
    |∫ v, (g c (Y c (Yi t (x, v))) - f c (Y c (Yi t (x, v))))| ≤
      W0 * (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) *
        ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
  have hW00 : 0 ≤ W0 := by
    have := (abs_nonneg _).trans (hW0 0)
    simpa using this
  set W := (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1))
  have hW : 0 ≤ W := by
    have : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
    positivity
  have hpt : ∀ v, ‖g c (Y c (Yi t (x, v))) - f c (Y c (Yi t (x, v)))‖ ≤
      W0 * W * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := fun v => by
    have hz := zweight hFc hYc (flow_eq_one hYeq) hB0 (Yi t (x, v)) hct h1 (2 * (d + 1))
    rw [hinv] at hz
    have hs := weight_split ((x, v) : Phase d)
    rw [Real.norm_eq_abs, vweight_eq x, vweight_eq v]
    refine (hW0 _).trans ?_
    calc W0 * ((1 + ‖Y c (Yi t (x, v))‖) ^ (2 * (d + 1)))⁻¹
        ≤ W0 * (W * ((1 + ‖((x, v) : Phase d)‖) ^ (2 * (d + 1)))⁻¹) :=
          mul_le_mul_of_nonneg_left hz hW00
      _ ≤ W0 * (W * (((1 + ‖x‖) ^ (d + 1))⁻¹ * ((1 + ‖v‖) ^ (d + 1))⁻¹)) := by gcongr
      _ = _ := by ring
  have h := norm_integral_le_of_norm_le
    (KineticRiesz.Impl.LaneD.SpatialDecay.integrable_vweight.const_mul
      (W0 * W * (1 + ‖x‖) ^ (-((d : ℝ) + 1))))
    (Eventually.of_forall hpt)
  rw [integral_const_mul, Real.norm_eq_abs] at h
  exact h

/-- F3a. One contraction step for the perturbed/reference pair. -/
theorem contract_step_pert {s κ σ a b BF BG BX C Kdec C3 h W0 : ℝ} (hab : a < b)
    {f g : ℝ → Phase d → ℝ} {Fl Fg F' X : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d}
    {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hC30 : 0 ≤ C3)
    (hC3 : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ (2 * (|(1 : ℝ)| * BF) * C ^ 4) * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C3 * (1 + τ ^ (-σ)) * Mamp * B)
    (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • F' t z.1))) (Icc a b) t)
    (hgY : ∀ w, ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, g u (Y u w) = g u' (Y u' w))
    (hF : IsJC Fl) (hFl : ∀ u y, Fl u y = κ • Fg u y + X u y)
    (hFgc : ∀ u, Continuous (Fg u)) (hXc : ∀ u, Continuous (X u))
    (hF' : Continuous (fun p : ℝ × Pos d => F' p.1 p.2))
    (hFeq : ∀ u ∈ Icc a b, Fg u = rieszFieldSmooth s (g u))
    (hF'eq : ∀ u ∈ Icc a b, F' u = rieszFieldSmooth s (f u))
    (hFb : ∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (Fl σ) x‖ ≤ BF)
    (hFgb : ∀ σ x, ‖Fg σ x‖ ≤ BG) (hF'b : ∀ σ x, ‖F' σ x‖ ≤ BG) (hXb : ∀ σ x, ‖X σ x‖ ≤ BX)
    (hYJ : IsJC Y) (hYi : ∀ t, ContDiff ℝ ∞ (Yi t))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, Fl u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hC : 1 ≤ C)
    (hYb : ∀ σ ∈ Icc a b, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C)
    (hYib : ∀ σ ∈ Icc a b, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Yi σ) z‖ ≤ C)
    (hDpc : Continuous (fun p : ℝ × Phase d => Dp p.1 p.2))
    (hDp : ∀ u ∈ Icc a b, fderiv ℝ (f u) = Dp u)
    (hf's : ∀ u ∈ Icc a b, ContDiff ℝ ∞ (f u))
    (hKdec : ∀ u ∈ Icc a b, ∀ z, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (f u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) (hK0 : 0 ≤ Kdec)
    (hdi : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => g t (x, v)))
    (hdi' : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => f t (x, v)))
    (hd1 : ∀ u ∈ Icc a b, Differentiable ℝ (spatialDensity (g u)))
    (hd2 : ∀ u ∈ Icc a b, Differentiable ℝ (spatialDensity (f u)))
    (hi1 : ∀ u ∈ Icc a b, ∀ p,
      Integrable (fun y => rieszPotential s y • gradient (spatialDensity (g u)) (p - y)))
    (hi2 : ∀ u ∈ Icc a b, ∀ p,
      Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f u)) (p - y)))
    (hρs : ∀ u ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => spatialDensity (g u) y - spatialDensity (f u) y))
    (hρd : ∀ u ∈ Icc a b, ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L *
      ‖iteratedFDeriv ℝ k (fun y => spatialDensity (g u) y - spatialDensity (f u) y) x‖ ≤ C')
    (hh1 : h ≤ 1) (hhs : BF * C ^ 3 * h ≤ 1 / 2)
    (hhA : |κ| * C3 * ‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
            (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ * Kdec *
          (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (1 + C * C) *
          (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1))) *
          (h + h ^ (1 - σ) / (1 - σ)) ≤ 1 / 2)
    {c t' : ℝ} (hc : c ∈ Icc a b) (ht' : t' ∈ Icc a b) (hth : t' - c ≤ h)
    (hW0 : ∀ z, |g c z - f c z| ≤ W0 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) {P : ℝ} (hP : 0 ≤ P)
    (hS : ∀ u ∈ Icc c t', ∀ y, |spatialDensity (g u) y - spatialDensity (f u) y| ≤
      P * (1 + ‖y‖) ^ (-((d : ℝ) + 1))) :
    ∀ t ∈ Icc c t', ∀ x, |spatialDensity (g t) x - spatialDensity (f t) x| ≤
      ((2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1))) *
        (W0 + Kdec * BX * h) + P / 2) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
  intro t ht x
  have hFc : Continuous (fun p : ℝ × Pos d => Fl p.1 p.2) := hF.continuous
  have hYc := hYJ.continuous
  have hB0 : ∀ σ x, ‖Fl σ x‖ ≤ BF := fun σ x => by
    have := hFb σ x 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
  have hBF : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
  have hBG : 0 ≤ BG := (norm_nonneg _).trans (hFgb 0 0)
  have hBX : 0 ≤ BX := (norm_nonneg _).trans (hXb 0 0)
  have htI : t ∈ Icc a b := ⟨hc.1.trans ht.1, ht.2.trans ht'.2⟩
  have htc : t - c ≤ h := by linarith [ht.2]
  have hct : c ≤ t := ht.1
  have h1c : t - c ≤ 1 := htc.trans hh1
  -- the curves of `Y` and the Duhamel integrand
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
  have hpt : ∀ v, g t (x, v) - f t (x, v) =
      (g c (Y c (Yi t (x, v))) - f c (Y c (Yi t (x, v)))) - ∫ u in c..t, Φ u (Y u (Yi t (x, v))) :=
    fun v => by
      have := duhamel_point_pert hab hsm (E := fun u z => (z.2, Fl u z.1)) heq' hYd hgY hΦ
        (fun w => hΦc.comp (continuous_id.prodMk (hcY w))) hc htI hct (Yi t (x, v))
      rwa [hinv] at this
  have hφc : Continuous (Function.uncurry (fun u v => Φ u (Y u (Yi t (x, v))))) := by
    have hψ : Continuous (fun v : Pos d => Yi t (x, v)) :=
      (hYi t).continuous.comp (continuous_const.prodMk continuous_id)
    exact hΦc.comp (continuous_fst.prodMk (hYc.comp (continuous_fst.prodMk (hψ.comp continuous_snd))))
  set W := (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) with hWdef
  have hW : 0 ≤ W := by positivity
  have hdpb : ∀ u ∈ Icc c t, ∀ v, ‖Dp u (Y u (Yi t (x, v)))‖ ≤
      Kdec * W * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := fun u hu v =>
    dp_bound hFc hYc hYeq hinv hB0 (hDp u ⟨hc.1.trans hu.1, hu.2.trans htI.2⟩)
      (hKdec u ⟨hc.1.trans hu.1, hu.2.trans htI.2⟩) hK0 hu.2 (by linarith [hu.1]) x v
  have hden := duhamel_density_pert hct x (hdi t htI x) (hdi' t htI x) hpt hφc
    (Kφ := Kdec * W * (BF + |κ| * BG)) fun u hu v => by
      have hd := hdpb u hu v
      have hp : ‖(((0 : Pos d), Fl u (Y u (Yi t (x, v))).1 - κ • F' u (Y u (Yi t (x, v))).1) :
          Phase d)‖ ≤ BF + |κ| * BG := by
        refine norm_prod_le_iff.2 ⟨by simp; positivity, (norm_sub_le _ _).trans ?_⟩
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (hB0 _ _) (mul_le_mul_of_nonneg_left (hF'b _ _) (abs_nonneg _))
      rw [← Real.norm_eq_abs]
      refine ((Dp u _).le_opNorm _).trans ?_
      calc ‖Dp u (Y u (Yi t (x, v)))‖ * ‖(((0 : Pos d), Fl u (Y u (Yi t (x, v))).1 -
            κ • F' u (Y u (Yi t (x, v))).1) : Phase d)‖
          ≤ (Kdec * W * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) *
              (BF + |κ| * BG) := mul_le_mul hd hp (norm_nonneg _) ((norm_nonneg _).trans hd)
        _ ≤ (Kdec * W * 1 * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * (BF + |κ| * BG) := by
            gcongr
            exact vweight_le_one x
        _ = _ := by ring
  rw [hden]
  -- the constants
  set Kω : ℝ := ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1)) with hKω
  set PL := ‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ with hPL
  set ωx := (1 + ‖x‖) ^ (-((d : ℝ) + 1)) with hωx
  have hKω0 : 0 ≤ Kω := integral_nonneg fun y => vweight_nonneg y
  have hPL0 : 0 ≤ PL := ContinuousLinearMap.opNorm_nonneg _
  have hωx0 : 0 ≤ ωx := vweight_nonneg x
  set K1 := |κ| * C3 * (PL * (Kdec * W * ωx) * (1 + C * C)) * (P * (1 + Kω)) with hK1def
  set K2 := Kdec * W * ωx * BX * Kω with hK2def
  have hK1 : 0 ≤ K1 := by positivity
  -- the initial term
  have hI0 := init_term_bound hFc hYc hYeq hinv hB0 hW0 hct h1c x
  -- the inner integrals
  have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t := by
    rw [ae_iff]; simp
  have hbd : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc c t →
      ‖∫ v, Φ u (Y u (Yi t (x, v)))‖ ≤ K1 * (1 + (t - u) ^ (-σ)) + K2 := by
    filter_upwards [hne] with u hu hmem
    have hut : u < t := lt_of_le_of_ne hmem.2 hu
    have huI : u ∈ Icc a b := ⟨hc.1.trans hmem.1.le, hmem.2.trans htI.2⟩
    have huc : u ∈ Icc c t := ⟨hmem.1.le, hmem.2⟩
    have h1 : t - u ≤ 1 := by linarith [hmem.1]
    have hsm2 : BF * C ^ 3 * (t - u) ≤ 1 / 2 := by
      have : BF * C ^ 3 * (t - u) ≤ BF * C ^ 3 * h :=
        mul_le_mul_of_nonneg_left (by linarith [hmem.1]) (by positivity)
      linarith
    have hZc : Continuous (fun v : Pos d => Y u (Yi t (x, v))) :=
      (hYJ.1 u).continuous.comp ((hYi t).continuous.comp (continuous_const.prodMk continuous_id))
    have hsplit : ∀ v, Φ u (Y u (Yi t (x, v))) =
        Dp u (Y u (Yi t (x, v))) (0, κ • (Fg u (Y u (Yi t (x, v))).1 - F' u (Y u (Yi t (x, v))).1)) +
        Dp u (Y u (Yi t (x, v))) (0, X u (Y u (Yi t (x, v))).1) := fun v => by
      rw [← map_add]
      simp only [hΦdef]
      congr 1
      ext
      · simp
      · simp only [Prod.snd_add, hFl, smul_sub]
        abel_nf
    have hint1 : Integrable (fun v => Dp u (Y u (Yi t (x, v)))
        (0, κ • (Fg u (Y u (Yi t (x, v))).1 - F' u (Y u (Yi t (x, v))).1))) :=
      integrable_dp_apply (Bw := |κ| * (BG + BG)) hDpc hZc
        ((((hFgc u).comp (continuous_fst.comp hZc)).sub
          ((hF'.comp (continuous_const.prodMk (continuous_fst.comp hZc))))).const_smul κ)
        (fun v => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hFgb _ _) (hF'b _ _)))
            (abs_nonneg _))
        (hdpb u huc)
    have hint2 : Integrable (fun v => Dp u (Y u (Yi t (x, v))) (0, X u (Y u (Yi t (x, v))).1)) :=
      integrable_dp_apply (Bw := BX) hDpc hZc ((hXc u).comp (continuous_fst.comp hZc))
        (fun v => hXb _ _) (hdpb u huc)
    have hib := inner_bound_pert (s := s) (κ := κ) (σ := σ) (C3 := C3) (P := P) (Fg := Fg) hC3 hF
      (hFeq u huI) (hF'eq u huI) hFb hYJ hYi hYeq hinv hut h1 hC hsm2
      (fun σ' hσ' => hYb σ' ⟨huI.1.trans hσ'.1, hσ'.2.trans htI.2⟩) (hYib t htI)
      (hf's u huI) (hDp u huI) (hKdec u huI) hK0 (hd1 u huI) (hd2 u huI) (hi1 u huI) (hi2 u huI)
      (hρs u huI) (hρd u huI) hP (hS u ⟨hmem.1.le, hmem.2.trans ht.2⟩) x
    have hxb := x_term_bound (X := X) hFc hYc hYeq hinv hB0 (hDp u huI) (hKdec u huI) hK0
      (hXb u) hmem.2 h1 x
    rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add hint1 hint2, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add (hib.trans (le_of_eq ?_)) (hxb.trans (le_of_eq ?_)))
    · simp only [hK1def, hPL, hWdef, hωx, hKω]; ring
    · simp only [hK2def, hWdef, hωx, hKω]
  have hint : IntervalIntegrable (fun u => K1 * (1 + (t - u) ^ (-σ)) + K2) volume c t :=
    ((intervalIntegrable_sing hσ1).const_mul K1).add intervalIntegrable_const
  have hle := intervalIntegral.norm_integral_le_of_norm_le hct hbd hint
  rw [Real.norm_eq_abs, intervalIntegral.integral_add ((intervalIntegrable_sing hσ1).const_mul K1)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_sing hσ0 hσ1 hct,
    intervalIntegral.integral_const, smul_eq_mul] at hle
  have hJ : (t - c) + (t - c) ^ (1 - σ) / (1 - σ) ≤ h + h ^ (1 - σ) / (1 - σ) := by
    have : (t - c) ^ (1 - σ) ≤ h ^ (1 - σ) :=
      Real.rpow_le_rpow (by linarith) htc (by linarith)
    have h1σ : 0 < 1 - σ := by linarith
    have := div_le_div_of_nonneg_right this h1σ.le
    linarith
  have hK2 : 0 ≤ K2 := by positivity
  have e : K1 * (h + h ^ (1 - σ) / (1 - σ)) = (P * ωx) * (|κ| * C3 * PL * Kdec * W * (1 + C * C) *
      (1 + Kω) * (h + h ^ (1 - σ) / (1 - σ))) := by
    simp only [hK1def]; ring
  have hPω : 0 ≤ P * ωx := mul_nonneg hP hωx0
  have hA : K1 * ((t - c) + (t - c) ^ (1 - σ) / (1 - σ)) ≤ P / 2 * ωx :=
    calc K1 * ((t - c) + (t - c) ^ (1 - σ) / (1 - σ)) ≤ K1 * (h + h ^ (1 - σ) / (1 - σ)) :=
          mul_le_mul_of_nonneg_left hJ hK1
      _ = (P * ωx) * (|κ| * C3 * PL * Kdec * W * (1 + C * C) *
          (1 + Kω) * (h + h ^ (1 - σ) / (1 - σ))) := e
      _ ≤ (P * ωx) * (1 / 2) := mul_le_mul_of_nonneg_left hhA hPω
      _ = P / 2 * ωx := by ring
  have hB : (t - c) * K2 ≤ h * K2 := mul_le_mul_of_nonneg_right htc hK2
  calc |(∫ v, (g c (Y c (Yi t (x, v))) - f c (Y c (Yi t (x, v))))) -
        ∫ u in c..t, ∫ v, Φ u (Y u (Yi t (x, v)))|
      ≤ |∫ v, (g c (Y c (Yi t (x, v))) - f c (Y c (Yi t (x, v))))| +
        |∫ u in c..t, ∫ v, Φ u (Y u (Yi t (x, v)))| := abs_sub _ _
    _ ≤ W0 * W * ωx * Kω + (P / 2 * ωx + h * K2) := add_le_add hI0 (by linarith)
    _ = (W * Kω * (W0 + Kdec * BX * h) + P / 2) * ωx := by simp only [hK2def]; ring

/-- F3b. Iterating `P ↦ Q + P / 2` from a finite weighted bound gives the weighted bound `2 Q`. -/
theorem halving_limit {S : Set ℝ} {B : ℝ → Pos d → ℝ} {Q P0 : ℝ} (hQ : 0 ≤ Q) (hP0 : 0 ≤ P0)
    (h0 : ∀ u ∈ S, ∀ y, |B u y| ≤ P0 * (1 + ‖y‖) ^ (-((d : ℝ) + 1)))
    (hstep : ∀ P, 0 ≤ P → (∀ u ∈ S, ∀ y, |B u y| ≤ P * (1 + ‖y‖) ^ (-((d : ℝ) + 1))) →
      ∀ u ∈ S, ∀ y, |B u y| ≤ (Q + P / 2) * (1 + ‖y‖) ^ (-((d : ℝ) + 1))) :
    ∀ u ∈ S, ∀ y, |B u y| ≤ 2 * Q * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) := by
  have hn : ∀ n : ℕ, ∀ u ∈ S, ∀ y, |B u y| ≤ (2 * Q + P0 / 2 ^ n) * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) := by
    intro n
    induction n with
    | zero =>
      intro u hu y
      refine (h0 u hu y).trans (mul_le_mul_of_nonneg_right ?_ (vweight_nonneg y))
      simp only [pow_zero, div_one]; linarith
    | succ n ih =>
      intro u hu y
      refine (hstep _ (by positivity) ih u hu y).trans (le_of_eq ?_)
      rw [pow_succ]; ring
  intro u hu y
  have ht : Tendsto (fun n : ℕ => (2 * Q + P0 / 2 ^ n) * (1 + ‖y‖) ^ (-((d : ℝ) + 1))) atTop
      (𝓝 ((2 * Q + 0) * (1 + ‖y‖) ^ (-((d : ℝ) + 1)))) := by
    refine (tendsto_const_nhds.add ?_).mul_const _
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul P0
    simpa [div_eq_mul_inv, one_div, inv_pow] using this
  have := ge_of_tendsto' ht fun n => hn n u hu y
  simpa using this

end KineticRiesz.Impl.LaneH.RemStab
