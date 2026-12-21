module

public import KineticRiesz.Impl.LaneA.LocalUniqStep

/-! # Lane H checked helper: rem:stability node RS5, fork step F1 (Duhamel with an initial difference)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b fork of A's uniqueness contraction).
Source: rem:stability l.9859-9868 (convergence on `[a_j, b_j]`); route PRD-H-R14b (quantitative fork of lane A's L8
contraction, staged `KineticRiesz.Impl.LaneA.LocalUniqStep`).
Provenance: `duhamel_point_pert` is A's `duhamel_point` (LocalUniqStep) with two changes: the first function `g` need not be
jointly smooth, only constant along the curves `Y · w` (for a perturbed solution this is RS3a `curve_perturbed_eq`), and the
values at time `c` may differ. It uses A's `deriv_along` (LocalUniqCore) for the smooth reference `f` only.
`duhamel_density_pert` is A's `density_fubini` with the initial term `I0` kept (same Fubini swap).
Pure analysis on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- F1a. Duhamel along the curves `Y · w` of a field `E`, for a function `g` constant along them and a jointly smooth
`f` transported by `E'`: `g_t - f_t = (g_c - f_c) - ∫_c^t Df_u (E - E')` at `Y t w`. -/
theorem duhamel_point_pert {a b : ℝ} (hab : a < b) {f g : ℝ → Phase d → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    {E E' : ℝ → Phase d → Phase d}
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (E' t z)))
      (Icc a b) t)
    {Y : ℝ → Phase d → Phase d} (hY : ∀ w u, HasDerivAt (fun u => Y u w) (E u (Y u w)) u)
    (hgY : ∀ w, ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, g u (Y u w) = g u' (Y u' w))
    {Φ : ℝ → Phase d → ℝ} (hΦ : ∀ u ∈ Icc a b, ∀ z, fderiv ℝ (f u) z (E u z - E' u z) = Φ u z)
    (hΦc : ∀ w, Continuous (fun u => Φ u (Y u w)))
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hct : c ≤ t) (w : Phase d) :
    g t (Y t w) - f t (Y t w) = (g c (Y c w) - f c (Y c w)) - ∫ u in c..t, Φ u (Y u w) := by
  have d1 := deriv_along hab hf heq' (E₁ := E) (γ := fun u => Y u w) (hY w)
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => f u (Y u w)) (Φ u (Y u w)) (Icc a b) u :=
    fun u hu => by
      have := d1 u hu
      rwa [hΦ u hu] at this
  have hsub : Icc c t ⊆ Icc a b := Icc_subset_Icc hc.1 ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hct
    (fun u hu => (hd u (hsub hu)).continuousWithinAt.mono hsub)
    (fun u hu => ((hd u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hc.1 hu.1) (lt_of_lt_of_le hu.2 ht.2))).hasDerivWithinAt)
    ((hΦc w).intervalIntegrable c t)
  rw [hftc, hgY w t ht c hc]
  ring

/-- F1b. Density version, with the `v`-integral inside the time integral and the initial term `I0` kept. -/
theorem duhamel_density_pert {f g : ℝ → Phase d → ℝ} {c t : ℝ} (hct : c ≤ t) (x : Pos d)
    (hi : Integrable (fun v => g t (x, v))) (hi' : Integrable (fun v => f t (x, v)))
    {I0 : Pos d → ℝ} {φ : ℝ → Pos d → ℝ}
    (hpt : ∀ v, g t (x, v) - f t (x, v) = I0 v - ∫ u in c..t, φ u v)
    (hφc : Continuous (Function.uncurry φ)) {Kφ : ℝ}
    (hφb : ∀ u ∈ Icc c t, ∀ v, |φ u v| ≤ Kφ * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :
    spatialDensity (g t) x - spatialDensity (f t) x = (∫ v, I0 v) - ∫ u in c..t, ∫ v, φ u v := by
  have hint : Integrable (Function.uncurry φ) ((volume.restrict (uIoc c t)).prod volume) := by
    have hg : Integrable (fun p : ℝ × Pos d => Kφ * (1 + ‖p.2‖) ^ (-((d : ℝ) + 1)))
        ((volume.restrict (uIoc c t)).prod volume) :=
      (integrableOn_const (μ := volume) (s := uIoc c t) (C := Kφ)
        (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)).mul_prod
        KineticRiesz.Impl.LaneD.SpatialDecay.integrable_vweight
    refine hg.mono' hφc.aestronglyMeasurable ?_
    have e : (volume.restrict (uIoc c t)).prod (volume : Measure (Pos d)) =
        (volume.prod volume).restrict (uIoc c t ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod MeasurableSet.univ) fun p hp => ?_
    have hu : p.1 ∈ Icc c t := by
      have := hp.1; rw [uIoc_of_le hct] at this; exact Ioc_subset_Icc_self this
    rw [Real.norm_eq_abs]
    exact hφb p.1 hu p.2
  have hψ : Integrable (fun v => ∫ u in c..t, φ u v) := by
    have h := hint.integral_prod_right
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_of_le hct, uIoc_of_le hct]
  have hI0 : Integrable I0 := by
    have h := (hi.sub hi').add hψ
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hpt v]
    ring
  have hsw := intervalIntegral_integral_swap hint
  simp only [spatialDensity]
  rw [← integral_sub hi hi', integral_congr_ae (Eventually.of_forall hpt), integral_sub hI0 hψ, hsw]

end KineticRiesz.Impl.LaneH.RemStab
