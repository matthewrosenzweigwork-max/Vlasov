module

public import KineticRiesz.Impl.LaneA.LocalUniqSetup
public import KineticRiesz.Impl.LaneA.LocalUniqCore
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneD.FieldConv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A, L8 (lem:local uniqueness): the Duhamel identity for the density difference, and its pieces

- `duhamel_point`: `f_t - f'_t = -∫_c^t Df'_u(0, κ ΔF_u)` along characteristics of `f`, if `f_c = f'_c`;
- `density_fubini`: the same for the densities, with the `v`-integral inside;
- `field_sub`: `F[f] - F[f'] = -g_s ⋆ ∇(ρ - ρ')`;
- `amp_bound`: the amplitude `v ↦ ∇_v f'_u(Z(v))` and its first derivative, bounded by the decay of
  `f'_u` at `Z(v)`;
- weights and the time integral `∫_c^t (1 + (t-u)^{-σ}) du`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

/-- Duhamel along the characteristics of `f`. -/
theorem duhamel_point {a b : ℝ} (hab : a < b) {f f' : ℝ → Phase d → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f') (Icc a b ×ˢ univ))
    {E E' : ℝ → Phase d → Phase d}
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (E t z)))
      (Icc a b) t)
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f' u z) (-(fderiv ℝ (f' t) z (E' t z)))
      (Icc a b) t)
    {Y : ℝ → Phase d → Phase d} (hY : ∀ w u, HasDerivAt (fun u => Y u w) (E u (Y u w)) u)
    {Φ : ℝ → Phase d → ℝ} (hΦ : ∀ u ∈ Icc a b, ∀ z, fderiv ℝ (f' u) z (E u z - E' u z) = Φ u z)
    (hΦc : ∀ w, Continuous (fun u => Φ u (Y u w)))
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hct : c ≤ t) (hfc : f c = f' c)
    (w : Phase d) :
    f t (Y t w) - f' t (Y t w) = -∫ u in c..t, Φ u (Y u w) := by
  have d1 := deriv_along hab hf heq (E₁ := E) (γ := fun u => Y u w) (hY w)
  have d2 := deriv_along hab hf' heq' (E₁ := E) (γ := fun u => Y u w) (hY w)
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => f u (Y u w) - f' u (Y u w))
      (-Φ u (Y u w)) (Icc a b) u := fun u hu => by
    have := (d1 u hu).sub (d2 u hu)
    simp only [sub_self, map_zero, zero_sub] at this
    rwa [hΦ u hu] at this
  have hsub : Icc c t ⊆ Icc a b := Icc_subset_Icc hc.1 ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hct
    (fun u hu => (hd u (hsub hu)).continuousWithinAt.mono hsub)
    (fun u hu => ((hd u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hc.1 hu.1) (lt_of_lt_of_le hu.2 ht.2))).hasDerivWithinAt)
    (((hΦc w).neg).intervalIntegrable c t)
  rw [hfc, sub_self, sub_zero, intervalIntegral.integral_neg] at hftc
  rw [← hftc]

/-- The weight `⟨v⟩^{-(d+1)}`. -/
theorem vweight_eq (v : Pos d) :
    (1 + ‖v‖) ^ (-((d : ℝ) + 1)) = ((1 + ‖v‖) ^ (d + 1))⁻¹ := by
  rw [Real.rpow_neg (by positivity)]
  congr 1
  exact_mod_cast Real.rpow_natCast (1 + ‖v‖) (d + 1)

theorem vweight_nonneg (v : Pos d) : 0 ≤ (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by positivity

theorem vweight_le_one (v : Pos d) : (1 + ‖v‖) ^ (-((d : ℝ) + 1)) ≤ 1 :=
  KineticRiesz.Impl.LaneD.FieldConv.weight_le_one (by positivity) v

/-- `⟨x⟩^{d+1} ⟨v⟩^{d+1} ≤ ⟨(x,v)⟩^{2(d+1)}`. -/
theorem weight_split (z : Phase d) :
    ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ ≤ ((1 + ‖z.1‖) ^ (d + 1))⁻¹ * ((1 + ‖z.2‖) ^ (d + 1))⁻¹ := by
  have h1 : (1 + ‖z.1‖) ^ (d + 1) ≤ (1 + ‖z‖) ^ (d + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith [norm_fst_le z]) _
  have h2 : (1 + ‖z.2‖) ^ (d + 1) ≤ (1 + ‖z‖) ^ (d + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith [norm_snd_le z]) _
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc (1 + ‖z.1‖) ^ (d + 1) * (1 + ‖z.2‖) ^ (d + 1)
      ≤ (1 + ‖z‖) ^ (d + 1) * (1 + ‖z‖) ^ (d + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1 + ‖z‖) ^ (2 * (d + 1)) := by rw [← pow_add, two_mul]

/-- Density Duhamel with the `v`-integral inside. -/
theorem density_fubini {f f' : ℝ → Phase d → ℝ} {c t : ℝ} (hct : c ≤ t) (x : Pos d)
    (hi : Integrable (fun v => f t (x, v))) (hi' : Integrable (fun v => f' t (x, v)))
    {φ : ℝ → Pos d → ℝ} (hpt : ∀ v, f t (x, v) - f' t (x, v) = -∫ u in c..t, φ u v)
    (hφc : Continuous (Function.uncurry φ)) {Kφ : ℝ}
    (hφb : ∀ u ∈ Icc c t, ∀ v, |φ u v| ≤ Kφ * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :
    spatialDensity (f t) x - spatialDensity (f' t) x = -∫ u in c..t, ∫ v, φ u v := by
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
  have hsw := intervalIntegral_integral_swap hint
  simp only [spatialDensity]
  rw [← integral_sub hi hi', integral_congr_ae (Eventually.of_forall hpt), integral_neg, hsw]

/-- The field difference is the field of the density difference. -/
theorem field_sub {s : ℝ} {φ ψ : Phase d → ℝ} (hφ : Differentiable ℝ (spatialDensity φ))
    (hψ : Differentiable ℝ (spatialDensity ψ)) {p : Pos d}
    (hiφ : Integrable (fun y => rieszPotential s y • gradient (spatialDensity φ) (p - y)))
    (hiψ : Integrable (fun y => rieszPotential s y • gradient (spatialDensity ψ) (p - y))) :
    rieszFieldSmooth s φ p - rieszFieldSmooth s ψ p =
      -∫ y, rieszPotential s y • gradient (fun q => spatialDensity φ q - spatialDensity ψ q)
        (p - y) := by
  have hg : ∀ q, gradient (fun q => spatialDensity φ q - spatialDensity ψ q) q =
      gradient (spatialDensity φ) q - gradient (spatialDensity ψ) q := fun q => by
    simp only [gradient]
    rw [show (fun q => spatialDensity φ q - spatialDensity ψ q) =
      spatialDensity φ - spatialDensity ψ from rfl,
      ((hφ q).hasFDerivAt.sub (hψ q).hasFDerivAt).fderiv, map_sub]
  simp only [rieszFieldSmooth, hg, smul_sub]
  rw [integral_sub hiφ hiψ]
  abel

/-- The amplitude `v ↦ ∇_v g(Z(v))` and its derivative. -/
theorem amp_bound {g : Phase d → ℝ} (hg : ContDiff ℝ ∞ g) {Z : Pos d → Phase d}
    (hZ : ContDiff ℝ ∞ Z) {D : ℝ} (hD : ∀ v, ‖fderiv ℝ Z v‖ ≤ D) {Cg : Pos d → ℝ}
    (hCg : ∀ v, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j g (Z v)‖ ≤ Cg v) :
    let P : (Phase d →L[ℝ] ℝ) →L[ℝ] (Pos d →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
    let amp : Pos d → Pos d := fun v => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (P (fderiv ℝ g (Z v)))
    ContDiff ℝ 1 amp ∧ (∀ v y, inner ℝ (amp v) y = fderiv ℝ g (Z v) (0, y)) ∧
      ∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ ‖P‖ * Cg v * (1 + D) := by
  intro P amp
  have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hPc : ContDiff ℝ ∞ (fun v => P (fderiv ℝ g (Z v))) := P.contDiff.comp (hg1.comp hZ)
  have hac : ContDiff ℝ ∞ amp :=
    (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hPc
  refine ⟨hac.of_le (by simp), fun v y => ?_, fun v => ?_⟩
  · simp only [amp, InnerProductSpace.toDual_symm_apply, P]
    simp
  have hiso : ∀ i : ℕ, ‖iteratedFDeriv ℝ i amp v‖ ≤ ‖P‖ *
      ‖iteratedFDeriv ℝ i (fderiv ℝ g ∘ Z) v‖ := fun i => by
    have hi : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e : amp = (InnerProductSpace.toDual ℝ (Pos d)).symm ∘ (fun v => P (fderiv ℝ g (Z v))) :=
      rfl
    rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left _ _ _ i]
    exact P.norm_iteratedFDeriv_comp_left ((hg1.comp hZ).contDiffAt) hi
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD v)
  have hCg0 : 0 ≤ Cg v := (norm_nonneg _).trans (hCg v 1 le_rfl (by norm_num))
  have h0 : ‖fderiv ℝ g (Z v)‖ ≤ Cg v := by
    have := hCg v 1 le_rfl (by norm_num); rwa [norm_iteratedFDeriv_one] at this
  have h1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ g ∘ Z) v‖ ≤ Cg v * D := by
    have := norm_iteratedFDeriv_comp_le (n := 1) (N := ∞) hg1 hZ (by simp) v (C := Cg v) (D := D)
      (fun i hi => by
        rw [norm_iteratedFDeriv_fderiv]; exact hCg v (i + 1) (by omega) (by omega))
      (fun i h1 h2 => by
        obtain rfl : i = 1 := by omega
        rw [norm_iteratedFDeriv_one, pow_one]; exact hD v)
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at this
    exact this
  have a0 := hiso 0
  have a1 := hiso 1
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at a0
  rw [norm_iteratedFDeriv_one] at a1
  have hP0 : 0 ≤ ‖P‖ := ContinuousLinearMap.opNorm_nonneg P
  calc ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ ‖P‖ * Cg v + ‖P‖ * (Cg v * D) :=
        add_le_add (a0.trans (mul_le_mul_of_nonneg_left h0 hP0))
          (a1.trans (mul_le_mul_of_nonneg_left h1 hP0))
    _ = ‖P‖ * Cg v * (1 + D) := by ring

/-- `∫_c^t (1 + (t-u)^{-σ}) du = (t - c) + (t - c)^{1-σ}/(1-σ)`. -/
theorem integral_sing {σ c t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hct : c ≤ t) :
    ∫ u in c..t, (1 + (t - u) ^ (-σ)) = (t - c) + (t - c) ^ (1 - σ) / (1 - σ) := by
  have hi : IntervalIntegrable (fun u => (t - u) ^ (-σ)) volume c t := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := t - t) (b := t - c)
      (r := -σ) (by linarith)).comp_sub_left t
    simpa using this.symm
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left (fun s => s ^ (-σ)) t,
    integral_rpow (Or.inl (by linarith)), sub_self,
    Real.zero_rpow (by linarith : -σ + 1 ≠ 0)]
  simp only [smul_eq_mul, mul_one, sub_zero]
  rw [show -σ + 1 = 1 - σ by ring]

theorem intervalIntegrable_sing {σ c t : ℝ} (hσ1 : σ < 1) :
    IntervalIntegrable (fun u => 1 + (t - u) ^ (-σ)) volume c t := by
  refine intervalIntegrable_const.add ?_
  have := (intervalIntegral.intervalIntegrable_rpow' (a := t - t) (b := t - c)
    (r := -σ) (by linarith)).comp_sub_left t
  simpa using this.symm

/-- A short time step making `A (h + h^{1-σ}/(1-σ)) ≤ 1/2`. -/
theorem exists_small {σ A : ℝ} (hσ1 : σ < 1) :
    ∃ δ > 0, ∀ h, 0 ≤ h → h < δ → A * (h + h ^ (1 - σ) / (1 - σ)) ≤ 1 / 2 := by
  have hc : ContinuousAt (fun h : ℝ => A * (h + h ^ (1 - σ) / (1 - σ))) 0 :=
    continuousAt_const.mul (continuousAt_id.add
      ((Real.continuousAt_rpow_const 0 (1 - σ) (Or.inr (by linarith))).div_const _))
  have h0 : (fun h : ℝ => A * (h + h ^ (1 - σ) / (1 - σ))) 0 = 0 := by
    simp [Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  have := hball (x := h) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hh]; exact hhδ)
  have h0' : A * (0 + (0 : ℝ) ^ (1 - σ) / (1 - σ)) = 0 := h0
  rw [h0', Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans this.le

end KineticRiesz.LaneA.LocalUniq
