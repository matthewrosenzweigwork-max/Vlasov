module

public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Impl.LaneD.RegularAvgCutoff
public import KineticRiesz.Impl.LaneA.RieszUniqOsgood
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# lem:packet item S-A1 (`near_sup`), lane M

For `0 < s < d` the near part `cut r * g_s` of the Riesz potential `g_s = rieszPotential s` is
uniformly integrable against a bounded kernel: there is `K ≥ 0` (depending only on `d` and `s`) with
`∫ cut r y * g_s y * |b (x - y)| dy ≤ K * β * r^(d - s)` for every `r > 0`, every measurable `b` with
`|b| ≤ β`, and every `x`. The statement also records integrability of the integrand (integral convention
of P12_P16_SPLIT section 0, amendment 1), proved by domination with the same profile.

Proof. `0 ≤ cut r ≤ 1` and `cut r y = 0` for `2 r ≤ ‖y‖`, so the integrand is at most
`β * ((1/s) * P(‖y‖))` with the radial profile `P t = t^(-s)` on `t ≤ 2 r` and `0` beyond. The integral of
`P ‖·‖` is the polar integral `d |B_1| (2r)^(d-s) / (d-s)` (`integral_fun_norm_addHaar` and the staged
`radial_near`), and `(2 r)^(d-s) = 2^(d-s) r^(d-s)`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneM.Packet

open MeasureTheory Set Metric
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneD.RegularAvg

variable {d : ℕ}

/-- Radial profile `t ↦ t^(-s)` on `t ≤ 2 r` and `0` beyond (the support of the cutoff). -/
noncomputable def nearSupProfile (s r t : ℝ) : ℝ := if t ≤ 2 * r then t ^ (-s) else 0

theorem rieszPotential_eq_of_pos {s : ℝ} (hs : 0 < s) (y : Pos d) :
    rieszPotential s y = ‖y‖ ^ (-s) / s := by
  unfold rieszPotential
  simp [hs.ne']

theorem rieszPotential_nonneg {s : ℝ} (hs : 0 < s) (y : Pos d) : 0 ≤ rieszPotential s y := by
  rw [rieszPotential_eq_of_pos hs]
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le

/-- Pointwise domination of the integrand by `β (1/s) P(‖y‖)`. -/
theorem integrand_le {s r β : ℝ} (hs : 0 < s) (hr : 0 < r) {b : Pos d → ℝ}
    (hb : ∀ z, |b z| ≤ β) (x y : Pos d) :
    cut r y * rieszPotential s y * |b (x - y)| ≤ β * ((1 / s) * nearSupProfile s r ‖y‖) := by
  rcases le_or_gt ‖y‖ (2 * r) with h | h
  · have hprof : nearSupProfile s r ‖y‖ = ‖y‖ ^ (-s) := by simp [nearSupProfile, h]
    have hg : 0 ≤ ‖y‖ ^ (-s) / s := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le
    rw [hprof, rieszPotential_eq_of_pos hs]
    calc cut r y * (‖y‖ ^ (-s) / s) * |b (x - y)|
        ≤ 1 * (‖y‖ ^ (-s) / s) * β :=
          mul_le_mul (mul_le_mul_of_nonneg_right (cut_le_one r y) hg) (hb _)
            (abs_nonneg _) (by rw [one_mul]; exact hg)
      _ = β * ((1 / s) * ‖y‖ ^ (-s)) := by ring
  · have hc : cut r y = 0 := cut_eq_zero hr h.le
    have hprof : nearSupProfile s r ‖y‖ = 0 := by simp [nearSupProfile, not_le.2 h]
    rw [hc, hprof]
    simp

theorem near_sup {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → ∀ (β : ℝ) (b : Pos d → ℝ), Measurable b →
      (∀ z, |b z| ≤ β) → ∀ x : Pos d,
        Integrable (fun y => cut r y * rieszPotential s y * |b (x - y)|) ∧
        ∫ y, cut r y * rieszPotential s y * |b (x - y)| ≤
          K * β * r ^ ((d : ℝ) - s) := by
  have hdpos : (0 : ℝ) < d := hs.trans hsd
  have hd : 1 ≤ d := by
    have : 0 < d := by exact_mod_cast hdpos
    omega
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hds : 0 < (d : ℝ) - s := by linarith
  refine ⟨(d : ℝ) * volume.real (ball (0 : Pos d) 1) * 2 ^ ((d : ℝ) - s) / (s * ((d : ℝ) - s)),
    ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (Real.rpow_nonneg zero_le_two _)) (mul_nonneg hs.le hds.le)
  intro r hr β b hbm hb x
  have hr2 : 0 < 2 * r := by linarith
  obtain ⟨hI, hv⟩ := radial_near hd (b := 2 * r) (β := s) hr2 hsd
  -- the radial profile is integrable on `Pos d`
  have hprof_int : Integrable (fun y : Pos d => nearSupProfile s r ‖y‖) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (Pos d)) (f := nearSupProfile s r)).2 ?_
    simpa [finrank_euclideanSpace_fin, smul_eq_mul, nearSupProfile] using hI
  -- its integral is the polar integral
  have hprof_val : ∫ y : Pos d, nearSupProfile s r ‖y‖ =
      (d : ℝ) * volume.real (ball (0 : Pos d) 1) * ((2 * r) ^ ((d : ℝ) - s) / ((d : ℝ) - s)) := by
    rw [integral_fun_norm_addHaar (volume : Measure (Pos d)) (nearSupProfile s r)]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul, nearSupProfile]
    rw [hv]
    ring
  have hdom : Integrable (fun y : Pos d => β * ((1 / s) * nearSupProfile s r ‖y‖)) :=
    (hprof_int.const_mul (1 / s)).const_mul β
  have hcut : Continuous (cut (d := d) r) :=
    continuous_iff_continuousAt.2 fun y => (hasFDerivAt_cut r y).continuousAt
  have hgm : Measurable (fun y : Pos d => rieszPotential s y) := by
    have hfun : (fun y : Pos d => rieszPotential s y) = fun y => ‖y‖ ^ (-s) / s :=
      funext (rieszPotential_eq_of_pos hs)
    rw [hfun]
    exact (measurable_norm.pow_const _).div_const _
  have hbm2 : Measurable (fun y : Pos d => b (x - y)) :=
    hbm.comp (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable
      (fun y : Pos d => cut r y * rieszPotential s y * |b (x - y)|) volume :=
    ((hcut.measurable.mul hgm).mul (continuous_abs.measurable.comp hbm2)).aestronglyMeasurable
  have hnn : ∀ y : Pos d, 0 ≤ cut r y * rieszPotential s y * |b (x - y)| := fun y =>
    mul_nonneg (mul_nonneg (cut_nonneg r y) (rieszPotential_nonneg hs y)) (abs_nonneg _)
  have hint : Integrable (fun y : Pos d => cut r y * rieszPotential s y * |b (x - y)|) := by
    refine Integrable.mono' hdom hmeas (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hnn y)]
    exact integrand_le hs hr hb x y
  refine ⟨hint, ?_⟩
  calc ∫ y, cut r y * rieszPotential s y * |b (x - y)|
      ≤ ∫ y, β * ((1 / s) * nearSupProfile s r ‖y‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) hdom
          (ae_of_all _ fun y => integrand_le hs hr hb x y)
        exact mul_nonneg (mul_nonneg (cut_nonneg r y) (rieszPotential_nonneg hs y))
          (abs_nonneg _)
    _ = β * ((1 / s) * ∫ y : Pos d, nearSupProfile s r ‖y‖) := by
        rw [integral_const_mul, integral_const_mul]
    _ = ((d : ℝ) * volume.real (ball (0 : Pos d) 1) * 2 ^ ((d : ℝ) - s) / (s * ((d : ℝ) - s))) *
          β * r ^ ((d : ℝ) - s) := by
        rw [hprof_val, Real.mul_rpow (by norm_num) hr.le]
        have hs0 : s ≠ 0 := hs.ne'
        have hds0 : (d : ℝ) - s ≠ 0 := hds.ne'
        field_simp

end KineticRiesz.Impl.LaneM.Packet

end
