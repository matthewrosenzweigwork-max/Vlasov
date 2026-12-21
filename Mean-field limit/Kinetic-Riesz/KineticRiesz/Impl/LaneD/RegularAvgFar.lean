module

public import KineticRiesz.Impl.LaneD.RegularAvgCutoff
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import KineticRiesz.Impl.LaneD.FieldPackage

/-!
# L3 (eq:regularavg), author A: decay, the kernel integral, and the far part

* `decayAll_of_pow`: `‖x‖^L ‖D^k ρ‖ ≤ C` for all `k, L` gives `DecayAll N ρ`;
* `kernel_int`: `∫ (nearOne β y + 1) |ρ(p - y)| dy ≤ B (∫ nearOne β + 1)`;
* `far_term`: integration by parts in `y`,
  `∫ g₂(y) Dρ(p - y) a dy = ∫ Dg₂(y) a ρ(p - y) dy`, hence
  `|∫ g₂(y) Dρ(p - y) a dy| ≤ C_f r^{-σ} ‖a‖ B (∫ nearOne + 1)`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.RegularAvg

open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneH

variable {d : ℕ}

theorem decayAll_of_pow {ρ : Pos d → ℝ} (hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρd : ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') (N : ℕ) :
    DecayAll (N : ℝ) ρ := by
  refine ⟨hρs, fun k => ?_⟩
  obtain ⟨C0, hC0⟩ := hρd k 0
  obtain ⟨C1, hC1⟩ := hρd k N
  refine ⟨2 ^ N * (C0 + C1), fun x => ?_⟩
  have h0 := hC0 x
  rw [pow_zero, one_mul] at h0
  have h1 := hC1 x
  have hp : 0 < (1 + ‖x‖) ^ N := pow_pos (by positivity) N
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
  have := KineticRiesz.Impl.LaneD.SpatialDecay.one_add_pow_le N (norm_nonneg x)
  have hD := norm_nonneg (iteratedFDeriv ℝ k ρ x)
  calc ‖iteratedFDeriv ℝ k ρ x‖ * (1 + ‖x‖) ^ N
      ≤ ‖iteratedFDeriv ℝ k ρ x‖ * (2 ^ N * (1 + ‖x‖ ^ N)) := mul_le_mul_of_nonneg_left this hD
    _ = 2 ^ N * (‖iteratedFDeriv ℝ k ρ x‖ + ‖x‖ ^ N * ‖iteratedFDeriv ℝ k ρ x‖) := by ring
    _ ≤ 2 ^ N * (C0 + C1) := by gcongr

theorem kernel_int (hd : 1 ≤ d) {β : ℝ} (hβ : β + 1 < d) {ρ : Pos d → ℝ} (hρc : Continuous ρ)
    (hρi : Integrable ρ) {B : ℝ} (hB : ∀ x, |ρ x| ≤ B) (hBi : ∫ x, |ρ x| ≤ B) (p : Pos d) :
    Integrable (fun y => (nearOne β y + 1) * |ρ (p - y)|) ∧
      ∫ y, (nearOne β y + 1) * |ρ (p - y)| ≤ B * ((∫ y, nearOne (d := d) β y) + 1) := by
  have hn := integrable_nearOne (d := d) hd hβ
  have hm : AEStronglyMeasurable (fun y => nearOne β y * |ρ (p - y)|) volume :=
    ((measurable_nearOne β).aestronglyMeasurable.mul
      (hρc.comp (continuous_const.sub continuous_id)).abs.aestronglyMeasurable)
  have h1 : Integrable (fun y => nearOne β y * |ρ (p - y)|) := by
    refine (hn.mul_const B).mono' hm (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nearOne_nonneg β y) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hB _) (nearOne_nonneg β y)
  have h2 : Integrable (fun y => |ρ (p - y)|) := (hρi.comp_sub_left p).abs
  have he : (fun y => (nearOne β y + 1) * |ρ (p - y)|) =
      fun y => nearOne β y * |ρ (p - y)| + |ρ (p - y)| := by
    funext y; ring
  rw [he]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2]
  have i1 : ∫ y, nearOne β y * |ρ (p - y)| ≤ ∫ y, nearOne β y * B :=
    integral_mono h1 (hn.mul_const B) fun y =>
      mul_le_mul_of_nonneg_left (hB _) (nearOne_nonneg β y)
  have i2 : ∫ y, |ρ (p - y)| = ∫ y, |ρ y| := integral_sub_left_eq_self (fun y => |ρ y|) volume p
  rw [integral_mul_const] at i1
  rw [i2]
  linarith

theorem hasFDerivAt_shift {ρ : Pos d → ℝ} (hρ : Differentiable ℝ ρ) (p y : Pos d) :
    HasFDerivAt (fun y => ρ (p - y)) ((fderiv ℝ ρ (p - y)).comp
      (-ContinuousLinearMap.id ℝ (Pos d))) y :=
  (hρ (p - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub p)

/-- The far part: integration by parts in `y` and its bound. -/
theorem far_term {s σ η r : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hη : 0 < η) (hη1 : η ≤ 1) (hα : s - σ + η + 1 < d) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) x‖ ≤ C)
    {ρ : Pos d → ℝ} (hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρd : ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C')
    {B : ℝ} (hB : ∀ x, |ρ x| ≤ B) (hBi : ∫ x, |ρ x| ≤ B) (a p : Pos d) :
    Integrable (fun y => (1 - cut r y) * rieszPotential s y * fderiv ℝ ρ (p - y) a) ∧
    |∫ y, (1 - cut r y) * rieszPotential s y * fderiv ℝ ρ (p - y) a| ≤
      (1 + 2 * (1 / s + 1 / η) * C) * r ^ (-σ) * ‖a‖ *
        (B * ((∫ y, nearOne (d := d) (s - σ + η) y) + 1)) := by
  have hd : 1 ≤ d := KineticRiesz.Impl.LaneD.FieldPackage.one_le_d hs
  have hs0 : 0 ≤ s := s_nonneg hs
  have hN : (d : ℝ) + 1 < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hdec := decayAll_of_pow hρs hρd (d + 2)
  have hρdiff : Differentiable ℝ ρ := hρs.differentiable (by simp)
  have hρc : Continuous ρ := hρdiff.continuous
  have hρi : Integrable ρ := hdec.integrable (by linarith)
  obtain ⟨C0, hC0'⟩ := hdec.bound
  obtain ⟨C1, hC1'⟩ := hdec.fderiv.bound
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  set g2 : Pos d → ℝ := fun y => (1 - cut r y) * rieszPotential s y with hg2
  have hcutc : Continuous (cut (d := d) r) :=
    (bump0 : ContDiffBump (0 : Pos d)).continuous.comp (continuous_const_smul r⁻¹)
  have hg2m : Measurable g2 :=
    ((measurable_const.sub hcutc.measurable).mul (measurable_rieszPotential s))
  have hg2le : ∀ y, |g2 y| ≤ c * (nearOne β y + (1 + ‖y‖)) := fun y => by
    simp only [hg2, abs_mul]
    have h1 : |1 - cut r y| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [cut_le_one r y])]; linarith [cut_nonneg r y]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hg y)
  have hint := integrable_abs_kernel_mul_weight hd hg2m hβ hc hg2le hN p
  have hdg2 : ∀ y, HasFDerivAt g2 (dfar s r y) y := hasFDerivAt_far s hr0
  have hfd : fderiv ℝ g2 = dfar s r := funext fun y => (hdg2 y).fderiv
  have hsh := hasFDerivAt_shift hρdiff p
  have hfs : ∀ y, fderiv ℝ (fun y => ρ (p - y)) y a = -(fderiv ℝ ρ (p - y) a) := fun y => by
    rw [(hsh y).fderiv]; simp
  -- integrability
  have i3 : Integrable (fun y => g2 y * ρ (p - y)) := by
    refine (hint.const_mul C0).mono'
      (hg2m.aestronglyMeasurable.mul (hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have := hC0' (p - y)
    rw [Real.norm_eq_abs] at this
    calc |g2 y| * |ρ (p - y)| ≤ |g2 y| * (C0 * (1 + ‖p - y‖) ^ (-((d + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have i2 : Integrable (fun y => g2 y * fderiv ℝ ρ (p - y) a) := by
    refine ((hint.const_mul (C1 * ‖a‖))).mono'
      (hg2m.aestronglyMeasurable.mul
        ((measurable_fderiv_apply_const ℝ ρ a).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |fderiv ℝ ρ (p - y) a| ≤ C1 * (1 + ‖p - y‖) ^ (-((d + 2 : ℕ) : ℝ)) * ‖a‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ ρ (p - y)).le_opNorm a).trans
        (mul_le_mul_of_nonneg_right (hC1' _) (norm_nonneg a))
    calc |g2 y| * |fderiv ℝ ρ (p - y) a| ≤
          |g2 y| * (C1 * (1 + ‖p - y‖) ^ (-((d + 2 : ℕ) : ℝ)) * ‖a‖) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by ring
  have hK := kernel_int hd hα hρc hρi hB hBi p
  set Cf := 1 + 2 * (1 / s + 1 / η) * C
  have hCf : 0 ≤ Cf := by positivity
  have hrσ : 0 ≤ r ^ (-σ) := Real.rpow_nonneg hr0.le _
  have hbd : ∀ y, |dfar s r y a * ρ (p - y)| ≤
      Cf * r ^ (-σ) * ‖a‖ * ((nearOne (s - σ + η) y + 1) * |ρ (p - y)|) := fun y => by
    rw [abs_mul, ← Real.norm_eq_abs (dfar s r y a)]
    have := norm_dfar_le hs0 hσ0 hσ1 hη hη1 hr0 hr1 hC0 hC y
    calc ‖dfar s r y a‖ * |ρ (p - y)| ≤ (‖dfar s r y‖ * ‖a‖) * |ρ (p - y)| :=
          mul_le_mul_of_nonneg_right ((dfar s r y).le_opNorm a) (abs_nonneg _)
      _ ≤ (Cf * r ^ (-σ) * (nearOne (s - σ + η) y + 1) * ‖a‖) * |ρ (p - y)| := by gcongr
      _ = _ := by ring
  have i1 : Integrable (fun y => dfar s r y a * ρ (p - y)) := by
    refine (hK.1.const_mul (Cf * r ^ (-σ) * ‖a‖)).mono' ?_
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hbd y)
    rw [← hfd]
    exact ((measurable_fderiv_apply_const ℝ g2 a).aestronglyMeasurable.mul
      (hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  -- integration by parts
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := g2) (g := fun y => ρ (p - y)) (v := a)
    (by rw [hfd]; exact i1)
    (by simp_rw [hfs]; simpa [mul_neg] using i2.neg)
    i3 (fun y _ => (hdg2 y).differentiableAt) (fun y _ => (hsh y).differentiableAt)
  simp_rw [hfs, hfd, mul_neg, integral_neg, neg_inj] at hibp
  refine ⟨i2, ?_⟩
  rw [hibp]
  calc |∫ y, dfar s r y a * ρ (p - y)| ≤ ∫ y, |dfar s r y a * ρ (p - y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, Cf * r ^ (-σ) * ‖a‖ * ((nearOne (s - σ + η) y + 1) * |ρ (p - y)|) :=
        integral_mono i1.abs (hK.1.const_mul _) hbd
    _ = Cf * r ^ (-σ) * ‖a‖ * ∫ y, (nearOne (s - σ + η) y + 1) * |ρ (p - y)| := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hK.2 (by positivity)

end KineticRiesz.Impl.LaneD.RegularAvg
