module

public import KineticRiesz.Impl.LaneO.Packet.FarKernel
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import KineticRiesz.Impl.LaneN.Packet.FarConvBoundS0
public import KineticRiesz.Impl.LaneM.Packet.RadialArith
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Lane O checked helper: lem:packet S-A6 (`far_assembly`), source l.7562-7577
Author: worker-O (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: Q (independent).
Statement of record: Workers/H/notes/P12_P16_SPLIT.txt item S-A6, AMENDED 4 (sha 2d4bfe43): the convolution `(D^k g₂) * b` is the Bochner
integral `x ↦ ∫ y, D^k g₂ y (b (x - y))`, and the conclusion exhibits it as GENUINE: for every `x` the integrand is `Integrable`, and the
norm bound is a bound on that Bochner integral. `g₂ = farPart s r` (Section0, `(1 - cut r) · g_s`).
Composition: S-A3 `far_kernel_bound` (LaneO.Packet.FarKernel, staged R282) gives smoothness of `g₂` and the kernel bound; a one-line adapter
(`K ‖z‖^(-s-k) 1_{r ≤ ‖z‖} = K · indicator {r ≤ ‖z‖} (‖·‖^(-s-k))`, case split on membership) turns it into the hypothesis `hA3` of lane N's
conditional S-A4 helper `far_conv_bound_of_farKernel` (LaneN.Packet.FarConvBoundS0, staged R292, 5da4160c), which gives
`K (β₁ + β ∫_{r ≤ ‖z‖ ≤ 1} ‖z‖^(-s-k))`; the annulus integral is the polar integral `d |B₁| ∫_r^1 v^(d-s-1-k) dv`; S-A5 `radial_arith`
(LaneM.Packet.RadialArith, staged R278) bounds it by `C r^(-σ)`. Integrability is NOT taken from any helper: `D^k g₂` is continuous (S-A3's
smoothness clause), `b` is measurable, bounded, supported in a ball, so `y ↦ b y • D^k g₂ (x - y)` is integrable. The change of variables
`y ↦ x - y` gives the plan's integrand `b (x - y) • D^k g₂ y`. Hypotheses: `0 < s` (S-A3), `0 < σ`, `s + 2 - d ≤ σ` (S-A5), `k ∈ {1,2}`;
`R` is fixed before `C` as in S-A4. No `s < d`, no `2 ≤ d` needed. (An earlier self-contained draft that re-proved N's estimate, written before
`farPart` was exposed, is kept as probes/FarAssembly_v1_selfcontained.lean.txt.) -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneO.Packet

open MeasureTheory Metric Set KineticRiesz KineticRiesz.Impl.LaneD.RegularAvg KineticRiesz.Impl.LaneN.Packet

variable {d : ℕ}

/-- Polar integral of a power over the annulus `{r ≤ ‖z‖ ≤ 1}`. -/
theorem annulus_integral_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (e : ℝ) :
    ∫ z in {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ‖z‖ ^ e =
      (d : ℝ) * volume.real (ball (0 : Pos d) 1) * ∫ v in r..1, v ^ ((d : ℝ) - 1 + e) := by
  have hS : {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} = (fun z : Pos d => ‖z‖) ⁻¹' Icc r 1 := by
    ext z
    simp [mem_Icc]
  have hmeas : MeasurableSet {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    rw [hS]
    exact measurableSet_Icc.preimage measurable_norm
  rw [← integral_indicator hmeas]
  have h1 : (fun z : Pos d => Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (fun z : Pos d => ‖z‖ ^ e) z) =
      fun z => (Icc r 1).indicator (fun t : ℝ => t ^ e) ‖z‖ := by
    funext z
    by_cases h : r ≤ ‖z‖ ∧ ‖z‖ ≤ 1
    · rw [indicator_of_mem (show z ∈ {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} from h),
        indicator_of_mem (show ‖z‖ ∈ Icc r 1 from h)]
    · rw [indicator_of_notMem (show z ∉ {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} from h),
        indicator_of_notMem (show ‖z‖ ∉ Icc r 1 from h)]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hz : ∀ z : Pos 0, z = 0 := fun z => Subsingleton.elim _ _
    have hempty : {z : Pos 0 | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h
      rw [hz z, norm_zero] at h
      linarith
    rw [hempty]
    simp
  · have : Nontrivial (Pos d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    rw [h1, integral_fun_norm_addHaar volume]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul, Measure.real]
    have heq : EqOn (fun y : ℝ => y ^ (d - 1) * (Icc r 1).indicator (fun t : ℝ => t ^ e) y)
        ((Icc r 1).indicator (fun y : ℝ => y ^ ((d : ℝ) - 1 + e))) (Ioi 0) := by
      intro y hy
      simp only [mem_Ioi] at hy
      by_cases hyI : y ∈ Icc r 1
      · beta_reduce
        rw [indicator_of_mem hyI, indicator_of_mem hyI, ← Real.rpow_natCast, ← Real.rpow_add hy,
          Nat.cast_sub hd, Nat.cast_one]
      · beta_reduce
        rw [indicator_of_notMem hyI, indicator_of_notMem hyI, mul_zero]
    have hIoi : Ioi (0 : ℝ) ∩ Icc r 1 = Icc r 1 := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Icc]
      exact ⟨fun h => h.2, fun h => ⟨hr.trans_le h.1, h⟩⟩
    have hint : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * (Icc r 1).indicator (fun t : ℝ => t ^ e) y =
        ∫ v in r..1, v ^ ((d : ℝ) - 1 + e) := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Icc, hIoi,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr1]
    rw [hint]
    ring

/-- A measurable bounded function supported in a ball, times a continuous vector-valued function, is integrable. -/
theorem integrable_smul_of_continuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Pos d → ℝ} (hb : Measurable b) {β R : ℝ} (hbβ : ∀ x, |b x| ≤ β)
    (hsupp : Function.support b ⊆ closedBall (0 : Pos d) R) {G : Pos d → F} (hG : Continuous G) :
    Integrable (fun y => b y • G y) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Pos d) R).exists_bound_of_continuousOn hG.continuousOn
  refine Integrable.mono' (g := Set.indicator (closedBall (0 : Pos d) R) (fun _ => β * M)) ?_ ?_ ?_
  · exact ((integrableOn_const (μ := volume) (measure_closedBall_lt_top).ne).integrable_indicator
      measurableSet_closedBall)
  · exact hb.aestronglyMeasurable.smul hG.aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ closedBall (0 : Pos d) R
    · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hbβ y) (hM y hy) (norm_nonneg _) ((abs_nonneg _).trans (hbβ y))
    · have hby : b y = 0 := by
        by_contra hne
        exact hy (hsupp (Function.mem_support.2 hne))
      rw [Set.indicator_of_notMem hy, hby]
      simp

/-- **S-A6 `far_assembly`** (amended statement: `Integrable` plus a genuine Bochner bound). For `k ∈ {1,2}`, `0 < s`, `σ > 0` with
`s + 2 - d ≤ σ`, and a fixed radius `R`, there is `C` such that for all `r ∈ (0,1]`, every measurable `b` with `|b| ≤ β`, `∫ |b| ≤ β₁` and
support in `closedBall 0 R`, and every `x`: the convolution integrand `y ↦ b (x - y) • D^k g₂ y` (with `g₂ = farPart s r = (1 - cut r) g_s`) is integrable
and `‖∫ y, b (x - y) • D^k g₂ y‖ ≤ C (β₁ + β) r^(-σ)`. -/
theorem far_assembly {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hσs : s + 2 - d ≤ σ) (R : ℝ) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ β β₁ : ℝ, ∀ b : Pos d → ℝ, Measurable b →
      (∀ x, |b x| ≤ β) → ∫ y, |b y| ≤ β₁ → Function.support b ⊆ closedBall (0 : Pos d) R →
      ∀ x : Pos d,
        Integrable (fun y => b (x - y) •
          iteratedFDeriv ℝ k (farPart s r) y) ∧
        ‖∫ y, b (x - y) •
          iteratedFDeriv ℝ k (farPart s r) y‖ ≤
          C * (β₁ + β) * r ^ (-σ) := by
  have hk12 : 1 ≤ k ∧ k ≤ 2 := by
    rcases hk with h | h <;> subst h <;> omega
  obtain ⟨K₃, hK₃0, hK₃⟩ := far_kernel_bound (d := d) hs k hk12.1 hk12.2
  -- the one-line adapter between S-A3's bound shape and the hypothesis `hA3` of N's S-A4 helper
  have hA3 : ∃ K : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ z : Pos d,
      ‖iteratedFDeriv ℝ k (farPart s r) z‖ ≤
        K * Set.indicator {z : Pos d | r ≤ ‖z‖} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) z := by
    refine ⟨K₃, fun r hr z => ?_⟩
    have h : ‖iteratedFDeriv ℝ k (farPart s r) z‖ ≤
        K₃ * ‖z‖ ^ (-s - (k : ℝ)) * Set.indicator {z : Pos d | r ≤ ‖z‖} (fun _ => (1 : ℝ)) z :=
      (hK₃ r hr.1 hr.2).2 z
    by_cases hz : r ≤ ‖z‖
    · rw [Set.indicator_of_mem (show z ∈ {z : Pos d | r ≤ ‖z‖} from hz)] at h ⊢
      simpa using h
    · rw [Set.indicator_of_notMem (show z ∉ {z : Pos d | r ≤ ‖z‖} from hz)] at h ⊢
      simpa using h
  obtain ⟨K, hK⟩ := far_conv_bound_of_farKernel s R k hk hs.le hA3
  obtain ⟨CA, hCA0, hCA⟩ := KineticRiesz.Impl.LaneM.Packet.radial_arith (d := d) hσ hσs hk
  have hc0 : 0 ≤ (d : ℝ) * volume.real (ball (0 : Pos d) 1) :=
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  refine ⟨max K 0 * max 1 ((d : ℝ) * volume.real (ball (0 : Pos d) 1) * CA),
    mul_nonneg (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _)), ?_⟩
  intro r hr0 hr1 β β₁ b hb hbβ hb1 hsupp x
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hbβ 0)
  have hβ₁ : 0 ≤ β₁ := (integral_nonneg fun y => abs_nonneg _).trans hb1
  obtain ⟨hsm, _⟩ := hK₃ r hr0 hr1
  have hsm' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (farPart s r) := hsm
  have hcont : Continuous
      (iteratedFDeriv ℝ k (farPart s r)) :=
    hsm'.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hint : Integrable (fun y : Pos d => b y •
      iteratedFDeriv ℝ k (farPart s r) (x - y)) :=
    integrable_smul_of_continuous hb hbβ hsupp (hcont.comp (continuous_const.sub continuous_id))
  have hconvI : ∫ y, b (x - y) •
      iteratedFDeriv ℝ k (farPart s r) y =
      ∫ y, b y • iteratedFDeriv ℝ k (farPart s r) (x - y) := by
    have h := integral_sub_left_eq_self (fun y : Pos d => b y •
      iteratedFDeriv ℝ k (farPart s r) (x - y)) volume x
    simp only [sub_sub_cancel] at h
    exact h
  refine ⟨?_, ?_⟩
  · have h := hint.comp_sub_left x
    simp only [sub_sub_cancel] at h
    exact h
  · rw [hconvI]
    have hN := hK r ⟨hr0, hr1⟩ β β₁ b hb hbβ hb1 hsupp x
    have hann := annulus_integral_eq (d := d) hr0 hr1 (-s - (k : ℝ))
    have hexp : (d : ℝ) - 1 + (-s - (k : ℝ)) = (d : ℝ) - s - 1 - k := by ring
    rw [hexp] at hann
    rw [hann] at hN
    set J : ℝ := ∫ v in r..1, v ^ ((d : ℝ) - s - 1 - k) with hJdef
    set c : ℝ := (d : ℝ) * volume.real (ball (0 : Pos d) 1) with hcdef
    have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hr1
      (fun v hv => Real.rpow_nonneg (hr0.le.trans hv.1) _)
    have hCAr := hCA r hr0 hr1
    have hpow0 : 0 ≤ r ^ ((d : ℝ) - s - k) := Real.rpow_nonneg hr0.le _
    have hJ : J ≤ CA * r ^ (-σ) := by linarith
    have hone : 1 ≤ r ^ (-σ) := KineticRiesz.Impl.LaneM.Packet.one_le_rpow_neg hσ hr0 hr1
    have hrp0 : 0 ≤ r ^ (-σ) := by linarith
    set M : ℝ := max 1 (c * CA) with hMdef
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : c * CA ≤ M := le_max_right _ _
    have h1 : β₁ ≤ M * β₁ * r ^ (-σ) :=
      calc β₁ = 1 * β₁ * 1 := by ring
        _ ≤ M * β₁ * r ^ (-σ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hM1 hβ₁) hone zero_le_one
            (mul_nonneg (le_trans zero_le_one hM1) hβ₁)
    have h2 : β * (c * J) ≤ M * β * r ^ (-σ) := by
      have hcJ : c * J ≤ c * (CA * r ^ (-σ)) := mul_le_mul_of_nonneg_left hJ hc0
      calc β * (c * J) ≤ β * (c * (CA * r ^ (-σ))) := mul_le_mul_of_nonneg_left hcJ hβ
        _ = β * (c * CA) * r ^ (-σ) := by ring
        _ ≤ β * M * r ^ (-σ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 hβ) hrp0
        _ = M * β * r ^ (-σ) := by ring
    have hsum : β₁ + β * (c * J) ≤ M * (β₁ + β) * r ^ (-σ) :=
      calc β₁ + β * (c * J) ≤ M * β₁ * r ^ (-σ) + M * β * r ^ (-σ) := add_le_add h1 h2
        _ = M * (β₁ + β) * r ^ (-σ) := by ring
    have hin0 : 0 ≤ β₁ + β * (c * J) := add_nonneg hβ₁ (mul_nonneg hβ (mul_nonneg hc0 hJ0))
    calc ‖∫ y, b y • iteratedFDeriv ℝ k (farPart s r) (x - y)‖
        ≤ K * (β₁ + β * (c * J)) := hN
      _ ≤ max K 0 * (β₁ + β * (c * J)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hin0
      _ ≤ max K 0 * (M * (β₁ + β) * r ^ (-σ)) := mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
      _ = max K 0 * M * (β₁ + β) * r ^ (-σ) := by ring

end KineticRiesz.Impl.LaneO.Packet

end
