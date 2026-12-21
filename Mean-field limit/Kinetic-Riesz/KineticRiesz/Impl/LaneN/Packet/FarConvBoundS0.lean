module

public import KineticRiesz.Impl.LaneN.Packet.Section0
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Impl.LaneD.RegularAvgCutoff
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # lem:packet S-A4 `far_conv_bound` (EASY), source l.7566-7571
Author: Lane N (Haiku 5.5, xhigh), 2026-12-15. Plan: Workers/H/notes/P12_P16_SPLIT.txt, item S-A4 (amendment 1 does not touch S-A4).
Statement (exact from the plan): for k in {1,2}, exists K such that for all r in (0,1], all measurable b with |b| <= beta,
`∫ |b| <= beta1` and `supp b ⊆ closedBall 0 R`, and all x,
  `‖∫ y, b y • D^k g₂ (x - y)‖ ≤ K (beta1 + beta * ∫_{r ≤ ‖z‖ ≤ 1} ‖z‖^(-s-k) dz)`,
where `g₂ = (1 - cut r) · g_s`, `g_s = rieszPotential s`.

CONDITIONAL HELPER (not a closure). The kernel bound is S-A3's output (owner O, not yet staged), taken as the explicitly named
hypothesis `hA3`. Only the norm bound of S-A3 is used; its smoothness clause is not needed here (the bound uses integrals of
bounded functions, not measurability of the kernel). The sign hypothesis `hs : 0 ≤ s` is the standing range `0 < s < d` of the
plan vocabulary; the bound is false for s < -k (the kernel then grows at infinity), so some sign hypothesis is necessary.
`far_conv_bound` itself is obtained by `far_conv_bound_of_farKernel` once S-A3 is staged and `hA3` is discharged. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

open MeasureTheory Metric Set

variable {d : ℕ}

/-- The annulus `{r ≤ ‖z‖ ≤ 1}` is compact, hence measurable. -/
theorem annulus_isClosed (r : ℝ) : IsClosed {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

/-- The annulus weight `‖z‖^(-s-k)` restricted to `{r ≤ ‖z‖ ≤ 1}` is integrable for `r > 0`. -/
theorem annulus_indicator_integrable (s : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
      (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ)))) := by
  have hcpt : IsCompact {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    (isCompact_closedBall (0 : Pos d) 1).of_isClosed_subset (annulus_isClosed r)
      (fun z hz => mem_closedBall_zero_iff.2 hz.2)
  rw [integrable_indicator_iff (annulus_isClosed r).measurableSet]
  refine ContinuousOn.integrableOn_compact hcpt ?_
  intro z hz
  have hz0 : ‖z‖ ≠ 0 := by
    intro h
    have h1 : r ≤ ‖z‖ := hz.1
    linarith
  exact ((continuous_norm.continuousAt).rpow_const (Or.inl hz0)).continuousWithinAt

/-- **S-A4 far_conv_bound (conditional on S-A3's kernel bound `hA3`).** -/
theorem far_conv_bound_of_farKernel (s R : ℝ) (k : ℕ) (_hk : k = 1 ∨ k = 2) (hs : 0 ≤ s)
    (hA3 : ∃ K : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ z : Pos d,
      ‖iteratedFDeriv ℝ k (farPart s r) z‖ ≤
        K * Set.indicator {z : Pos d | r ≤ ‖z‖} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) z) :
    ∃ K : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ β β₁ : ℝ, ∀ b : Pos d → ℝ, Measurable b →
      (∀ x, |b x| ≤ β) → ∫ y, |b y| ≤ β₁ → Function.support b ⊆ closedBall (0 : Pos d) R →
      ∀ x : Pos d, ‖∫ y, b y • iteratedFDeriv ℝ k (farPart s r) (x - y)‖ ≤
        K * (β₁ + β * ∫ z in {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ‖z‖ ^ (-s - (k : ℝ))) := by
  obtain ⟨K₃, hK₃⟩ := hA3
  refine ⟨max K₃ 0, fun r hr β β₁ b hb hbβ hb1 hsupp x => ?_⟩
  have hr0 : 0 < r := hr.1
  have hK0 : (0 : ℝ) ≤ max K₃ 0 := le_max_right _ _
  have hK3 : K₃ ≤ max K₃ 0 := le_max_left _ _
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  -- F z: the far indicator; A z: the annulus indicator
  have hF0 : ∀ z : Pos d,
      0 ≤ Set.indicator {z : Pos d | r ≤ ‖z‖} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) z :=
    fun z => Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z
  have hA0 : ∀ z : Pos d,
      0 ≤ Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) z :=
    fun z => Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z
  have hFA : ∀ z : Pos d,
      Set.indicator {z : Pos d | r ≤ ‖z‖} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) z ≤
        1 + Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) z := by
    intro z
    by_cases h1 : r ≤ ‖z‖
    · by_cases h2 : ‖z‖ ≤ 1
      · have hm : z ∈ {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := ⟨h1, h2⟩
        have hm1 : z ∈ {z : Pos d | r ≤ ‖z‖} := h1
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm]
        linarith [Real.rpow_nonneg (norm_nonneg z) (-s - (k : ℝ))]
      · have h2' : 1 ≤ ‖z‖ := le_of_lt (not_le.1 h2)
        have hnm : z ∉ {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := fun hm => h2 hm.2
        have hm1 : z ∈ {z : Pos d | r ≤ ‖z‖} := h1
        rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hnm]
        have hle := Real.rpow_le_one_of_one_le_of_nonpos h2' (show -s - (k : ℝ) ≤ 0 by linarith)
        linarith
    · have hnm1 : z ∉ {z : Pos d | r ≤ ‖z‖} := h1
      rw [Set.indicator_of_notMem hnm1]
      linarith [hA0 z]
  -- pointwise kernel bound: ‖D^k g₂ z‖ ≤ K (1 + A z), with K = max K₃ 0
  have hpt : ∀ z : Pos d, ‖iteratedFDeriv ℝ k (farPart s r) z‖ ≤
      max K₃ 0 * (1 + Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
        (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) z) := fun z =>
    (hK₃ r ⟨hr0, hr.2⟩ z).trans
      ((mul_le_mul_of_nonneg_right hK3 (hF0 z)).trans (mul_le_mul_of_nonneg_left (hFA z) hK0))
  -- integrability of |b| (bounded, supported in closedBall 0 R)
  have hbabs : Integrable (fun y : Pos d => |b y|) := by
    refine Integrable.mono' (g := Set.indicator (closedBall (0 : Pos d) R) (fun _ => β)) ?_ ?_ ?_
    · exact ((integrableOn_const (μ := volume) (measure_closedBall_lt_top).ne).integrable_indicator
        measurableSet_closedBall)
    · exact (continuous_abs.measurable.comp hb).aestronglyMeasurable
    · refine ae_of_all _ (fun y => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      by_cases hy : y ∈ closedBall (0 : Pos d) R
      · rw [Set.indicator_of_mem hy]
        exact hbβ y
      · have hby : b y = 0 := by
          by_contra hne
          exact hy (hsupp (Function.mem_support.2 hne))
        rw [Set.indicator_of_notMem hy, hby, abs_zero]
  -- integrability of the translated annulus weight
  have hAt : Integrable (fun y : Pos d =>
      Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y)) :=
    (annulus_indicator_integrable s k hr0).comp_sub_left x
  have hg_int : Integrable (fun y : Pos d =>
      max K₃ 0 * |b y| + max K₃ 0 * β * Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
        (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y)) :=
    (hbabs.const_mul _).add (hAt.const_mul _)
  -- pointwise domination of the integrand
  have hbound : ∀ y : Pos d, ‖b y • iteratedFDeriv ℝ k (farPart s r) (x - y)‖ ≤
      max K₃ 0 * |b y| + max K₃ 0 * β * Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
        (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y) := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    have hKA : 0 ≤ max K₃ 0 * Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
        (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y) := mul_nonneg hK0 (hA0 (x - y))
    have h1 : |b y| * ‖iteratedFDeriv ℝ k (farPart s r) (x - y)‖ ≤
        |b y| * (max K₃ 0 * (1 + Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
          (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y))) :=
      mul_le_mul_of_nonneg_left (hpt (x - y)) (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (hbβ y) hKA
    linarith [h1, h2, show |b y| * (max K₃ 0 * (1 + Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
          (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y))) =
        max K₃ 0 * |b y| + (max K₃ 0 * Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
          (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y)) * |b y| from by ring,
      show max K₃ 0 * β * Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
          (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y) =
        (max K₃ 0 * Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
          (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y)) * β from by ring]
  have hnorm : ‖∫ y, b y • iteratedFDeriv ℝ k (farPart s r) (x - y)‖ ≤
      ∫ y : Pos d, (max K₃ 0 * |b y| + max K₃ 0 * β * Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
        (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y)) :=
    norm_integral_le_of_norm_le hg_int (ae_of_all _ hbound)
  -- evaluate the integral of the domination
  have hsplit : ∫ y : Pos d, (max K₃ 0 * |b y| + max K₃ 0 * β * Set.indicator
        {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y)) =
      max K₃ 0 * (∫ y, |b y|) + max K₃ 0 * β * (∫ y : Pos d,
        Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y)) := by
    rw [integral_add (hbabs.const_mul _) (hAt.const_mul _), integral_const_mul, integral_const_mul]
  have htrans : ∫ y : Pos d,
      Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) (x - y) =
      ∫ z in {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ‖z‖ ^ (-s - (k : ℝ)) :=
    (integral_sub_left_eq_self (fun z : Pos d =>
        Set.indicator {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (fun z : Pos d => ‖z‖ ^ (-s - (k : ℝ))) z) volume x).trans
      (integral_indicator (annulus_isClosed r).measurableSet)
  have hKb : max K₃ 0 * ∫ y, |b y| ≤ max K₃ 0 * β₁ := mul_le_mul_of_nonneg_left hb1 hK0
  have hexp : max K₃ 0 * (β₁ + β * ∫ z in {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ‖z‖ ^ (-s - (k : ℝ))) =
      max K₃ 0 * β₁ + max K₃ 0 * β * ∫ z in {z : Pos d | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ‖z‖ ^ (-s - (k : ℝ)) := by
    ring
  rw [hsplit, htrans] at hnorm
  linarith [hnorm, hKb, hexp]

end KineticRiesz.Impl.LaneN.Packet

end
