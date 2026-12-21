module

public import KineticRiesz.Impl.LaneB.LemStatsD1
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.Analysis.MeanInequalities

/-!
# th:class TC-14 core (l.4540-4549), author A: vector eq:singlemoment for independent centered summands

For independent coordinates `Z_j ~ μ_j` and `Pos d`-valued maps `K_j`, each centered under `μ_j`, and `1 ≤ r ≤ 2`:
`E‖∑_{j ∈ A} K_j(Z_j)‖^r ≤ d^r 2^r ∑_{j ∈ A} E‖K_j‖^r`.
This is the first step of l.4543-4545 (conditionally on `Z_i`, the summands `k_ij(Z_i, Z_j)` are independent in `j` and
centered). The `Pos d` case is reduced to coordinates. Each coordinate uses B's staged scalar eq:singlemoment.

Provenance: `KineticRiesz.Impl.LaneB.LemStats.cond_singlemoment` (staged LemStatsD1.lean, sha b3476df2…, l.208).
It is reused unchanged. The constant `d^r` replaces the source's Hilbert-space constant `1` and is harmless for `≲`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem enorm_le_sum_coord {d : ℕ} (v : KineticRiesz.Pos d) : ‖v‖ₑ ≤ ∑ c, ‖v c‖ₑ := by
  have hle : ‖v‖ ≤ ∑ c, ‖v c‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun c _ => norm_nonneg _, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun c _ => norm_nonneg _
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (∑ c, ‖v c‖) := ENNReal.ofReal_le_ofReal hle
    _ = ∑ c, ‖v c‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun c _ => norm_nonneg _]
      simp only [ofReal_norm]

theorem lintegral_moment_sum_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ j, IsProbabilityMeasure (μ j)] {d : ℕ} (A : Finset ι)
    (K : ι → Ω → KineticRiesz.Pos d) (hKm : ∀ j, Measurable (K j))
    (hKi : ∀ j ∈ A, Integrable (K j) (μ j)) (hKc : ∀ j ∈ A, ∫ x, K j x ∂μ j = 0)
    (r : ℝ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    ∫⁻ Z, ‖∑ j ∈ A, K j (Z j)‖ₑ ^ r ∂Measure.pi μ ≤
      (d : ℝ≥0∞) ^ r * 2 ^ r * ∑ j ∈ A, ∫⁻ x, ‖K j x‖ₑ ^ r ∂μ j := by
  have hr0 : 0 ≤ r := by linarith
  -- one coordinate
  have hcoord : ∀ c : Fin d, ∫⁻ Z, ‖∑ j ∈ A, K j (Z j) c‖ₑ ^ r ∂Measure.pi μ ≤
      2 ^ r * ∑ j ∈ A, ∫⁻ x, ‖K j x‖ₑ ^ r ∂μ j := by
    intro c
    have hcm : ∀ j, Measurable fun x => K j x c := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp (hKm j)
    have h := KineticRiesz.Impl.LaneB.LemStats.cond_singlemoment μ A
      (fun j Z => K j (Z j) c) r hr1 hr2
      (fun j _ => ((hcm j).comp (measurable_pi_apply j)).aestronglyMeasurable)
      (fun j _ z z' hz _ => by simp only [hz])
      (fun j hj => Filter.Eventually.of_forall fun z => by
        simp only [Function.update_self]
        refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) c).integrable_comp (hKi j hj), ?_⟩
        have := (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm (hKi j hj)
        simp only [EuclideanSpace.coe_proj] at this
        rw [this, hKc j hj]; rfl)
    refine h.trans ?_
    gcongr with j hj
    have hpush : ∫⁻ Z, ‖K j (Z j) c‖ₑ ^ r ∂Measure.pi μ = ∫⁻ x, ‖K j x c‖ₑ ^ r ∂μ j := by
      rw [← (measurePreserving_eval μ j).map_eq,
        lintegral_map ((hcm j).enorm.pow_const r) (measurable_pi_apply j)]
    rw [hpush]
    refine lintegral_mono fun x => ?_
    gcongr
    have : ‖K j x c‖ ≤ ‖K j x‖ := PiLp.norm_apply_le (K j x) c
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal this
  calc ∫⁻ Z, ‖∑ j ∈ A, K j (Z j)‖ₑ ^ r ∂Measure.pi μ
      ≤ ∫⁻ Z, (d : ℝ≥0∞) ^ (r - 1) * ∑ c : Fin d, ‖∑ j ∈ A, K j (Z j) c‖ₑ ^ r ∂Measure.pi μ := by
        refine lintegral_mono fun Z => ?_
        calc ‖∑ j ∈ A, K j (Z j)‖ₑ ^ r ≤ (∑ c : Fin d, ‖(∑ j ∈ A, K j (Z j)) c‖ₑ) ^ r :=
              ENNReal.rpow_le_rpow (enorm_le_sum_coord _) hr0
          _ ≤ ((Finset.univ : Finset (Fin d)).card : ℝ≥0∞) ^ (r - 1) *
                ∑ c : Fin d, ‖(∑ j ∈ A, K j (Z j)) c‖ₑ ^ r :=
              ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
                (f := fun c : Fin d => ‖(∑ j ∈ A, K j (Z j)) c‖ₑ) hr1
          _ = (d : ℝ≥0∞) ^ (r - 1) * ∑ c : Fin d, ‖∑ j ∈ A, K j (Z j) c‖ₑ ^ r := by
              simp [WithLp.ofLp_sum, Finset.sum_apply]
    _ = (d : ℝ≥0∞) ^ (r - 1) * ∑ c : Fin d, ∫⁻ Z, ‖∑ j ∈ A, K j (Z j) c‖ₑ ^ r ∂Measure.pi μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => ?_),
          lintegral_finsetSum _ fun c _ => ?_]
        all_goals exact (Finset.measurable_sum _ fun j _ =>
          ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp
            ((hKm j).comp (measurable_pi_apply j)))).enorm.pow_const r
    _ ≤ (d : ℝ≥0∞) ^ (r - 1) * ∑ _c : Fin d, 2 ^ r * ∑ j ∈ A, ∫⁻ x, ‖K j x‖ₑ ^ r ∂μ j := by
        gcongr with c; exact hcoord c
    _ ≤ (d : ℝ≥0∞) ^ r * 2 ^ r * ∑ j ∈ A, ∫⁻ x, ‖K j x‖ₑ ^ r ∂μ j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; simp
        have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
        have e : (d : ℝ≥0∞) ^ (r - 1) * d = (d : ℝ≥0∞) ^ r := by
          conv_rhs => rw [show r = (r - 1) + 1 by ring]
          rw [ENNReal.rpow_add _ _ hd' (ENNReal.natCast_ne_top d), ENNReal.rpow_one]
        refine le_of_eq ?_
        calc (d : ℝ≥0∞) ^ (r - 1) * (d * (2 ^ r * ∑ j ∈ A, ∫⁻ x, ‖K j x‖ₑ ^ r ∂μ j))
            = ((d : ℝ≥0∞) ^ (r - 1) * d) * 2 ^ r * ∑ j ∈ A, ∫⁻ x, ‖K j x‖ₑ ^ r ∂μ j := by ring
          _ = _ := by rw [e]

end KineticRiesz.Impl.LaneA.ThClass
