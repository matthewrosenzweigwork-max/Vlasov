module

public import KineticRiesz.Impl.LaneH.Clouds
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Lane H checked helpers: lem:gavg chain, shape-independent leaves of G6/G7 (l.7786-7830)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `continuous_fCirc`, `exists_pos_le_fCirc`: `f°` is continuous, so it has a positive minimum on the compact
  `K_η ⊆ {f° > 0}` ("the minimum on `K_η`", l.7859-7860; `min_{K_η} f°`, l.7831).
* `lintegral_closedBall_scaled_le`: the averaged error term
  `ε_L ℓ^{-d} ∫_{|S_u x - y| ≤ Cℓ} c_η(y) dy ≤ C_{η,A} ε_L` (l.7812-7816).
* `isCompact_Keta`, `Keta_subset_pos`: compact kind, `K_η = {|x| ≤ 1-η/2, dist(v, D₋) ≤ 1-η/2} ⋐ {f° > 0}`
  (l.7786-7790) with `D₋` taken as the (closed) support of `law(U₋)`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology Set KineticRiesz KineticRiesz.LaneH
open scoped ENNReal NNReal

variable {d : ℕ} {c p : Pos d → ℝ} {G0 : Phase d → ℝ} {Um : Phase d → Pos d}

/-- `f°` is continuous (continuous `c, p`, `p` bounded, finite law of `U₋`). -/
theorem continuous_fCirc (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) [IsFiniteMeasure ((densMeas G0).map Um)]
    (hcc : Continuous c) (hpc : Continuous p) {C : ℝ} (hpb : ∀ y, |p y| ≤ C) :
    Continuous (fCirc c p G0 Um) := by
  have he : fCirc c p G0 Um = fun z => c z.1 * ∫ u, p (z.2 - u) ∂((densMeas G0).map Um) :=
    funext (fCirc_eq hG0m hG0nn hU hpc)
  rw [he]
  refine (hcc.comp continuous_fst).mul ?_
  refine (continuous_of_dominated (μ := (densMeas G0).map Um) (F := fun (v : Pos d) u => p (v - u))
    (bound := fun _ => C) (fun v => ?_) (fun v => ?_)
    (integrable_const C) (ae_of_all _ fun u => ?_)).comp continuous_snd
  · exact (hpc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hpb _
  · exact hpc.comp (continuous_id.sub continuous_const)

/-- A positive lower bound of `f°` on a compact subset of `{f° > 0}`. -/
theorem exists_pos_le_fCirc (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) [IsFiniteMeasure ((densMeas G0).map Um)]
    (hcc : Continuous c) (hpc : Continuous p) {C : ℝ} (hpb : ∀ y, |p y| ≤ C)
    {K : Set (Phase d)} (hK : IsCompact K) (hKpos : K ⊆ {z | 0 < fCirc c p G0 Um z}) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K, m ≤ fCirc c p G0 Um z := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn h
    (continuous_fCirc hG0m hG0nn hU hcc hpc hpb).continuousOn
  exact ⟨_, hKpos hz₀, fun z hz => hmin hz⟩

/-- The scaled ball average (l.7812-7816): for `q ≤ M`, `ℓ > 0`, `C ≥ 0`,
`ℓ^{-d} ∫_{B(x, Cℓ)} q ≤ M C^d |B(0,1)|`, uniformly in the center `x`. -/
theorem lintegral_closedBall_scaled_le {q : Pos d → ℝ} {M : ℝ} (hq : ∀ y, q y ≤ M)
    {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 ≤ C) (x : Pos d) :
    ENNReal.ofReal (ℓ ^ (-(d : ℝ))) * ∫⁻ y in Metric.closedBall x (C * ℓ), ENNReal.ofReal (q y)
      ≤ ENNReal.ofReal M * ENNReal.ofReal (C ^ d) * volume (Metric.closedBall (0 : Pos d) 1) := by
  have h1 : ∫⁻ y in Metric.closedBall x (C * ℓ), ENNReal.ofReal (q y)
      ≤ ENNReal.ofReal M * volume (Metric.closedBall x (C * ℓ)) := by
    calc ∫⁻ y in Metric.closedBall x (C * ℓ), ENNReal.ofReal (q y)
        ≤ ∫⁻ _ in Metric.closedBall x (C * ℓ), ENNReal.ofReal M :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hq y)
      _ = ENNReal.ofReal M * volume (Metric.closedBall x (C * ℓ)) := by
          rw [setLIntegral_const]
  have hvol : volume (Metric.closedBall x (C * ℓ))
      = ENNReal.ofReal ((C * ℓ) ^ d) * volume (Metric.closedBall (0 : Pos d) 1) := by
    rw [Measure.addHaar_closedBall' _ _ (mul_nonneg hC hℓ.le), finrank_euclideanSpace_fin]
  have hpow : ℓ ^ (-(d : ℝ)) * (C * ℓ) ^ d = C ^ d := by
    rw [mul_pow, Real.rpow_neg hℓ.le, Real.rpow_natCast, mul_comm (C ^ d), ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hℓ d).ne', one_mul]
  calc ENNReal.ofReal (ℓ ^ (-(d : ℝ))) * ∫⁻ y in Metric.closedBall x (C * ℓ), ENNReal.ofReal (q y)
      ≤ ENNReal.ofReal (ℓ ^ (-(d : ℝ))) *
          (ENNReal.ofReal M * (ENNReal.ofReal ((C * ℓ) ^ d) *
            volume (Metric.closedBall (0 : Pos d) 1))) := by
        rw [← hvol]; gcongr
    _ = ENNReal.ofReal M * (ENNReal.ofReal (ℓ ^ (-(d : ℝ))) * ENNReal.ofReal ((C * ℓ) ^ d)) *
          volume (Metric.closedBall (0 : Pos d) 1) := by ring
    _ = ENNReal.ofReal M * ENNReal.ofReal (C ^ d) * volume (Metric.closedBall (0 : Pos d) 1) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hℓ.le _), hpow]

/-- The support of `law(U₋)` is compact once `law(U₋)` is carried by a closed ball. -/
theorem isCompact_support_of_ae_closedBall (μ : Measure (Pos d)) {M : ℝ}
    (hM : μ (Metric.closedBall (0 : Pos d) M)ᶜ = 0) : IsCompact μ.support :=
  (isCompact_closedBall (0 : Pos d) M).of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed Metric.isClosed_closedBall (compl_mem_ae_iff.mp (by
      rw [compl_compl]; exact hM)))

/-- Compact kind: `K_η` is compact. -/
theorem isCompact_Keta (μ : Measure (Pos d)) {M : ℝ}
    (hM : μ (Metric.closedBall (0 : Pos d) M)ᶜ = 0) (r : ℝ) :
    IsCompact (Metric.closedBall (0 : Pos d) r ×ˢ Metric.cthickening r μ.support) :=
  (isCompact_closedBall _ _).prod (isCompact_support_of_ae_closedBall μ hM).cthickening

/-- Compact kind: `K_η ⊆ {f° > 0}` for `r = 1 - η/2 < 1` (l.7786-7790). -/
theorem Keta_subset_pos (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) [IsFiniteMeasure ((densMeas G0).map Um)]
    (hcpos : ∀ x : Pos d, ‖x‖ < 1 → 0 < c x)
    (hpc : Continuous p) (hpnn : ∀ y, 0 ≤ p y) (hpb : ∃ C, ∀ y, p y ≤ C)
    (hpp : ∀ y, ‖y‖ < 1 → 0 < p y) {M : ℝ}
    (hM : (densMeas G0).map Um (Metric.closedBall (0 : Pos d) M)ᶜ = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Metric.closedBall (0 : Pos d) r ×ˢ Metric.cthickening r ((densMeas G0).map Um).support ⊆
      {z | 0 < fCirc c p G0 Um z} := by
  rintro ⟨x, v⟩ ⟨hx, hv⟩
  rw [(isCompact_support_of_ae_closedBall _ hM).cthickening_eq_biUnion_closedBall hr0] at hv
  obtain ⟨u, hu, hvu⟩ := Set.mem_iUnion₂.mp hv
  have hcx : 0 < c x := hcpos x (by
    rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith)
  refine fCirc_pos hG0m hG0nn hU hpc hpnn hpb hpp hcx ?_
  refine (Measure.mem_support_iff_forall u).mp hu _ (Metric.isOpen_ball.mem_nhds ?_)
  rw [Metric.mem_closedBall] at hvu
  rw [Metric.mem_ball, dist_comm]
  linarith

end KineticRiesz.Impl.LaneH
