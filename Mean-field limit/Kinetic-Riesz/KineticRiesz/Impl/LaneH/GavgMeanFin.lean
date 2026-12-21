module

public import KineticRiesz.Impl.LaneH.GavgMeanLim
public import Mathlib.Probability.UniformOn

/-! # Lane H checked helpers: lem:gavg chain, node G7 (the mean), part 5: bookkeeping leaves
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `measurable_restrictDensity`, `packet_continuous`: measurability of `c_η` and `G(u)`;
* `integral_G0_eq_map`, `lintegral_G0_eq`: `E p(v - U)` written over `law(U) = U_# G₀`;
* `lintegral_prod_uniformBool`: the average over the branch coin `b` (l.7787);
* `branch_real`: the final arithmetic `(1+δ)(main + err) ≤ (1+ε) f°` on `K_η`, where `f° ≥ m > 0`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem measurable_restrictDensity {q : Pos d → ℝ} (hq : Continuous q) (r : ℝ) :
    Measurable (restrictDensity r q) := by
  have e : restrictDensity r q = fun x =>
      (Metric.closedBall (0 : Pos d) r).indicator q x / restrictNorm r q :=
    funext (restrictDensity_eq r q)
  rw [e]
  exact (hq.measurable.indicator measurableSet_closedBall).div_const _

theorem packet_continuous {G : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (u : ℝ) : Continuous (G u) := by
  have ha : min u (-1) ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hb : (0 : ℝ) ≤ max u 1 := zero_le_one.trans (le_max_right _ _)
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) (G 0) (min u (-1)) (max u 1) G :=
    (hG _ _ ha hb).1.1
  have hu : u ∈ Icc (min u (-1)) (max u 1) := ⟨min_le_left _ _, le_max_left _ _⟩
  have := hf'.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := univ)
    (fun z _ => (show (u, z) ∈ Icc (min u (-1)) (max u 1) ×ˢ (univ : Set (Phase d)) from
      ⟨hu, mem_univ z⟩))
  exact (contDiffOn_univ.1 this).continuous

theorem integral_G0_eq_map {G0 : Phase d → ℝ} (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    {U : Phase d → Pos d} (hU : AEMeasurable U (densMeas G0)) {p : Pos d → ℝ} (hp : Continuous p)
    (v : Pos d) : ∫ w, p (v - U w) * G0 w = ∫ y, p (v - y) ∂((densMeas G0).map U) := by
  rw [integral_map (f := fun y => p (v - y)) hU
      (hp.comp (continuous_const.sub continuous_id)).aestronglyMeasurable, densMeas,
    integral_withDensity_eq_integral_toReal_smul hG0m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [ENNReal.toReal_ofReal (hG0nn w), smul_eq_mul, mul_comm]

theorem lintegral_G0_eq {G0 : Phase d → ℝ} (hG0m : Measurable G0)
    {U : Phase d → Pos d} (hU : AEMeasurable U (densMeas G0))
    [IsProbabilityMeasure ((densMeas G0).map U)] {F : Pos d → ℝ} (hF : Continuous F)
    (hFnn : ∀ y, 0 ≤ F y) {C : ℝ} (hFC : ∀ y, F y ≤ C) :
    ∫⁻ w, ENNReal.ofReal (G0 w) * ENNReal.ofReal (F (U w)) =
      ENNReal.ofReal (∫ y, F y ∂((densMeas G0).map U)) := by
  have hint : Integrable F ((densMeas G0).map U) :=
    (integrable_const C).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hFnn y)]; exact hFC y)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hFnn),
    lintegral_map' hF.measurable.ennreal_ofReal.aemeasurable hU]
  have hg : AEMeasurable (fun w => ENNReal.ofReal (F (U w))) (densMeas G0) :=
    hF.measurable.ennreal_ofReal.comp_aemeasurable hU
  unfold densMeas at hg ⊢
  rw [lintegral_withDensity_eq_lintegral_mul₀' hG0m.ennreal_ofReal.aemeasurable hg]
  rfl

theorem lintegral_prod_uniformBool {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [SFinite π]
    {F : Ω × Bool → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) =
      2⁻¹ * (∫⁻ ϖ, F (ϖ, true) ∂π + ∫⁻ ϖ, F (ϖ, false) ∂π) := by
  have hb : ∀ b : Bool, ProbabilityTheory.uniformOn (Set.univ : Set Bool) {b} = 2⁻¹ := fun b => by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_bool]
    norm_num
  rw [lintegral_prod _ hF.aemeasurable]
  simp only [lintegral_fintype, hb, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have hT : Measurable fun x : Ω => F (x, true) := hF.comp (measurable_id.prodMk measurable_const)
  have hFa : Measurable fun x : Ω => F (x, false) := hF.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_add_left (hT.mul_const _), lintegral_mul_const _ hT, lintegral_mul_const _ hFa]
  ring

/-- The final arithmetic of one branch (l.7834). -/
theorem branch_real {a P ωc ωp Zc Zp δ e m ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hZc : 0 < Zc) (hZp : 0 < Zp) (hZ : 1 / (Zc * Zp) ≤ 1 + ε / 8) 
    (hδ : δ ≤ ε / 8) (ha : 0 ≤ a + ωc) (hP : 0 ≤ P + ωp)
    (herr : (a + ωc) * (P + ωp) ≤ a * P + ε * m / 8) (he0 : 0 ≤ e) (he : e ≤ ε * m / 8) (hm : m ≤ a * P) :
    (1 + δ) * ((a + ωc) / Zc * ((P + ωp) / Zp) + e) ≤ (1 + ε) * (a * P) := by
  set X := a * P
  have hm0 : 0 ≤ ε * m / 8 := by
    have : 0 ≤ (a + ωc) * (P + ωp) := mul_nonneg ha hP
    by_contra h; push Not at h
    nlinarith
  have hX0 : 0 ≤ X := by
    have : 0 ≤ m := by nlinarith
    linarith
  have hεm : ε * m / 8 ≤ ε * X / 8 := by nlinarith
  have h1 : (a + ωc) / Zc * ((P + ωp) / Zp) = (a + ωc) * (P + ωp) * (1 / (Zc * Zp)) := by
    field_simp
  have h2 : (a + ωc) * (P + ωp) * (1 / (Zc * Zp)) ≤ (X + ε * X / 8) * (1 + ε / 8) :=
    mul_le_mul (by linarith) hZ (by positivity) (by nlinarith)
  have h3 : (a + ωc) / Zc * ((P + ωp) / Zp) + e ≤ (X + ε * X / 8) * (1 + ε / 8) + ε * X / 8 := by
    rw [h1]; linarith
  calc (1 + δ) * ((a + ωc) / Zc * ((P + ωp) / Zp) + e)
      ≤ (1 + ε / 8) * ((X + ε * X / 8) * (1 + ε / 8) + ε * X / 8) := by
        have h4 : 0 ≤ (a + ωc) / Zc * ((P + ωp) / Zp) + e := by
          rw [h1]
          have : 0 ≤ (a + ωc) * (P + ωp) * (1 / (Zc * Zp)) :=
            mul_nonneg (mul_nonneg ha hP) (by positivity)
          linarith
        exact mul_le_mul (by linarith) h3 h4 (by positivity)
    _ = X * ((1 + ε / 8) ^ 3 + (1 + ε / 8) * (ε / 8)) := by ring
    _ ≤ X * (1 + ε) := by
        refine mul_le_mul_of_nonneg_left ?_ hX0
        nlinarith [mul_pos hε hε]
    _ = (1 + ε) * X := by ring

end KineticRiesz.Impl.LaneH
