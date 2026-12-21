module

public import KineticRiesz.Impl.LaneD.PairMeas

/-!
# th:failure (i), I1-pos step F3 (part of Fi3b): the parameter law is carried by `Q'`

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (session 13, F3); route PRD-55,
binding note N4: only the premises of the I1-pos text are used (`π ≠ 0 → Kp`, `ϑ ≠ 0 → Ku`,
measurable `g`, the `ε`-cap condition, `2ε < 1`).

* `ae_mem_Q`: `∀ᵐ q ∂(pairParamLaw π ϑ g), q ∈ qParam s '' kSet d Kp Ku a b`, with `[a,b]` from
  `PairCompact.exists_Icc_pos`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairLaw

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.PairInverse
open KineticRiesz.Impl.LaneD.PairMeas

variable {d : ℕ}

theorem measurableSet_capm {g : Pos d → ℝ} (hg : Measurable g) :
    MeasurableSet {n : Pos d | ‖n‖ = 1 ∧ g n ≠ 0} :=
  (measurableSet_eq_fun measurable_norm measurable_const).inter
    (measurableSet_eq_fun hg measurable_const).compl

theorem ae_capLawm {g : Pos d → ℝ} (hg : Measurable g) :
    ∀ᵐ n ∂((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val), ‖n‖ = 1 ∧ g n ≠ 0 := by
  rw [ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_capm hg),
    ae_withDensity_iff (show Measurable fun n : sphere (0 : Pos d) 1 => ENNReal.ofReal (g n) from
      ENNReal.measurable_ofReal.comp (hg.comp measurable_subtype_coe))]
  refine Eventually.of_forall fun x hx => ⟨norm_eq_of_mem_sphere x, fun h => hx ?_⟩
  simp [h]

theorem ae_capLawm_srcS {g : Pos d → ℝ} (hg : Measurable g) :
    ∀ᵐ n ∂(((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val).map (srcS d)),
      ‖(srcS d).symm n‖ = 1 ∧ g ((srcS d).symm n) ≠ 0 := by
  have hm : MeasurableSet {n : Pos d | ‖(srcS d).symm n‖ = 1 ∧ g ((srcS d).symm n) ≠ 0} :=
    measurableSet_capm hg |>.preimage (srcS d).symm.continuous.measurable
  rw [ae_map_iff (srcS d).continuous.measurable.aemeasurable hm]
  filter_upwards [ae_capLawm hg] with n hn
  simpa using hn

theorem ae_mem_of_ne {f : ℝ → ℝ} (hf : Measurable f) {K : Set ℝ} (hK : ∀ x, f x ≠ 0 → x ∈ K) :
    ∀ᵐ x ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (f x)), x ∈ K := by
  rw [ae_withDensity_iff (show Measurable fun x : ℝ => ENNReal.ofReal (f x) from
    ENNReal.measurable_ofReal.comp hf)]
  refine Eventually.of_forall fun x hx => hK x fun h => hx ?_
  simp [h]

/-- **F3.** Under the I1-pos premises, the parameter law is carried by `Q' = qParam '' kSet`. -/
theorem ae_mem_Q {s : ℝ} (hs : 0 < s) {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} {ε : ℝ} {Kp Ku : Set ℝ}
    (hπ : Measurable π) (hϑ : Measurable ϑ) (hKp0 : Kp ⊆ Ioi 0)
    (hπK : ∀ x, π x ≠ 0 → x ∈ Kp) (hϑK : ∀ x, ϑ x ≠ 0 → x ∈ Ku) (hg : Measurable g)
    (hε : 2 * ε < 1)
    (hcap : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 →
      |inner ℝ a (srcS d b)| ≤ 2 * ε)
    {a b : ℝ} (hab : ∀ e, 0 < e → e < 1 → |Real.cos (2 * pairTheta s e)| ≤ 2 * ε → e ∈ Icc a b) :
    ∀ᵐ q ∂(pairParamLaw π ϑ g), q ∈ qParam s '' kSet d Kp Ku a b := by
  have h1 : ∀ᵐ q ∂(pairParamLaw π ϑ g), q.1 ∈ Kp := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_ne hπ hπK)
  have h2 : ∀ᵐ q ∂(pairParamLaw π ϑ g), ‖q.2.1‖ = 1 ∧ g q.2.1 ≠ 0 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm hg))
  have h3 : ∀ᵐ q ∂(pairParamLaw π ϑ g),
      ‖(srcS d).symm q.2.2.1‖ = 1 ∧ g ((srcS d).symm q.2.2.1) ≠ 0 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm_srcS hg)))
  have h4 : ∀ᵐ q ∂(pairParamLaw π ϑ g), q.2.2.2 ∈ Ku := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_mem_of_ne hϑ hϑK)))
  filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
  obtain ⟨hm, hgm⟩ := hq2
  obtain ⟨hn', hgn'⟩ := hq3
  have hS : srcS d ((srcS d).symm q.2.2.1) = q.2.2.1 := (srcS d).apply_symm_apply _
  have hpl : ‖q.2.2.1‖ = 1 := by rw [← hS, LinearIsometryEquiv.norm_map, hn']
  have hcq : |inner ℝ q.2.1 q.2.2.1| ≤ 2 * ε := by
    have := hcap q.2.1 ((srcS d).symm q.2.2.1) hm hn' hgm hgn'
    rwa [hS] at this
  obtain ⟨k, hk, hk1, hk2, hk3, hk4⟩ := PairCentralSpec.exists_pairParam (u₀ := q.2.2.2) hs.le
    (hKp0 hq1) hm hpl (hcq.trans_lt hε)
  have hcos : |Real.cos (2 * pairTheta s k.2.1)| ≤ 2 * ε := by
    have := PairCompact.inner_pairNMinus_pairNPlus s k hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2
    rw [hk2, hk3] at this
    rw [← abs_neg, ← this]
    exact hcq
  have he := hab k.2.1 (hk.2.1 hs).1 (hk.2.1 hs).2 hcos
  refine ⟨k, mem_kSet.2 ⟨hk1 ▸ hq1, he, hk.2.2.2.1, hk.2.2.2.2.1, hk4 ▸ hq4, hk.2.2.2.2.2⟩, ?_⟩
  simp only [qParam, hk1, hk2, hk3, hk4]

end KineticRiesz.Impl.LaneD.PairLaw
