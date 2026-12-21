module

public import KineticRiesz.Impl.ManyAllowedPos
import all KineticRiesz.Impl.Deletion

/-!
# sec:many, `s > 0` (lane B): the allowed set for every constant `C₀ ≥ delC₀ M d`

`allowed_pos_cond_tendsto_one_ge` is `allowed_pos_cond_tendsto_one` (ManyAllowedPos) with the eq:count
constant universally quantified above the deletion constant: `∀ C₀ ≥ delC₀ M d`. The proof is the same
(`Deletion.pos_sep_bad_le` needs only `4 ≤ C₀` and `2e²M|B₁| ≤ C₀`). Consumers: th:failure (iii) and
F5, with the IsFailData clause `delC₀ (M/∫_{B(ρC/2)} rC) d ≤ δ.C₀` (REVIEW_IsFailData.md, N2a).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.ManyBalls

open MeasureTheory Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.Impl.Deletion
open scoped ENNReal

open ProbabilityTheory in
/-- Variant of `allowed_pos_cond_tendsto_one` for every constant `C₀ ≥ delC₀ M d` (l.6170-6188). -/
theorem allowed_pos_cond_tendsto_one_ge {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ) (hc : LaneH.IsProbDens c)
    (hp : LaneH.IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M) {ρC ρP : ℝ}
    (hcs : ∀ x, ρC < ‖x‖ → c x = 0) (hps : ∀ x, ρP < ‖x‖ → p x = 0)
    {s D : ℝ} (hs : 0 < s) (hD : 1 / (d : ℝ) < D) {m : ℕ} (hm : 1 ≤ m) :
    ∀ C₀ : ℝ, delC₀ M d ≤ C₀ → ∀ (R₀ r ρ₄ c₄ : ℝ),
      (∀ᶠ n : ℕ in atTop, 0 < Measure.pi (fun _ : Fin n => (LaneG.densLaw c).prod (LaneG.densLaw p))
          {ϖ | ∀ i l, i ≠ l → 8 * LaneG.sepB D (m * n) < ‖(ϖ i).1 - (ϖ l).1‖}) ∧
      Tendsto (fun n : ℕ =>
        (Measure.pi (fun _ : Fin n => (LaneG.densLaw c).prod (LaneG.densLaw p)))[|
            {ϖ | ∀ i l, i ≠ l → 8 * LaneG.sepB D (m * n) < ‖(ϖ i).1 - (ϖ l).1‖}]
          {ϖ | LaneG.IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c₄ m n (fun i => (ϖ i).1) (fun i => (ϖ i).2)})
        atTop (𝓝 1) := by
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  have hM0 : 0 ≤ M := (hc.1 0).trans (hM 0)
  set μ := (LaneG.densLaw c).prod (LaneG.densLaw p) with hμ
  intro C₀ hC₀ R₀ r ρ₄ c₄
  have hC₀4 : (4 : ℝ) ≤ C₀ := (le_max_left _ _).trans hC₀
  -- the eventual smallness `L q ≤ 1/2`, read at `n = k + 1`
  have hev : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (sepQ M d (LaneG.sepB D (m * (k + 1)))) ≤ 2⁻¹ := by
    filter_upwards [eventually_sepQ_sepB_le hd hm hM0 hD] with k hk
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ofReal_half]
    exact ENNReal.ofReal_le_ofReal hk
  have hq : ∀ (B : ℝ), 0 ≤ B → ∀ x : Pos d × Pos d,
      μ {y | ‖y.1 - x.1‖ ≤ 8 * B} ≤ ENNReal.ofReal (sepQ M d B) := by
    intro B hB x
    refine (densLaw_prod_near_le c p hp hM (8 * B) x).trans ?_
    rw [volume_closedBall_pos_eq hd x.1 (by positivity), ← ENNReal.ofReal_mul hM0, sepQ]
  -- positivity of the separation event
  have hpos : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (sepQ M d (LaneG.sepB D (m * (k + 1)))) ≤ 2⁻¹ →
      Measure.pi (fun _ : Fin (k + 1) => μ)
        (sepSet Prod.fst (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1))) ≠ 0 := by
    intro k hk
    exact sep_ne_zero _ measurable_fst _ _
      (hq _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (hk.trans_lt (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
  -- the conditional lower bound `1 - 2/L²`
  have hlow : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (sepQ M d (LaneG.sepB D (m * (k + 1)))) ≤ 2⁻¹ →
      1 - ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        (Measure.pi (fun _ : Fin (k + 1) => μ))[|
            sepSet Prod.fst (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1))]
          {ϖ | LaneG.IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c₄ m (k + 1)
            (fun i => (ϖ i).1) (fun i => (ϖ i).2)} := by
    intro k hk
    set π := Measure.pi (fun _ : Fin (k + 1) => μ)
    set S := sepSet (Prod.fst : Pos d × Pos d → Pos d) (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1))
    set A := {ϖ : Fin (k + 1) → Pos d × Pos d | LaneG.IsAllowedCenters d s D ρC ρP C₀ R₀
      r ρ₄ c₄ m (k + 1) (fun i => (ϖ i).1) (fun i => (ϖ i).2)}
    set Bad := {ϖ : Fin (k + 1) → Pos d × Pos d | ∃ i R, 0 ≤ R ∧ C₀ *
      (((k + 1 : ℕ) : ℝ) * R ^ d + Real.log (k + 1 : ℕ)) <
        ((Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R)).card : ℝ)}
    have hSm : MeasurableSet S := measurableSet_sepSet measurable_fst _ _
    have hB0 : 0 ≤ LaneG.sepB D (m * (k + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hbad : π (S ∩ Bad) ≤ ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2) * π S :=
      pos_sep_bad_le hd c p hc hp hM0 hM hC₀4 ((le_max_right _ _).trans hC₀) (by positivity) k hk
    have hsupp := pi_ae_supp (k + 1) hcs hps
    have hcover : π S ≤ π (S ∩ A) + π (S ∩ Bad) := by
      calc π S ≤ π ((S ∩ A) ∪ (S ∩ Bad)) := by
            refine measure_mono_ae ?_
            filter_upwards [hsupp] with ϖ hϖ hS
            by_cases hb : ϖ ∈ Bad
            · exact Or.inr ⟨hS, hb⟩
            · exact Or.inl ⟨hS, allowed_of_sep_good hm hs (by linarith) hS hϖ hb⟩
        _ ≤ π (S ∩ A) + π (S ∩ Bad) := measure_union_le _ _
    have hS0 : π S ≠ 0 := hpos k hk
    have hSt : π S ≠ ⊤ := measure_ne_top _ _
    set a := ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2)
    have h1 : (1 - a) * π S ≤ π (S ∩ A) := by
      rw [ENNReal.sub_mul (fun _ _ => hSt), one_mul, tsub_le_iff_right]
      exact hcover.trans (by gcongr)
    rw [cond_apply hSm]
    calc 1 - a = (π S)⁻¹ * ((1 - a) * π S) := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hS0 hSt, mul_one]
      _ ≤ (π S)⁻¹ * π (S ∩ A) := by gcongr
  refine ⟨?_, ?_⟩
  · refine eventually_of_succ ?_
    filter_upwards [hev] with k hk
    exact pos_iff_ne_zero.2 (hpos k hk)
  · have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hL : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact hL.const_div_atTop 2
    have hlim : Tendsto (fun k : ℕ => 1 - ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 1) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with k hk
      exact hlow k hk
    · filter_upwards [hev] with k hk
      have : IsFiniteMeasure ((Measure.pi (fun _ : Fin (k + 1) => μ))[|
          sepSet Prod.fst (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1))]) := inferInstance
      have hP := cond_isProbabilityMeasure_of_finite (hpos k hk) (measure_ne_top _ _)
      exact prob_le_one


end KineticRiesz.Impl.ManyBalls
