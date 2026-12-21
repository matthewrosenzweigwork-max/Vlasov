module

public import KineticRiesz.Impl.LaneE.C4CutMass
public import KineticRiesz.Impl.LaneE.C4Unif

/-!
# th:main approximation chain, C4.2 node H2.boot B4 inputs: smallness of the transverse cut (source l.5374-5376)

* `cut_L1_le`: for a cutoff `0 ≤ B ≤ 1` and a probability density `F₀`, `∫ |B F₀ / m - F₀| ≤ 2 (1 - m)`, `m = ∫ B F₀`;
* `abs_inv_sub_one_le`: `1/2 ≤ m ≤ 1 ⇒ |m⁻¹ - 1| ≤ 2 (1 - m)`;
* `transCut_mass`: for the transverse cut, `m ≤ 1` and `1 - m ≤ C_m δ⁴` (C4CutMass.one_sub_cutMass_le), `C_m` independent of `δ`;
* `exists_eta_small`: the smallness hypothesis `hsmall` of C4Facts.cut_facts / C4Exit.exit_excl holds for all `m ≥ 1/2` and all
  `0 < η ≤ η₀` (`unifOmega` is monotone in `m⁻¹` and `= O(η^{1-(s+1)/d})`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open KineticRiesz.Impl.LaneA.LemEst
open scoped NNReal

variable {d : ℕ}

theorem cut_L1_le {F₀ B : Phase d → ℝ} (hF0 : ∀ z, 0 ≤ F₀ z) (hFi : Integrable F₀) (hint : ∫ z, F₀ z = 1)
    (hB0 : ∀ z, 0 ≤ B z) (hB1 : ∀ z, B z ≤ 1) (hBm : Measurable B) {m : ℝ} (hm : m = ∫ z, B z * F₀ z)
    (hm0 : 0 < m) : ∫ z, |B z * F₀ z / m - F₀ z| ≤ 2 * (1 - m) := by
  have hBFi : Integrable fun z => B z * F₀ z :=
    hFi.bdd_mul (c := 1) hBm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB0 z)]; exact hB1 z)
  have hpt : ∀ z, |B z * F₀ z / m - F₀ z| ≤ (m⁻¹ - 1) * (B z * F₀ z) + (F₀ z - B z * F₀ z) := by
    intro z
    have hBF : 0 ≤ B z * F₀ z := mul_nonneg (hB0 z) (hF0 z)
    have hBF' : B z * F₀ z ≤ F₀ z := by
      have := mul_le_mul_of_nonneg_right (hB1 z) (hF0 z); linarith
    have e : B z * F₀ z / m - F₀ z = (m⁻¹ - 1) * (B z * F₀ z) - (F₀ z - B z * F₀ z) := by
      field_simp; ring
    rw [e]
    have hm1 : m ≤ 1 := by
      rw [hm, ← hint]
      exact integral_mono hBFi hFi fun z => by
        have := mul_le_mul_of_nonneg_right (hB1 z) (hF0 z); linarith
    have hmi : 0 ≤ m⁻¹ - 1 := by
      rw [sub_nonneg]; exact one_le_inv₀ hm0 |>.2 hm1
    have h1 : 0 ≤ (m⁻¹ - 1) * (B z * F₀ z) := mul_nonneg hmi hBF
    have h2 : 0 ≤ F₀ z - B z * F₀ z := by linarith
    rw [abs_le]; constructor <;> linarith
  have hRi : Integrable fun z => (m⁻¹ - 1) * (B z * F₀ z) + (F₀ z - B z * F₀ z) :=
    (hBFi.const_mul _).add (hFi.sub hBFi)
  have hLi : Integrable fun z => |B z * F₀ z / m - F₀ z| :=
    ((hBFi.div_const m).sub hFi).abs
  calc ∫ z, |B z * F₀ z / m - F₀ z| ≤ ∫ z, ((m⁻¹ - 1) * (B z * F₀ z) + (F₀ z - B z * F₀ z)) :=
        integral_mono hLi hRi hpt
    _ = (m⁻¹ - 1) * m + (1 - m) := by
        have h1 : ∫ z, ((m⁻¹ - 1) * (B z * F₀ z) + (F₀ z - B z * F₀ z)) =
            (∫ z, (m⁻¹ - 1) * (B z * F₀ z)) + ∫ z, (F₀ z - B z * F₀ z) :=
          integral_add (hBFi.const_mul (m⁻¹ - 1)) (show Integrable (fun z => F₀ z - B z * F₀ z) from hFi.sub hBFi)
        have h2 : ∫ z, (F₀ z - B z * F₀ z) = (∫ z, F₀ z) - ∫ z, B z * F₀ z := integral_sub hFi hBFi
        rw [h1, h2, integral_const_mul, hint, ← hm]
    _ = 2 * (1 - m) := by field_simp; ring

theorem abs_inv_sub_one_le {m : ℝ} (hm : 1 / 2 ≤ m) (hm1 : m ≤ 1) : |m⁻¹ - 1| ≤ 2 * (1 - m) := by
  have hm0 : 0 < m := by linarith
  have h0 : 0 ≤ m⁻¹ - 1 := by rw [sub_nonneg]; exact (one_le_inv₀ hm0).2 hm1
  rw [abs_of_nonneg h0]
  have e : m⁻¹ - 1 = (1 - m) / m := by field_simp
  rw [e, div_le_iff₀ hm0]
  nlinarith

/-- Mass of the transverse cut: `m ≤ 1`, `1 - m ≤ C_m δ⁴`. -/
theorem transCut_mass {q : ℕ} (hq : 2 * q ≤ d) {F₀ : Phase d → ℝ} {R M : ℝ} (hR : 0 ≤ R)
    (hF0 : ∀ z, 0 ≤ F₀ z) (hM : ∀ z, F₀ z ≤ M) (hsupp : ∀ z, F₀ z ≠ 0 → ‖z‖ ≤ R)
    (hFi : Integrable F₀) (hint : ∫ z, F₀ z = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, transCut q hq δ z * F₀ z ≤ 1 ∧
      1 - ∫ z, transCut q hq δ z * F₀ z ≤ M * q * (16 * (2 * R) ^ (d - 2)) ^ 2 * δ ^ 4 := by
  have hBm : Measurable (transCut q hq δ) := (contDiff_transCut hq δ).continuous.measurable
  have hBFi : Integrable fun z => transCut q hq δ z * F₀ z :=
    hFi.bdd_mul (c := 1) hBm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (transCut_nonneg hq δ z)]; exact transCut_le_one hq δ z)
  refine ⟨?_, ?_⟩
  · rw [← hint]
    exact integral_mono hBFi hFi fun z => by
      have := mul_le_mul_of_nonneg_right (transCut_le_one hq δ z) (hF0 z); linarith
  · refine (one_sub_cutMass_le hq hδ hR hF0 hM hsupp hFi hint).trans_eq ?_
    ring

/-- The smallness hypothesis of C4Facts.cut_facts, uniformly for `m ≥ 1/2` and small `η`. -/
theorem exists_eta_small {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {M R T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (L K : ℝ≥0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ m : ℝ, 1 / 2 ≤ m → ∀ η : ℝ, 0 < η → η ≤ η₀ →
      Real.exp (K * T) * (T * (unifOmega d s m M R η * Real.exp (unifRate d s L K T R * T))) ≤ 1 / 2 := by
  have hd : (0 : ℝ) < d := by linarith
  set p : ℝ := 1 - (s + 1) / d with hp
  have hp0 : 0 < p := by
    rw [hp, sub_pos, div_lt_one hd]; exact hsd
  set W : ℝ := X5d.massConst d s (unifDens d (1 / 2) M R) with hW
  have hW0 : 0 ≤ W := X5d.massConst_nonneg hsd _
  set A : ℝ := Real.exp (K * T) * (T * Real.exp (unifRate d s L K T R * T)) with hA
  have hA0 : 0 ≤ A := by positivity
  set c : ℝ := 1 / (2 * (A * W + 1)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c ^ p⁻¹, Real.rpow_pos_of_pos hc0 _, fun m hm η hη hηc => ?_⟩
  have hm0 : 0 < m := by linarith
  -- monotonicity of unifOmega in m
  have hdens : unifDens d m M R ≤ unifDens d (1 / 2) M R := by
    unfold unifDens
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) (by positivity)
    have : m⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm
    nlinarith
  have hmass : X5d.massConst d s (unifDens d m M R) ≤ W := by
    have hc1 : 0 ≤ LaneA.ballConst d * 3 ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)) := by
      have h1 : 0 < (d : ℝ) - (s + 1) := by linarith
      have h2 : 0 ≤ LaneA.ballConst d := LaneA.ballConst_nonneg d
      positivity
    have hle : ((unifDens d m M R : ℝ≥0) : ℝ) ≤ ((unifDens d (1 / 2) M R : ℝ≥0) : ℝ) := by exact_mod_cast hdens
    rw [hW]
    unfold X5d.massConst
    nlinarith [mul_le_mul_of_nonneg_right hle hc1]
  have hηp : η ^ p ≤ c := by
    calc η ^ p ≤ (c ^ p⁻¹) ^ p := Real.rpow_le_rpow hη.le hηc hp0.le
      _ = c := Real.rpow_inv_rpow hc0.le hp0.ne'
  have hηp0 : 0 ≤ η ^ p := Real.rpow_nonneg hη.le _
  have hΩ : unifOmega d s m M R η ≤ W * c := by
    unfold unifOmega
    rw [← hp]
    exact mul_le_mul hmass hηp hηp0 hW0
  have hΩ0 : 0 ≤ unifOmega d s m M R η := by
    unfold unifOmega
    exact mul_nonneg (X5d.massConst_nonneg hsd _) (Real.rpow_nonneg hη.le _)
  have e : Real.exp (K * T) * (T * (unifOmega d s m M R η * Real.exp (unifRate d s L K T R * T))) =
      A * unifOmega d s m M R η := by rw [hA]; ring
  rw [e]
  calc A * unifOmega d s m M R η ≤ A * (W * c) := mul_le_mul_of_nonneg_left hΩ hA0
    _ = A * W / (2 * (A * W + 1)) := by rw [hc]; field_simp
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_nonneg hA0 hW0
        nlinarith

end KineticRiesz.Impl.LaneE.C4
