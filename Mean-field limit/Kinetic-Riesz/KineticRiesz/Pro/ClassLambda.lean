module

public import KineticRiesz.Pro.ClassMoment
public import KineticRiesz.Pro.ClassLambdaPair

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF
variable {d q n : ℕ} {hq : 2 * q ≤ d} {b r : ℝ}

lemma moment_with_scale {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X → ℝ≥0∞) (hg : Measurable g) (hr : 1 ≤ r)
    (hn : 0 < n) (a : ℝ) {C : ℝ≥0∞} (h : ∫⁻ x, g x ^ r ∂μ ≤ (n : ℝ≥0∞) ^ (a * r) * C) :
    ∫⁻ x, g x ∂μ ≤ (n : ℝ≥0∞) ^ a * (1 + C) := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin := ENNReal.natCast_ne_top n
  have hmul : (n : ℝ≥0∞) ^ a * (n : ℝ≥0∞) ^ (-a) = 1 := by
    rw [← ENNReal.rpow_add _ _ hn' hfin, add_neg_cancel, ENNReal.rpow_zero]
  have hpos : 0 < (n : ℝ≥0∞) ^ a := by
    apply pos_iff_ne_zero.mpr
    intro he; rw [he, zero_mul] at hmul; exact zero_ne_one hmul
  have hne : (n : ℝ≥0∞) ^ a ≠ ⊤ := by
    rcases le_total 0 a with ha | ha
    · exact ENNReal.rpow_ne_top_of_nonneg ha hfin
    · rw [show a = -(-a) by ring, ENNReal.rpow_neg]
      apply ENNReal.inv_ne_top.mpr
      intro he; rw [he, mul_zero] at hmul; exact zero_ne_one hmul
  refine (first_moment_of_rpow μ g hg hr hpos hne).trans
    ((add_le_add le_rfl (mul_le_mul_right h _)).trans_eq ?_)
  rw [← ENNReal.rpow_mul, ← mul_assoc, ← ENNReal.rpow_add _ _ hn' hfin,
      show a * (1 - r) + a * r = a by ring, mul_add, mul_one]

lemma max_row_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : Fin n → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hr : 1 ≤ r) (hn : 0 < n) {C : ℝ≥0∞}
    (h : ∀ i, ∫⁻ x, g i x ^ r ∂μ ≤ (n : ℝ≥0∞) * C) :
    ∫⁻ x, ⨆ i, g i x ∂μ ≤ (n : ℝ≥0∞) ^ (2 / r) * (1 + C) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine moment_with_scale μ _ (.iSup hg) hr hn _ ?_
  calc
    _ ≤ ∫⁻ x, ∑ i, g i x ^ r ∂μ := by
      refine lintegral_mono fun x => ?_
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => g j x) Finset.univ_nonempty
      have hu : (⨆ j, g j x) ≤ g i x := iSup_le fun j => hmax j (Finset.mem_univ _)
      exact (ENNReal.rpow_le_rpow hu (by linarith : 0 ≤ r)).trans
        (Finset.single_le_sum (f := fun j => g j x ^ r) (fun _ _ => bot_le) hi)
    _ ≤ ∑ _i : Fin n, (n : ℝ≥0∞) * C := by
      rw [lintegral_finsetSum _ fun j _ => (hg j).pow_const _]
      exact Finset.sum_le_sum fun j _ => h j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_mul_cancel₀ _ (by linarith : r ≠ 0), ← mul_assoc]
      norm_num [pow_two]


theorem fluct_first {s : ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ}
    {μ : Phase d → ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {t : ℝ} (i : Fin n)
    (hprob : ∀ j, IsProbabilityMeasure (densMeas (compDens μ Ψ j t)))
    (hn : 0 < n) (hr : 1 ≤ r) {C : ℝ≥0∞}
    (h : ∫⁻ Z, ‖fluct s hq N side μ Ψ t i (Z i) Z‖ₑ ^ r
          ∂(Measure.pi fun j => densMeas (compDens μ Ψ j t)) ≤ (n : ℝ≥0∞) ^ (1 - r) * C) :
    ∫⁻ Z, ‖fluct s hq N side μ Ψ t i (Z i) Z‖ₑ
          ∂(Measure.pi fun j => densMeas (compDens μ Ψ j t)) ≤
        (n : ℝ≥0∞) ^ (1 / r - 1) * (1 + C) := by
  let : ∀ j, IsProbabilityMeasure (densMeas (compDens μ Ψ j t)) := hprob
  refine moment_with_scale _ _ (fluct_measurable s hq N side μ Ψ t hprob i).enorm hr hn _ ?_
  rw [show (1 / r - 1) * r = 1 - r by field_simp]
  exact h

lemma measurable_slice {E : Type*} [MeasurableSpace E] {g : E → E → ℝ} (h : Measurable (Function.uncurry g)) (z : E) : Measurable (g z) :=
  h.comp (show Measurable (fun y : E => (z, y)) by fun_prop)

theorem centeredRow_bound (hq : 2 * q ≤ d) {Rr R M : ℝ} (hRr : 0 ≤ Rr)
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hbr : b * r < ((d - q : ℕ) : ℝ)) :
    ∃ B C : ℝ≥0∞, B ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ (n : ℕ) (f : Fin n → Phase d → ℝ),
      0 < n → (∀ j, Measurable (f j)) → (∀ j, IsProbabilityMeasure (densMeas (f j))) →
      (∀ j y, f j y ≤ M) → (∀ j y, f j y ≠ 0 → ‖y.2‖ ≤ R) →
      (∀ j y, f j y ≠ 0 → ∀ k, planeRadius q hq k y.1 ≤ Rr) →
      let μ := fun j => densMeas (f j)
      (∀ j (z : Phase d), (∀ k, planeRadius q hq k z.1 ≤ Rr) → ‖∫ y, invDist hq b z y ∂μ j‖ₑ ≤ B) ∧
      ∫⁻ Z, ⨆ i, ‖centeredRow hq b μ i (Z i) Z‖ₑ ∂Measure.pi μ ≤ (n : ℝ≥0∞) ^ (2 / r) * C := by
  have hb1 : b * 1 < ((d - q : ℕ) : ℝ) := (mul_le_mul_of_nonneg_left hr hb).trans_lt hbr
  obtain ⟨B, hB, h1⟩ := invDist_moment hq (R := R) hRr hM hb le_rfl hb1
  obtain ⟨C, hC, hpow⟩ := invDist_moment hq (R := R) hRr hM hb hr hbr
  let D := (2 : ℝ≥0∞) ^ r * (2 ^ (r - 1) * (C + B ^ r))
  have hr0 : 0 ≤ r := by linarith
  have hD : D ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0 ENNReal.ofNat_ne_top)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
        (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.rpow_ne_top_of_nonneg hr0 hB⟩))
  refine ⟨B, 1 + D, hB, ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hD⟩, ?_⟩
  intro n f hn hm hp hfm hfR hfr μ
  let : ∀ j, IsProbabilityMeasure (μ j) := hp
  have h1' (z : Phase d) (hz : ∀ k, planeRadius q hq k z.1 ≤ Rr) (j : Fin n) :
      ∫⁻ y, ‖invDist hq b z y‖ₑ ∂μ j ≤ B := by
    simpa only [ENNReal.rpow_one] using h1 z hz (f j) (hm j) (hp j) (hfm j) (hfR j)
  refine ⟨fun j z hz => (enorm_integral_le_lintegral_enorm _).trans (h1' z hz j), ?_⟩
  have hm' := fun i => (centeredRow_meas hq b μ i).enorm
  refine max_row_moment _ _ hm' hr hn fun i => ?_
  refine diagonal_lintegral_le μ i (fun z Z => ‖centeredRow hq b μ i z Z‖ₑ ^ r) ((hm' i).pow_const _)
    (fun z Z => by rw [centeredRow_update]) ?_
  refine ae_densMeas_of (hm i) fun z hz => ?_
  exact scalar_centered_moment μ i (invDist hq b z)
    (measurable_slice (invDist_meas hq b) z) hB
    (h1' z (hfr i z hz)) hr hr' (fun j => hpow z (hfr i z hz) (f j) (hm j) (hp j) (hfm j) (hfR j))

end KineticRiesz.Pro.Class
