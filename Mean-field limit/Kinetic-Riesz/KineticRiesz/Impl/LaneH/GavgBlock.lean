module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# lem:gavg v3, node G8 core: the repetition probability and the density-ratio entropy bound (author H)

Source l.7840-7862 (eq:blockavg): with `k` component indices chosen independently and uniformly from `L`,
`q ≤ binom(k,2)/L`, and `H(D_k|(f°)^{⊗k}) = o(1)`, `H(R_k|(f°)^{⊗k}) ≤ k log(C L^{d/s})` from the majorants
`D_k ≤ (1+o(1))(f°)^{⊗k}`, `R_k ≤ (C L^{d/s})^k (f°)^{⊗k}`, then two-point convexity (`KLConv.klDiv_mix_le`).

* `card_update_eq` / `card_not_injective_mul_le`: `#{σ : Fin k → Fin L | ¬ injective} · L ≤ k(k-1) · L^k`
  (union bound over ordered pairs; this is `2 binom(k,2)`, enough for `q → 0`);
* `klDiv_le_log_of_le_smul`: `μ ≤ M • ν` for probability measures and `M ≥ 1` give `H(μ|ν) ≤ log M`.
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Set InformationTheory
open scoped ENNReal NNReal

/-- For `i ≠ j`, maps with `σ i = σ j` times a free value at `j` are all maps. -/
theorem card_eq_mul_card_eq {k L : ℕ} {i j : Fin k} (hij : i ≠ j) :
    Fintype.card (Fin k → Fin L) =
      Fintype.card {σ : Fin k → Fin L // σ j = σ i} * L := by
  classical
  let e : (Fin k → Fin L) ≃ {σ : Fin k → Fin L // σ j = σ i} × Fin L :=
    { toFun := fun σ => (⟨Function.update σ j (σ i), by
          simp [Function.update_of_ne hij]⟩, σ j)
      invFun := fun q => Function.update q.1.1 j q.2
      left_inv := fun σ => by
        funext m
        by_cases hm : m = j
        · subst hm; simp
        · simp [Function.update_of_ne hm]
      right_inv := fun q => by
        obtain ⟨⟨τ, hτ⟩, a⟩ := q
        refine Prod.ext (Subtype.ext ?_) ?_
        · funext m
          by_cases hm : m = j
          · subst hm; simp [Function.update_of_ne hij, hτ]
          · simp [Function.update_of_ne hm]
        · simp }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

/-- The number of non-injective index maps: `#{¬ injective} · L ≤ k (k-1) L^k`. -/
theorem card_not_injective_mul_le (k L : ℕ) :
    (Finset.univ.filter (fun σ : Fin k → Fin L => ¬ Function.Injective σ)).card * L ≤
      k * (k - 1) * L ^ k := by
  classical
  set P := (Finset.univ : Finset (Fin k)).offDiag
  have hsub : Finset.univ.filter (fun σ : Fin k → Fin L => ¬ Function.Injective σ) ⊆
      P.biUnion fun ij => Finset.univ.filter (fun σ : Fin k → Fin L => σ ij.2 = σ ij.1) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hσ
    obtain ⟨a, b, hab, hne⟩ := hσ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(b, a), by simp [P, Finset.mem_offDiag]; exact fun h => hne h.symm, hab⟩
  have hcard : ∀ ij ∈ P, (Finset.univ.filter
      (fun σ : Fin k → Fin L => σ ij.2 = σ ij.1)).card * L = L ^ k := fun ij hij => by
    have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.1 hij).2.2
    have h := card_eq_mul_card_eq (L := L) hne
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype] at h
    rw [h]
  calc (Finset.univ.filter (fun σ : Fin k → Fin L => ¬ Function.Injective σ)).card * L
      ≤ (P.biUnion fun ij => Finset.univ.filter
          (fun σ : Fin k → Fin L => σ ij.2 = σ ij.1)).card * L :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ ij ∈ P, (Finset.univ.filter
          (fun σ : Fin k → Fin L => σ ij.2 = σ ij.1)).card) * L :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ ij ∈ P, L ^ k := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl hcard
    _ = k * (k - 1) * L ^ k := by
        rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
          Nat.mul_sub_one]

/-- `x log x + 1 - x ≤ x log M + 1 - x`, and the right side is `≥ 0`, for `0 ≤ x ≤ M`, `1 ≤ M`. -/
theorem klFun_le_of_le {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    klFun x ≤ x * Real.log M + 1 - x := by
  rw [klFun_apply]
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have := Real.log_le_log h hxM
    nlinarith

theorem le_log_add_one_sub {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) (hM : 1 ≤ M) :
    0 ≤ x * Real.log M + 1 - x := by
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  rcases le_or_gt x 1 with h1 | h1
  · nlinarith
  · have hx0 : 0 < x := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hx0
    have hlx := Real.log_le_log hx0 hxM
    have : x * (1 - x⁻¹) = x - 1 := by field_simp
    nlinarith

/-- `μ ≤ M • ν` for probability measures and `1 ≤ M` give `H(μ|ν) ≤ log M`. -/
theorem klDiv_le_log_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ≥0} (hM : 1 ≤ M)
    (h : μ ≤ M • ν) : klDiv μ ν ≤ ENNReal.ofReal (Real.log M) := by
  have hM0 : (M : ℝ≥0) ≠ 0 := (lt_of_lt_of_le one_pos hM).ne'
  have hac : μ ≪ ν := fun s hs => by
    have := h s
    rw [Measure.smul_apply, hs, smul_zero] at this
    exact nonpos_iff_eq_zero.1 this
  have hle : M⁻¹ • μ ≤ ν := fun s => by
    have := h s
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at this ⊢
    calc ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * μ s ≤ ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * ((M : ℝ≥0∞) * ν s) := by gcongr
      _ = ν s := by
        rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hM0, ENNReal.coe_one, one_mul]
  have hρ : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ M := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hle, Measure.rnDeriv_smul_left μ ν M⁻¹]
      with x h1 h2
    rw [h2, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
    replace h1 : ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * μ.rnDeriv ν x ≤ 1 := h1
    have h3 : (M : ℝ≥0∞) * (((M⁻¹ : ℝ≥0) : ℝ≥0∞) * μ.rnDeriv ν x) ≤ (M : ℝ≥0∞) * 1 :=
      by gcongr
    rwa [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hM0, ENNReal.coe_one, one_mul,
      mul_one] at h3
  have hρr : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ M := hρ.mono fun x hx =>
    ENNReal.toReal_le_of_le_ofReal M.coe_nonneg (by simpa using hx)
  have hint : Integrable (fun x => (μ.rnDeriv ν x).toReal * Real.log M + 1 -
      (μ.rnDeriv ν x).toReal) ν :=
    (((Measure.integrable_toReal_rnDeriv).mul_const _).add (integrable_const _)).sub
      Measure.integrable_toReal_rnDeriv
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal * Real.log M + 1 -
          (μ.rnDeriv ν x).toReal) ∂ν :=
        lintegral_mono_ae (hρr.mono fun x hx =>
          ENNReal.ofReal_le_ofReal (klFun_le_of_le ENNReal.toReal_nonneg hx))
    _ = ENNReal.ofReal (∫ x, ((μ.rnDeriv ν x).toReal * Real.log M + 1 -
          (μ.rnDeriv ν x).toReal) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hint (hρr.mono fun x hx =>
          le_log_add_one_sub ENNReal.toReal_nonneg hx hM)).symm
    _ = ENNReal.ofReal (Real.log M) := by
        have hA : Integrable (fun x => (μ.rnDeriv ν x).toReal * Real.log M + 1) ν :=
          ((Measure.integrable_toReal_rnDeriv).mul_const _).add (integrable_const _)
        rw [integral_sub hA Measure.integrable_toReal_rnDeriv, integral_add
          ((Measure.integrable_toReal_rnDeriv).mul_const _) (integrable_const _), integral_mul_const,
          Measure.integral_toReal_rnDeriv hac, integral_const]
        simp

end KineticRiesz.Impl.LaneH
