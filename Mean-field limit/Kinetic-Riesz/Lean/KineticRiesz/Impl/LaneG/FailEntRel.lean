module

public import KineticRiesz.Impl.LaneE.CriterionHellinger
public import KineticRiesz.Frozen.LaneG.MixLaw
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# th:failure (iv), node Fiv2 (part c): from Lebesgue bounds to a relative density (lane F)

Source: sec:jointentropy, l.6452-6461: "Volume preservation transfers it to either endpoint and
hence to the mixture ... The two images have at most twice that volume ... `b_N` for the positive
minimum of `f°` on the compact sets chosen above."

* `mixLaw_le_of_le`: two laws, each with Lebesgue density at most `K` on its carrier `T_i`; their
  equal mixture has density at most `K` on `T₁ ∪ T₂`, which carries it;
* `le_prodLaw_of_le`: on a set where every coordinate has `f ≥ b`, `prodLaw f N ≥ b^N · volume`;
* `exists_relDens_of_le`: if `μ ≤ K · volume` on its carrier `T` and `ν ≥ β · volume` on `T`, then
  `μ = ν.withDensity h` with `0 ≤ h ≤ K/β` and `h = 0` off `T` (Radon-Nikodym; the density is
  modified on a null set to make the bounds hold everywhere).

Provenance: `prodLaw_eq_withDensity` is my staged lemma (Impl.LaneE.CriterionHellinger); `mixLaw` is the
frozen G definition.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set KineticRiesz KineticRiesz.LaneG
open scoped ENNReal

section General

variable {α : Type*} [MeasureSpace α]

/-- The equal mixture of two laws with bounded Lebesgue densities on their carriers. -/
theorem mixLaw_le_of_le {μ₁ μ₂ : Measure α} {T₁ T₂ : Set α} {K : ℝ}
    (h₁ : ∀ A, MeasurableSet A → μ₁ A ≤ ENNReal.ofReal K * volume (A ∩ T₁))
    (h₂ : ∀ A, MeasurableSet A → μ₂ A ≤ ENNReal.ofReal K * volume (A ∩ T₂))
    (n₁ : μ₁ T₁ᶜ = 0) (n₂ : μ₂ T₂ᶜ = 0) :
    (mixLaw μ₁ μ₂) (T₁ ∪ T₂)ᶜ = 0 ∧
      ∀ A, MeasurableSet A → mixLaw μ₁ μ₂ A ≤ ENNReal.ofReal K * volume (A ∩ (T₁ ∪ T₂)) := by
  refine ⟨?_, fun A hA => ?_⟩
  · simp only [mixLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [measure_mono_null (compl_subset_compl.2 subset_union_left) n₁,
      measure_mono_null (compl_subset_compl.2 subset_union_right) n₂]
    simp
  · simp only [mixLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    have e1 : μ₁ A ≤ ENNReal.ofReal K * volume (A ∩ (T₁ ∪ T₂)) :=
      (h₁ A hA).trans (by gcongr; exact subset_union_left)
    have e2 : μ₂ A ≤ ENNReal.ofReal K * volume (A ∩ (T₁ ∪ T₂)) :=
      (h₂ A hA).trans (by gcongr; exact subset_union_right)
    calc (2 : ℝ≥0∞)⁻¹ * (μ₁ A + μ₂ A)
        ≤ 2⁻¹ * (ENNReal.ofReal K * volume (A ∩ (T₁ ∪ T₂)) +
            ENNReal.ofReal K * volume (A ∩ (T₁ ∪ T₂))) := by gcongr
      _ = ENNReal.ofReal K * volume (A ∩ (T₁ ∪ T₂)) := by
          rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- A relative density from Lebesgue bounds. -/
theorem exists_relDens_of_le {μ ν : Measure α} [IsFiniteMeasure ν] {T : Set α}
    (hT : MeasurableSet T) {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 < β)
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume (A ∩ T)) (hμT : μ Tᶜ = 0)
    (hν : ∀ A, MeasurableSet A → ENNReal.ofReal β * volume (A ∩ T) ≤ ν A) :
    ∃ h : α → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ K / β) ∧ (∀ x ∉ T, h x = 0) ∧
      μ = ν.withDensity fun x => ENNReal.ofReal (h x) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (K / β) with hc
  have hle : ∀ A, MeasurableSet A → μ A ≤ c * ν A := fun A hA => by
    calc μ A ≤ ENNReal.ofReal K * volume (A ∩ T) := hμ A hA
      _ = c * (ENNReal.ofReal β * volume (A ∩ T)) := by
          rw [hc, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hK hβ.le), div_mul_cancel₀ _ hβ.ne']
      _ ≤ c * ν A := by gcongr; exact hν A hA
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun A hA h0 => by
    have := hle A hA; rw [h0, mul_zero] at this; exact le_antisymm this bot_le
  have hμf : IsFiniteMeasure μ := ⟨by
    have := hle univ MeasurableSet.univ
    exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have heq := Measure.withDensity_rnDeriv_eq μ ν hac
  set r := μ.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv μ ν
  have hrle : r ≤ᵐ[ν] fun _ => c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hrm fun A hA _ => ?_
    rw [setLIntegral_const]
    calc ∫⁻ x in A, r x ∂ν ≤ μ A := Measure.setLIntegral_rnDeriv_le A
      _ ≤ c * ν A := hle A hA
  have hr0 : ∀ᵐ x ∂ν, x ∉ T → r x = 0 := by
    have h1 : ∫⁻ x in Tᶜ, r x ∂ν = 0 :=
      le_antisymm ((Measure.setLIntegral_rnDeriv_le Tᶜ).trans hμT.le) bot_le
    rw [setLIntegral_eq_zero_iff hT.compl hrm] at h1
    filter_upwards [h1] with x hx hxT using hx hxT
  set h : α → ℝ := fun x => T.indicator (fun y => min (r y).toReal (K / β)) x with hh
  refine ⟨h, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · exact (hrm.ennreal_toReal.min measurable_const).indicator hT
  · simp only [hh]
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]; exact le_min ENNReal.toReal_nonneg (div_nonneg hK hβ.le)
    · rw [indicator_of_notMem hx]
  · simp only [hh]
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]; exact min_le_right _ _
    · rw [indicator_of_notMem hx]; exact div_nonneg hK hβ.le
  · simp only [hh, indicator_of_notMem hx]
  · conv_lhs => rw [← heq]
    refine withDensity_congr_ae ?_
    filter_upwards [hrle, hr0] with x hx1 hx2
    simp only [hh]
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      have hfin : r x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx1
      rw [min_eq_left (by
        rw [← ENNReal.toReal_ofReal (div_nonneg hK hβ.le)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx1), ENNReal.ofReal_toReal hfin]
    · rw [indicator_of_notMem hx, hx2 hx, ENNReal.ofReal_zero]

end General

section Prod

variable {d : ℕ}

/-- On configurations whose coordinates all have `f ≥ b`, `prodLaw f N ≥ b^N · volume`. -/
theorem le_prodLaw_of_le {f : Phase d → ℝ} (hf : IsProbDensity f) {N : ℕ} {b : ℝ} (hb : 0 ≤ b)
    {T : Set (Config d N)} (hT : MeasurableSet T) (hTb : ∀ Z ∈ T, ∀ i, b ≤ f (Z i))
    (A : Set (Config d N)) (hA : MeasurableSet A) :
    ENNReal.ofReal (b ^ N) * volume (A ∩ T) ≤ prodLaw f N A := by
  rw [KineticRiesz.Impl.LaneE.Criterion.prodLaw_eq_withDensity hf N, withDensity_apply _ hA, ← setLIntegral_const]
  calc ∫⁻ _ in A ∩ T, ENNReal.ofReal (b ^ N) ≤ ∫⁻ Z in A ∩ T, ENNReal.ofReal (prodDensity f Z) :=
        setLIntegral_mono' (hA.inter hT) fun Z hZ => ENNReal.ofReal_le_ofReal (by
          have h2 : ∏ _i : Fin N, b ≤ ∏ i : Fin N, f (Z i) :=
            Finset.prod_le_prod₀ (fun _ _ => hb) (fun i _ => hTb Z hZ.2 i)
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
          exact h2)
    _ ≤ ∫⁻ Z in A, ENNReal.ofReal (prodDensity f Z) :=
        lintegral_mono_set inter_subset_left

end Prod

end KineticRiesz.Impl.LaneG.FailEnt
