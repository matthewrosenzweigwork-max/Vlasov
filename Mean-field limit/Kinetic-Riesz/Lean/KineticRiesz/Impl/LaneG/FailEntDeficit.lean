module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# th:failure (iv), node Fiv3 (part 1): the entropy deficit (lane F)

PRD-46 route for I4-J0 (`s = 0`, source sec:jointentropy l.6447-6463, ACCEPTED by H): the lower
bound goes through the differential entropy `∫ log q dQ` (`q = dQ/dvol`). To avoid integrability
side conditions, we work with the one-sided **entropy deficit** below a level `log B`:

  `entDef ℓ B Q = ∫⁻ (log B - log (dQ/dℓ))₊ dQ`.

A small deficit is a lower bound `∫ log q dQ ≥ log B - entDef`. Generic layer (any reference
measure `ℓ`):

* `lintegral_entFun_le_of_le`: if `Q' ≤ c • Q` then the integrand of `Q` against `Q'` is
  bounded by the deficit of `Q'` at level `B c` (the pointwise `q ≥ q'/c`);
* `entDef_sum_smul_le`: label averages and mixtures `Q = K⁻¹ ∑ Q_k` cost `log K`;
* `entDef_restrict`, `entDef_cond_le`: restriction and conditioning (`P(A)⁻¹` factor);
* `entDef_withDensity_le_of_ge`, `entDef_withDensity_le_of_integral`: base cases
  (density bounded below on its support; I1-log form `ρ ≤ e^L`, `∫ log ρ ≥ ℓ₀`);
* `entDef_prod_le`, `pi_withDensity_ofReal`, `entDef_pi_le`: independence;
* `le_klDiv_of_entDef`: `KL(Q | ℓ.withDensity φ) ≥ log B - Δ - log M` for `φ ≤ M`, `entDef ≤ Δ`.

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Real Filter
open scoped ENNReal ProbabilityTheory

section Deficit

variable {X : Type*} [MeasurableSpace X]

/-- Entropy deficit of `Q` below the level `log B`, relative to `ℓ`. -/
@[expose] def entDef (ℓ : Measure X) (B : ℝ) (Q : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (log B - log (Q.rnDeriv ℓ x).toReal) ∂Q

theorem measurable_entFun (ℓ Q : Measure X) (B : ℝ) :
    Measurable fun x => ENNReal.ofReal (log B - log (Q.rnDeriv ℓ x).toReal) :=
  (measurable_const.sub (Measure.measurable_rnDeriv Q ℓ).ennreal_toReal.log).ennreal_ofReal

/-- `Q₁ ≤ c • Q₂` gives `dQ₁/dℓ ≤ c dQ₂/dℓ`. -/
theorem rnDeriv_le_mul_of_le (ℓ : Measure X) [SigmaFinite ℓ] {Q₁ Q₂ : Measure X}
    [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] (h₁ : Q₁ ≪ ℓ) (h₂ : Q₂ ≪ ℓ) {c : ℝ≥0∞}
    (hle : Q₁ ≤ c • Q₂) : ∀ᵐ x ∂ℓ, Q₁.rnDeriv ℓ x ≤ c * Q₂.rnDeriv ℓ x := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    fun s hs _ => ?_
  rw [Measure.setLIntegral_rnDeriv' h₁ hs, lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
    Measure.setLIntegral_rnDeriv' h₂ hs]
  have := Measure.le_iff.1 hle s hs
  rwa [Measure.smul_apply, smul_eq_mul] at this

/-- If `Q' ≤ c • Q`, the deficit integrand of `Q` integrated against `Q'` is at most the deficit
of `Q'` at level `B c`. -/
theorem lintegral_entFun_le_of_le (ℓ : Measure X) [SigmaFinite ℓ] {Q' Q : Measure X}
    [IsFiniteMeasure Q'] [IsFiniteMeasure Q] (h' : Q' ≪ ℓ) (h : Q ≪ ℓ) {B c : ℝ} (hB : 0 < B)
    (hc : 0 < c) (hle : Q' ≤ ENNReal.ofReal c • Q) :
    ∫⁻ x, ENNReal.ofReal (log B - log (Q.rnDeriv ℓ x).toReal) ∂Q' ≤ entDef ℓ (B * c) Q' := by
  unfold entDef
  refine lintegral_mono_ae ?_
  filter_upwards [h'.ae_le (rnDeriv_le_mul_of_le ℓ h' h hle), Measure.rnDeriv_pos h',
    h'.ae_le (Measure.rnDeriv_lt_top Q' ℓ), h'.ae_le (Measure.rnDeriv_lt_top Q ℓ)]
    with x hx hpos hfin hfin'
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (Q'.rnDeriv ℓ x).toReal ≤ c * (Q.rnDeriv ℓ x).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin'.ne) hx
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at this
  have h2 : 0 < (Q'.rnDeriv ℓ x).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have h3 : 0 < (Q.rnDeriv ℓ x).toReal := pos_of_mul_pos_right (h2.trans_le h1) hc.le
  have h4 := Real.log_le_log h2 h1
  rw [Real.log_mul hc.ne' h3.ne'] at h4
  rw [Real.log_mul hB.ne' hc.ne']
  linarith

/-- Averages: `Q = K⁻¹ ∑_{k ∈ s} Q_k` gives `entDef B Q ≤ K⁻¹ ∑ entDef (B K) Q_k`. -/
theorem entDef_sum_smul_le {ι : Type*} (s : Finset ι) (ℓ : Measure X) [SigmaFinite ℓ]
    (Qk : ι → Measure X) [∀ k, IsFiniteMeasure (Qk k)] (hk : ∀ k, Qk k ≪ ℓ) {K : ℕ} (hK : K ≠ 0)
    {B : ℝ} (hB : 0 < B) {Q : Measure X} (hQ : Q = ((K : ℝ≥0∞)⁻¹) • ∑ k ∈ s, Qk k) :
    entDef ℓ B Q ≤ (K : ℝ≥0∞)⁻¹ * ∑ k ∈ s, entDef ℓ (B * K) (Qk k) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hfin : IsFiniteMeasure Q := by
    rw [hQ]
    refine ⟨lt_top_iff_ne_top.2 ?_⟩
    rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hK))
      (ENNReal.sum_ne_top.2 fun k _ => measure_ne_top _ _)
  have hQac : Q ≪ ℓ := by
    rw [hQ]
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    simp [fun k => hk k h0]
  have hle : ∀ k ∈ s, Qk k ≤ ENNReal.ofReal K • Q := fun k hks => by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [hQ, smul_smul, ENNReal.ofReal_natCast, ENNReal.mul_inv_cancel (by exact_mod_cast hK)
      (ENNReal.natCast_ne_top K), one_smul, Measure.finsetSum_apply]
    exact Finset.single_le_sum (f := fun k => Qk k A) (fun _ _ => bot_le) hks
  unfold entDef
  set F := fun x => ENNReal.ofReal (log B - log (Q.rnDeriv ℓ x).toReal) with hF
  change ∫⁻ x, F x ∂Q ≤ _
  rw [hQ, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun k hks => ?_)
  exact lintegral_entFun_le_of_le ℓ (hk k) hQac hB hKpos (hle k hks)

/-- Restriction: the density of `Q.restrict S` is that of `Q` on `S`. -/
theorem entDef_restrict (ℓ : Measure X) [SigmaFinite ℓ] {Q : Measure X} [IsFiniteMeasure Q]
    (hQ : Q ≪ ℓ) {S : Set X} (hS : MeasurableSet S) (B : ℝ) :
    entDef ℓ B (Q.restrict S) =
      ∫⁻ x in S, ENNReal.ofReal (log B - log (Q.rnDeriv ℓ x).toReal) ∂Q := by
  unfold entDef
  have hac : Q.restrict S ≪ ℓ :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hQ
  refine lintegral_congr_ae ?_
  filter_upwards [hac.ae_le (Measure.rnDeriv_restrict Q ℓ hS), ae_restrict_mem hS] with x hx hxS
  rw [hx, indicator_of_mem hxS]

/-- Conditioning on an event of probability `P(A)` multiplies the deficit by at most `P(A)⁻¹`. -/
theorem entDef_cond_le (ℓ : Measure X) [SigmaFinite ℓ] {Q : Measure X} [IsProbabilityMeasure Q]
    (hQ : Q ≪ ℓ) {A : Set X} (hA : MeasurableSet A) (hA0 : Q A ≠ 0) {B : ℝ} (hB : 0 < B) :
    entDef ℓ B (Q[|A]) ≤ (Q A)⁻¹ * entDef ℓ B Q := by
  have hcond : Q[|A] = (Q A)⁻¹ • Q.restrict A := rfl
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := Q) hA0
  have hacA : Q.restrict A ≪ ℓ :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hQ
  have hacC : Q[|A] ≪ ℓ := by
    rw [hcond]
    exact Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      rw [Measure.smul_apply, hacA h0, smul_zero]
  have hle : Q.restrict A ≤ ENNReal.ofReal 1 • Q[|A] := by
    rw [ENNReal.ofReal_one, one_smul, hcond]
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left bot_le (ENNReal.one_le_inv.2 prob_le_one)
  unfold entDef
  set F := fun x => ENNReal.ofReal (log B - log ((Q[|A]).rnDeriv ℓ x).toReal) with hF
  change ∫⁻ x, F x ∂(Q[|A]) ≤ _
  rw [hcond, lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul' le_rfl ?_
  have h1 := lintegral_entFun_le_of_le ℓ hacA hacC hB one_pos hle
  rw [mul_one, entDef_restrict ℓ hQ hA] at h1
  exact h1.trans (setLIntegral_le_lintegral _ _)

/-- Base case: a law whose density is `≥ b` wherever it is nonzero has deficit
`≤ (log B - log b)₊` per unit mass. -/
theorem entDef_withDensity_le_of_ge (ℓ : Measure X) [SigmaFinite ℓ] {ρ : X → ℝ≥0∞}
    (hρ : Measurable ρ) [IsFiniteMeasure (ℓ.withDensity ρ)] {B b : ℝ} (hb : 0 < b)
    (hρb : ∀ x, ρ x ≠ 0 → ENNReal.ofReal b ≤ ρ x) :
    entDef ℓ B (ℓ.withDensity ρ) ≤ ENNReal.ofReal (log B - log b) * (ℓ.withDensity ρ) univ := by
  unfold entDef
  rw [← lintegral_const]
  refine lintegral_mono_ae ?_
  have hac := withDensity_absolutelyContinuous ℓ ρ
  filter_upwards [hac.ae_le (Measure.rnDeriv_withDensity ℓ hρ),
    hac.ae_le (Measure.rnDeriv_lt_top (ℓ.withDensity ρ) ℓ),
    (ae_withDensity_iff hρ).2 (ae_of_all _ fun x hx => hx)] with x hx hfin h0
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hx] at hfin ⊢
  have h1 : b ≤ (ρ x).toReal := by
    have := ENNReal.toReal_mono hfin.ne (hρb x h0)
    rwa [ENNReal.toReal_ofReal hb.le] at this
  linarith [Real.log_le_log hb h1]

/-- Base case in the I1-log form: `ρ ≤ e^L` and `∫ log ρ ≥ ℓ₀ > 0` give deficit `≤ L - ℓ₀` at
level `e^L`. -/
theorem entDef_withDensity_le_of_integral (ℓ : Measure X) [SigmaFinite ℓ] {ρ : X → ℝ≥0∞}
    (hρ : Measurable ρ) [IsProbabilityMeasure (ℓ.withDensity ρ)] {L ℓ₀ : ℝ}
    (hρL : ∀ x, ρ x ≤ ENNReal.ofReal (exp L)) (hℓ₀ : 0 < ℓ₀)
    (hint : ℓ₀ ≤ ∫ x, log (ρ x).toReal ∂(ℓ.withDensity ρ)) :
    entDef ℓ (exp L) (ℓ.withDensity ρ) ≤ ENNReal.ofReal (L - ℓ₀) := by
  have hac := withDensity_absolutelyContinuous ℓ ρ
  have hI : Integrable (fun x => log (ρ x).toReal) (ℓ.withDensity ρ) :=
    Integrable.of_integral_ne_zero (by linarith)
  have hle : ∀ᵐ x ∂(ℓ.withDensity ρ), 0 ≤ L - log (ρ x).toReal := by
    filter_upwards [(ae_withDensity_iff hρ).2 (ae_of_all _ fun x hx => hx)] with x h0
    have hfin : ρ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hρL x)
    have hpos : 0 < (ρ x).toReal := ENNReal.toReal_pos h0 hfin
    have h1 : (ρ x).toReal ≤ exp L := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hρL x)
      rwa [ENNReal.toReal_ofReal (exp_pos L).le] at this
    have := Real.log_le_log hpos h1
    rw [Real.log_exp] at this
    linarith
  unfold entDef
  calc ∫⁻ x, ENNReal.ofReal (log (exp L) - log ((ℓ.withDensity ρ).rnDeriv ℓ x).toReal)
        ∂(ℓ.withDensity ρ)
      = ∫⁻ x, ENNReal.ofReal (L - log (ρ x).toReal) ∂(ℓ.withDensity ρ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hac.ae_le (Measure.rnDeriv_withDensity ℓ hρ)] with x hx
        rw [hx, Real.log_exp]
    _ = ENNReal.ofReal (∫ x, (L - log (ρ x).toReal) ∂(ℓ.withDensity ρ)) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_const L).sub hI) hle).symm
    _ ≤ ENNReal.ofReal (L - ℓ₀) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sub (integrable_const L) hI, integral_const, probReal_univ, one_smul]
        linarith

/-- The core inequality: `KL(Q | ℓ.withDensity φ) ≥ log B - Δ - log M` for `φ ≤ M` and
`entDef ℓ B Q ≤ Δ`. -/
theorem le_klDiv_of_entDef (ℓ : Measure X) [SigmaFinite ℓ] {Q : Measure X}
    [IsProbabilityMeasure Q] (hQ : Q ≪ ℓ) {φ : X → ℝ≥0∞} (hφ : Measurable φ)
    [IsProbabilityMeasure (ℓ.withDensity φ)] {M B Δ : ℝ} (hM : 0 < M) (hΔ : 0 ≤ Δ)
    (hφM : ∀ x, φ x ≤ ENNReal.ofReal M) (hdef : entDef ℓ B Q ≤ ENNReal.ofReal Δ) :
    ENNReal.ofReal (log B - Δ - log M) ≤ InformationTheory.klDiv Q (ℓ.withDensity φ) := by
  set ν := ℓ.withDensity φ with hν
  by_cases hac : Q ≪ ν
  swap
  · rw [InformationTheory.klDiv_of_not_ac hac]; exact le_top
  by_cases hint : Integrable (llr Q ν) Q
  swap
  · rw [InformationTheory.klDiv_of_not_integrable hint]; exact le_top
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  have hνℓ : ν ≪ ℓ := withDensity_absolutelyContinuous ℓ φ
  -- the deficit integrand, as a real function
  set F : X → ℝ := fun x => (ENNReal.ofReal (log B - log (Q.rnDeriv ℓ x).toReal)).toReal with hF
  have hFm : Measurable F := (measurable_entFun ℓ Q B).ennreal_toReal
  have hFlt : ∫⁻ x, ENNReal.ofReal (log B - log (Q.rnDeriv ℓ x).toReal) ∂Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdef
  have hFi : Integrable F Q :=
    integrable_toReal_of_lintegral_ne_top (measurable_entFun ℓ Q B).aemeasurable hFlt
  have hFint : ∫ x, F x ∂Q ≤ Δ := by
    rw [hF, integral_toReal (measurable_entFun ℓ Q B).aemeasurable
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdef
    rwa [ENNReal.toReal_ofReal hΔ] at this
  -- pointwise: `llr ≥ log B - log M - F`
  have hpt : ∀ᵐ x ∂Q, log B - log M - F x ≤ llr Q ν x := by
    have hmul := Measure.rnDeriv_mul_rnDeriv (κ := ℓ) hac
    filter_upwards [hQ.ae_le hmul, hQ.ae_le (Measure.rnDeriv_withDensity ℓ hφ),
      Measure.rnDeriv_pos hQ, hQ.ae_le (Measure.rnDeriv_lt_top Q ℓ),
      hac.ae_le (Measure.rnDeriv_lt_top Q ν)] with x hx hφx hpos hfin hfinν
    simp only [Pi.mul_apply] at hx
    rw [hφx] at hx
    have hq : (Q.rnDeriv ℓ x).toReal = (Q.rnDeriv ν x).toReal * (φ x).toReal := by
      rw [← hx, ENNReal.toReal_mul]
    have hqpos : 0 < (Q.rnDeriv ℓ x).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hφle : (φ x).toReal ≤ M := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hφM x)
      rwa [ENNReal.toReal_ofReal hM.le] at this
    have hr0 : 0 ≤ (Q.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    have hqle : (Q.rnDeriv ℓ x).toReal ≤ (Q.rnDeriv ν x).toReal * M := by
      rw [hq]; exact mul_le_mul_of_nonneg_left hφle hr0
    have hrpos : 0 < (Q.rnDeriv ν x).toReal := by
      by_contra hn
      have : (Q.rnDeriv ν x).toReal = 0 := le_antisymm (not_lt.1 hn) hr0
      rw [this, zero_mul] at hqle; linarith
    have h1 := Real.log_le_log hqpos hqle
    rw [Real.log_mul hrpos.ne' hM.ne'] at h1
    have h2 : log B - log (Q.rnDeriv ℓ x).toReal ≤ F x := by
      rw [hF]; simp only
      rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    unfold llr
    linarith
  have hlow : Integrable (fun x => log B - log M - F x) Q := (integrable_const _).sub hFi
  calc log B - Δ - log M ≤ log B - log M - ∫ x, F x ∂Q := by linarith
    _ = ∫ x, (log B - log M - F x) ∂Q := by
        rw [integral_sub (integrable_const _) hFi, integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, llr Q ν x ∂Q := integral_mono_ae hlow hint hpt

/-- Independence (two factors). -/
theorem entDef_prod_le {Y : Type*} [MeasurableSpace Y] (ℓ : Measure X) (ℓ' : Measure Y)
    [SigmaFinite ℓ] [SigmaFinite ℓ'] {P : Measure X} {P' : Measure Y} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (h : P ≪ ℓ) (h' : P' ≪ ℓ') {B B' : ℝ} (hB : 0 < B) (hB' : 0 < B') :
    entDef (ℓ.prod ℓ') (B * B') (P.prod P') ≤ entDef ℓ B P + entDef ℓ' B' P' := by
  have hm := Measure.measurable_rnDeriv P ℓ
  have hm' := Measure.measurable_rnDeriv P' ℓ'
  have hprod : P.prod P' = (ℓ.prod ℓ').withDensity
      (fun z => P.rnDeriv ℓ z.1 * P'.rnDeriv ℓ' z.2) := by
    rw [← prod_withDensity hm hm', Measure.withDensity_rnDeriv_eq P ℓ h,
      Measure.withDensity_rnDeriv_eq P' ℓ' h']
  have hpm : Measurable fun z : X × Y => P.rnDeriv ℓ z.1 * P'.rnDeriv ℓ' z.2 :=
    (hm.comp measurable_fst).mul (hm'.comp measurable_snd)
  have hr := Measure.rnDeriv_withDensity (ℓ.prod ℓ') hpm
  rw [← hprod] at hr
  have hac : P.prod P' ≪ ℓ.prod ℓ' := by rw [hprod]; exact withDensity_absolutelyContinuous _ _
  have hfst := (measurePreserving_fst (μ := P) (ν := P')).quasiMeasurePreserving
  have hsnd := (measurePreserving_snd (μ := P) (ν := P')).quasiMeasurePreserving
  unfold entDef
  calc ∫⁻ z, ENNReal.ofReal (log (B * B') - log ((P.prod P').rnDeriv (ℓ.prod ℓ') z).toReal)
        ∂(P.prod P')
      ≤ ∫⁻ z, (ENNReal.ofReal (log B - log (P.rnDeriv ℓ z.1).toReal) +
          ENNReal.ofReal (log B' - log (P'.rnDeriv ℓ' z.2).toReal)) ∂(P.prod P') := by
        refine lintegral_mono_ae ?_
        filter_upwards [hac.ae_le hr, QuasiMeasurePreserving.ae hfst (Measure.rnDeriv_pos h),
          QuasiMeasurePreserving.ae hfst (h.ae_le (Measure.rnDeriv_lt_top P ℓ)),
          QuasiMeasurePreserving.ae hsnd (Measure.rnDeriv_pos h'),
          QuasiMeasurePreserving.ae hsnd (h'.ae_le (Measure.rnDeriv_lt_top P' ℓ'))]
          with z hz h1 h2 h3 h4
        rw [hz, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos h1.ne' h2.ne).ne'
          (ENNReal.toReal_pos h3.ne' h4.ne).ne', Real.log_mul hB.ne' hB'.ne']
        refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
        ring_nf
    _ = entDef ℓ B P + entDef ℓ' B' P' := by
        rw [lintegral_add_left (f := fun z : X × Y => ENNReal.ofReal (log B - log (P.rnDeriv ℓ z.1).toReal))
          ((measurable_entFun ℓ P B).comp measurable_fst)]
        unfold entDef
        rw [(measurePreserving_fst (μ := P) (ν := P')).lintegral_comp (measurable_entFun ℓ P B),
          (measurePreserving_snd (μ := P) (ν := P')).lintegral_comp (measurable_entFun ℓ' P' B')]

/-- Product of densities (finitely many identical factors). -/
theorem pi_withDensity_ofReal {n : ℕ} (ℓ : Measure X) [SigmaFinite ℓ] {q : X → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hqi : Integrable q ℓ) :
    Measure.pi (fun _ : Fin n => ℓ.withDensity fun x => ENNReal.ofReal (q x)) =
      (Measure.pi fun _ : Fin n => ℓ).withDensity fun y => ENNReal.ofReal (∏ i, q (y i)) := by
  have : IsFiniteMeasure (ℓ.withDensity fun x => ENNReal.ofReal (q x)) :=
    isFiniteMeasure_withDensity_ofReal hqi.2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ => q) fun i => hqi.restrict)
    (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => hq0 _),
    integral_fintype_prod_eq_prod (f := fun _ => q), ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun x => hq0 x)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal hqi.restrict
    (ae_of_all _ fun x => hq0 x)]

/-- Independence (`n` identical factors): `entDef (Bⁿ) (P^{⊗n}) ≤ n · entDef B P`. -/
theorem entDef_pi_le {n : ℕ} (ℓ : Measure X) [SigmaFinite ℓ] {P : Measure X}
    [IsProbabilityMeasure P] (h : P ≪ ℓ) (B : ℝ) :
    entDef (Measure.pi fun _ : Fin n => ℓ) (B ^ n) (Measure.pi fun _ : Fin n => P) ≤
      n * entDef ℓ B P := by
  set q : X → ℝ := fun x => (P.rnDeriv ℓ x).toReal with hqdef
  have hq0 : ∀ x, 0 ≤ q x := fun x => ENNReal.toReal_nonneg
  have hqi : Integrable q ℓ := Measure.integrable_toReal_rnDeriv
  have hPq : P = ℓ.withDensity fun x => ENNReal.ofReal (q x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P ℓ h]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top P ℓ] with x hx
    rw [hqdef, ENNReal.ofReal_toReal hx.ne]
  have hpi : Measure.pi (fun _ : Fin n => P) =
      (Measure.pi fun _ : Fin n => ℓ).withDensity fun y => ENNReal.ofReal (∏ i, q (y i)) := by
    rw [← pi_withDensity_ofReal ℓ hq0 hqi, ← hPq]
  have hpm : Measurable fun y : Fin n → X => ENNReal.ofReal (∏ i, q (y i)) :=
    (Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_rnDeriv P ℓ).ennreal_toReal.comp (measurable_pi_apply i)).ennreal_ofReal
  have hr := Measure.rnDeriv_withDensity (Measure.pi fun _ : Fin n => ℓ) hpm
  rw [← hpi] at hr
  have hac : Measure.pi (fun _ : Fin n => P) ≪ Measure.pi fun _ : Fin n => ℓ := by
    rw [hpi]; exact withDensity_absolutelyContinuous _ _
  have hev := fun i : Fin n => (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving
  have hposall : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => P), ∀ i, 0 < q (y i) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [QuasiMeasurePreserving.ae (hev i) (Measure.rnDeriv_pos h),
      QuasiMeasurePreserving.ae (hev i) (h.ae_le (Measure.rnDeriv_lt_top P ℓ))] with y h1 h2
    exact ENNReal.toReal_pos h1.ne' h2.ne
  unfold entDef
  calc ∫⁻ y, ENNReal.ofReal (log (B ^ n) -
        log ((Measure.pi fun _ : Fin n => P).rnDeriv (Measure.pi fun _ : Fin n => ℓ) y).toReal)
        ∂(Measure.pi fun _ : Fin n => P)
      ≤ ∫⁻ y, ∑ i, ENNReal.ofReal (log B - log (q (y i))) ∂(Measure.pi fun _ : Fin n => P) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hac.ae_le hr, hposall] with y hy hpos
        rw [hy, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hq0 _),
          Real.log_prod (fun i _ => (hpos i).ne'), Real.log_pow]
        have : (n : ℝ) * log B - ∑ i, log (q (y i)) = ∑ i : Fin n, (log B - log (q (y i))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [this]
        exact Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun a b => ENNReal.ofReal_add_le)
          _ _
    _ = ∑ i : Fin n, ∫⁻ y, ENNReal.ofReal (log B - log (q (y i))) ∂(Measure.pi fun _ : Fin n => P) :=
        lintegral_finsetSum _ fun i _ => (measurable_entFun ℓ P B).comp (measurable_pi_apply i)
    _ = n * ∫⁻ x, ENNReal.ofReal (log B - log (P.rnDeriv ℓ x).toReal) ∂P := by
        rw [Finset.sum_congr rfl fun i _ =>
          (measurePreserving_eval (fun _ : Fin n => P) i).lintegral_comp (measurable_entFun ℓ P B)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Deficit

end KineticRiesz.Impl.LaneG.FailEnt
