module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# th:class, the entropy remark (source l.3780-3786), author A

"The entropy assertion follows by discarding the set on which the likelihood ratio exceeds `n^δ`."
* `tail_mul_le_klDiv`: `P{dP/dQ > e^L} · (L - 1) ≤ KL(P | Q)` for `L ≥ 1`;
* `restrict_le_smul`: `P` restricted to `{dP/dQ ≤ c}` is `≤ c Q`;
* `exists_sublaw_of_klDiv`: if `KL(P_j | Q_j) / log n_j → 0` and `n_j → ∞`, then for every `δ > 0`
  there are `R'_j ≤ P_j` with `R'_j ≤ n_j^δ Q_j` and `R'_j(univ) → 1` (the form of `LikeCond`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory Filter Topology InformationTheory
open scoped ENNReal

theorem tail_mul_le_klDiv {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hac : P ≪ Q) {L : ℝ} (hL : 1 ≤ L) :
    P {x | ENNReal.ofReal (Real.exp L) < P.rnDeriv Q x} * ENNReal.ofReal (L - 1) ≤ klDiv P Q := by
  set S := {x | ENNReal.ofReal (Real.exp L) < P.rnDeriv Q x} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const (Measure.measurable_rnDeriv P Q)
  rw [klDiv_eq_lintegral_klFun_of_ac hac, ← Measure.setLIntegral_rnDeriv hac S,
    ← lintegral_mul_const _ (Measure.measurable_rnDeriv P Q)]
  refine le_trans ?_ (setLIntegral_le_lintegral S _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (Measure.rnDeriv_ne_top P Q)] with x hx hne
  set t := (P.rnDeriv Q x).toReal with ht
  have hrx : P.rnDeriv Q x = ENNReal.ofReal t := (ENNReal.ofReal_toReal hne).symm
  rw [hSdef, Set.mem_setOf_eq, hrx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos L).le] at hx
  have ht0 : 0 < t := (Real.exp_pos L).trans hx
  have hlog : L ≤ Real.log t := by
    rw [← Real.log_exp L]; exact Real.log_le_log (Real.exp_pos L) hx.le
  rw [hrx, ← ENNReal.ofReal_mul ht0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [klFun_apply]
  nlinarith

theorem restrict_le_smul {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hac : P ≪ Q) (c : ℝ≥0∞) :
    P.restrict {x | P.rnDeriv Q x ≤ c} ≤ c • Q := by
  have hA : MeasurableSet {x | P.rnDeriv Q x ≤ c} :=
    measurableSet_le (Measure.measurable_rnDeriv P Q) measurable_const
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, ← Measure.setLIntegral_rnDeriv hac, Measure.smul_apply, smul_eq_mul]
  calc ∫⁻ x in s ∩ {x | P.rnDeriv Q x ≤ c}, P.rnDeriv Q x ∂Q
      ≤ ∫⁻ x in s ∩ {x | P.rnDeriv Q x ≤ c}, c ∂Q :=
        setLIntegral_mono measurable_const fun x hx => hx.2
    _ = c * Q (s ∩ {x | P.rnDeriv Q x ≤ c}) := setLIntegral_const _ _
    _ ≤ c * Q s := by gcongr; exact Set.inter_subset_left

theorem tail_toReal_le {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] (hkl : klDiv P Q ≠ ⊤) {L : ℝ} (hL : 2 ≤ L) :
    (P {x | ENNReal.ofReal (Real.exp L) < P.rnDeriv Q x}).toReal ≤
      2 * (klDiv P Q).toReal / L := by
  have hac : P ≪ Q := (klDiv_ne_top_iff.1 hkl).1
  have h := tail_mul_le_klDiv P Q hac (by linarith : (1 : ℝ) ≤ L)
  have h2 := ENNReal.toReal_mono hkl h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h2
  have hp := ENNReal.toReal_nonneg (a := P {x | ENNReal.ofReal (Real.exp L) < P.rnDeriv Q x})
  have hk := ENNReal.toReal_nonneg (a := klDiv P Q)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The entropy remark: `KL = o(log n)` gives the sublaws of `LikeCond`. -/
theorem exists_sublaw_of_klDiv {α : ℕ → Type*} [∀ j, MeasurableSpace (α j)]
    (P Q : ∀ j, Measure (α j)) [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)]
    (n : ℕ → ℕ) (hn : Tendsto (fun j => (n j : ℝ)) atTop atTop)
    (hkl : Tendsto (fun j => klDiv (P j) (Q j) / ENNReal.ofReal (Real.log (n j))) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R' : ∀ j, Measure (α j), (∀ j, R' j ≤ P j) ∧
      (∀ j, R' j ≤ ((n j : ℝ≥0∞) ^ δ) • Q j) ∧ Tendsto (fun j => R' j Set.univ) atTop (𝓝 1) := by
  classical
  have hlog : Tendsto (fun j => Real.log (n j)) atTop atTop := Real.tendsto_log_atTop.comp hn
  -- eventually: `log n ≥ 2/δ`, `n ≥ 1`, finite KL
  have hev : ∀ᶠ j in atTop, 2 / δ ≤ Real.log (n j) ∧ 1 ≤ (n j : ℝ) ∧ klDiv (P j) (Q j) ≠ ⊤ := by
    have h1 := hlog.eventually_ge_atTop (2 / δ)
    have h2 := hn.eventually_ge_atTop 1
    have h3 := hkl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    filter_upwards [h1, h2, h3] with j h1 h2 h3
    refine ⟨h1, h2, fun htop => ?_⟩
    have hl : 0 < Real.log (n j) := lt_of_lt_of_le (by positivity) h1
    rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h3
    exact absurd h3 (not_lt.2 le_top)
  set good : ℕ → Prop := fun j => 2 / δ ≤ Real.log (n j) ∧ 1 ≤ (n j : ℝ) ∧
    klDiv (P j) (Q j) ≠ ⊤ with hgood
  set A : ∀ j, Set (α j) := fun j => {x | (P j).rnDeriv (Q j) x ≤ (n j : ℝ≥0∞) ^ δ} with hA
  refine ⟨fun j => if good j then (P j).restrict (A j) else 0, fun j => ?_, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Measure.restrict_le_self
    · exact Measure.zero_le _
  · dsimp only
    split_ifs with hg
    · exact restrict_le_smul (P j) (Q j) (klDiv_ne_top_iff.1 hg.2.2).1 _
    · exact Measure.zero_le _
  -- mass
  have hc : ∀ j, good j → ((n j : ℝ≥0∞) ^ δ) = ENNReal.ofReal (Real.exp (δ * Real.log (n j))) :=
    fun j hg => by
      have hn0 : 0 < (n j : ℝ) := by linarith [hg.2.1]
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hn0.le hδ.le,
        Real.rpow_def_of_pos hn0, mul_comm]
  have hmass : ∀ j, good j → (P j).restrict (A j) Set.univ =
      1 - P j {x | ENNReal.ofReal (Real.exp (δ * Real.log (n j))) < (P j).rnDeriv (Q j) x} :=
    fun j hg => by
      have hS : MeasurableSet {x | ENNReal.ofReal (Real.exp (δ * Real.log (n j))) <
          (P j).rnDeriv (Q j) x} :=
        measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← prob_compl_eq_one_sub hS]
      congr 1
      ext x
      simp only [hA, Set.mem_setOf_eq, Set.mem_compl_iff, not_lt, hc j hg]
  -- the tail tends to zero
  have hk : Tendsto (fun j => (klDiv (P j) (Q j) / ENNReal.ofReal (Real.log (n j))).toReal)
      atTop (𝓝 0) := by
    have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hkl
    rw [ENNReal.toReal_zero] at this
    exact this
  have htail : Tendsto (fun j => if good j then
      P j {x | ENNReal.ofReal (Real.exp (δ * Real.log (n j))) < (P j).rnDeriv (Q j) x} else 0)
      atTop (𝓝 0) := by
    have hb : Tendsto (fun j => ENNReal.ofReal (2 / δ *
        (klDiv (P j) (Q j) / ENNReal.ofReal (Real.log (n j))).toReal)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hk.const_mul (2 / δ))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun j => bot_le)
      fun j => ?_
    dsimp only
    split_ifs with hg
    · have hl : 0 < Real.log (n j) := lt_of_lt_of_le (by positivity) hg.1
      have hL : 2 ≤ δ * Real.log (n j) := by
        have := mul_le_mul_of_nonneg_left hg.1 hδ.le
        rwa [mul_div_cancel₀ _ hδ.ne'] at this
      have ht := tail_toReal_le (P j) (Q j) hg.2.2 hL
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P j) _)]
      refine ENNReal.ofReal_le_ofReal (ht.trans (le_of_eq ?_))
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hl.le]
      field_simp
    · exact bot_le
  have hfin : Tendsto (fun j => 1 - (if good j then
      P j {x | ENNReal.ofReal (Real.exp (δ * Real.log (n j))) < (P j).rnDeriv (Q j) x} else 0))
      atTop (𝓝 1) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds htail (Or.inl ENNReal.one_ne_top)
    simpa using this
  refine hfin.congr' ?_
  filter_upwards [hev] with j hj
  have hg : good j := hj
  simp only [hg, ite_true]
  rw [hmass j hg]

/-- TC-22: product (i.i.d.) data gives the sublaws of `LikeCond` (take `R' = P`). -/
theorem exists_sublaw_of_eq {α : ℕ → Type*} [∀ j, MeasurableSpace (α j)]
    (P Q : ∀ j, Measure (α j)) [∀ j, IsProbabilityMeasure (P j)] (hPQ : ∀ j, P j = Q j)
    (n : ℕ → ℕ) (hn : Tendsto (fun j => (n j : ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R' : ∀ j, Measure (α j), (∀ j, R' j ≤ P j) ∧
      (∀ j, R' j ≤ ((n j : ℝ≥0∞) ^ δ) • Q j) ∧ Tendsto (fun j => R' j Set.univ) atTop (𝓝 1) := by
  classical
  refine ⟨fun j => if 1 ≤ n j then P j else 0, fun j => ?_, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact le_rfl
    · exact Measure.zero_le _
  · dsimp only; split_ifs with h
    · have h1 : (1 : ℝ≥0∞) ≤ (n j : ℝ≥0∞) ^ δ :=
        ENNReal.one_le_rpow (by exact_mod_cast h) hδ
      calc P j = (1 : ℝ≥0∞) • Q j := by rw [one_smul, hPQ j]
        _ ≤ ((n j : ℝ≥0∞) ^ δ) • Q j := by
          refine Measure.le_iff.2 fun s _ => ?_
          simp only [Measure.smul_apply, smul_eq_mul]
          gcongr
    · exact Measure.zero_le _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have h : 1 ≤ n j := by exact_mod_cast hj
    simp only [h, ite_true, measure_univ]

end KineticRiesz.Impl.LaneA.ThClass
