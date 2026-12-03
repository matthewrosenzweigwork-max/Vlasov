import Mathlib
import TerminalFieldCoulomb.Frozen.Wasserstein
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Cell-wise couplings

Deterministic half of the quantization argument (source the corresponding source passage): given a finite measurable
partition, couple the common cell masses inside the cells and the remainder arbitrarily.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Transport

open MeasureTheory
open scoped ENNReal NNReal

section Pieces

variable {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Within-cell piece of the plan. -/
noncomputable def cellPiece (A : Set X) : Measure (X × X) :=
  (max (μ A) (ν A))⁻¹ • (μ.restrict A).prod (ν.restrict A)

theorem cellPiece_fst (A : Set X) :
    (cellPiece μ ν A).fst = ((max (μ A) (ν A))⁻¹ * ν A) • μ.restrict A := by
  unfold cellPiece
  rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, smul_smul, Measure.restrict_apply_univ]

theorem cellPiece_snd (A : Set X) :
    (cellPiece μ ν A).snd = ((max (μ A) (ν A))⁻¹ * μ A) • ν.restrict A := by
  unfold cellPiece
  rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_smul, Measure.restrict_apply_univ]

theorem inv_max_mul_le_one (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) : (max a b)⁻¹ * b ≤ 1 := by
  rcases eq_or_ne (max a b) 0 with h | h
  · have : b = 0 := by
      have := le_max_right a b; rw [h] at this; exact le_antisymm this bot_le
    simp [this]
  · calc (max a b)⁻¹ * b ≤ (max a b)⁻¹ * max a b := by gcongr; exact le_max_right a b
      _ = 1 := ENNReal.inv_mul_cancel h (by simp [ha, hb])

theorem cellPiece_univ (A : Set X) :
    cellPiece μ ν A Set.univ = min (μ A) (ν A) := by
  unfold cellPiece
  rw [Measure.smul_apply, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, smul_eq_mul]
  have h1 : μ A ≠ ∞ := measure_ne_top _ _
  have h2 : ν A ≠ ∞ := measure_ne_top _ _
  rcases le_total (μ A) (ν A) with h | h
  · rw [max_eq_right h, min_eq_left h]
    rcases eq_or_ne (ν A) 0 with h0 | h0
    · simp [h0] at h ⊢; exact h.symm
    · rw [mul_comm (μ A), ← mul_assoc, ENNReal.inv_mul_cancel h0 h2, one_mul]
  · rw [max_eq_left h, min_eq_right h]
    rcases eq_or_ne (μ A) 0 with h0 | h0
    · simp [h0] at h ⊢; exact h.symm
    · rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]

end Pieces

section Partition

variable {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {ι : Type*} (S : Finset ι) (A : ι → Set X)

/-- The within-cell plan: the sum of the pieces over the cells in `S`. -/
noncomputable def cellPlan : Measure (X × X) := ∑ i ∈ S, cellPiece μ ν (A i)

theorem sum_restrict_le (hA : ∀ i, MeasurableSet (A i))
    (hd : (S : Set ι).Pairwise (Function.onFun Disjoint A)) (m : Measure X) :
    ∑ i ∈ S, m.restrict (A i) ≤ m := by
  have h := Measure.restrict_biUnion_finset (μ := m) hd hA
  rw [Measure.sum_coe_finset S (fun i => m.restrict (A i))] at h
  rw [← h]
  exact Measure.restrict_le_self

theorem cellPlan_fst_le (hA : ∀ i, MeasurableSet (A i))
    (hd : (S : Set ι).Pairwise (Function.onFun Disjoint A)) : (cellPlan μ ν S A).fst ≤ μ := by
  unfold cellPlan
  rw [Measure.fst, Measure.map_finset_sum measurable_fst.aemeasurable]
  refine le_trans ?_ (sum_restrict_le S A hA hd μ)
  refine Finset.sum_le_sum fun i _ => ?_
  have := cellPiece_fst μ ν (A i)
  simp only [Measure.fst] at this
  rw [this]
  intro s
  rw [Measure.smul_apply, smul_eq_mul]
  calc _ ≤ 1 * μ.restrict (A i) s := by
        gcongr
        exact inv_max_mul_le_one _ _ (measure_ne_top _ _) (measure_ne_top _ _)
    _ = _ := one_mul _

theorem cellPlan_snd_le (hA : ∀ i, MeasurableSet (A i))
    (hd : (S : Set ι).Pairwise (Function.onFun Disjoint A)) : (cellPlan μ ν S A).snd ≤ ν := by
  unfold cellPlan
  rw [Measure.snd, Measure.map_finset_sum measurable_snd.aemeasurable]
  refine le_trans ?_ (sum_restrict_le S A hA hd ν)
  refine Finset.sum_le_sum fun i _ => ?_
  have := cellPiece_snd μ ν (A i)
  simp only [Measure.snd] at this
  rw [this]
  intro s
  rw [Measure.smul_apply, smul_eq_mul]
  calc _ ≤ 1 * ν.restrict (A i) s := by
        gcongr
        have := inv_max_mul_le_one (ν (A i)) (μ (A i)) (measure_ne_top _ _) (measure_ne_top _ _)
        rwa [max_comm] at this
    _ = _ := one_mul _

theorem cellPlan_univ : cellPlan μ ν S A Set.univ = ∑ i ∈ S, min (μ (A i)) (ν (A i)) := by
  unfold cellPlan
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => cellPiece_univ μ ν (A i)

theorem lintegral_cellPiece_le (f : X × X → ℝ≥0∞) {B : Set X} (hB : MeasurableSet B) {e : ℝ≥0∞}
    (h : ∀ x ∈ B, ∀ y ∈ B, f (x, y) ≤ e) :
    ∫⁻ z, f z ∂cellPiece μ ν B ≤ e * cellPiece μ ν B Set.univ := by
  unfold cellPiece
  rw [lintegral_smul_measure, Measure.prod_restrict, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_comm e, mul_assoc]
  gcongr
  calc ∫⁻ z, f z ∂(μ.prod ν).restrict (B ×ˢ B)
      ≤ ∫⁻ _, e ∂(μ.prod ν).restrict (B ×ˢ B) := by
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' (hB.prod hB)).2 (Filter.Eventually.of_forall fun z hz => ?_)
        exact h z.1 hz.1 z.2 hz.2
    _ = e * (μ.prod ν).restrict (B ×ˢ B) Set.univ := by rw [lintegral_const]

theorem lintegral_cellPlan_le (hA : ∀ i, MeasurableSet (A i)) (f : X × X → ℝ≥0∞) {e : ℝ≥0∞}
    (h : ∀ i ∈ S, ∀ x ∈ A i, ∀ y ∈ A i, f (x, y) ≤ e) :
    ∫⁻ z, f z ∂cellPlan μ ν S A ≤ e * cellPlan μ ν S A Set.univ := by
  unfold cellPlan
  rw [lintegral_finsetSum_measure, Measure.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => lintegral_cellPiece_le μ ν f (hA i) (h i hi)

theorem tsub_add_min (a b : ℝ≥0∞) : min a b + (a - b) = a := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, tsub_eq_zero_of_le h]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

/-- **Cell-wise coupling.** Two probability measures carried by the union `U` of a finite
measurable partition are coupled by a plan matching the common cell masses inside the cells
(squared cost `≤ e`) and the remainder anywhere in `U × U` (squared cost `≤ D`); the remainder
has mass `∑ (μ(Aᵢ) − ν(Aᵢ))⁺`. -/
theorem exists_isCoupling_lintegral_edist_sq_le {X : Type*} [MeasurableSpace X] [EDist X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ι : Type*} (S : Finset ι) (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hd : (S : Set ι).Pairwise (Function.onFun Disjoint A))
    (hμU : μ (⋃ i ∈ S, A i)ᶜ = 0) (hνU : ν (⋃ i ∈ S, A i)ᶜ = 0) {e D : ℝ≥0∞}
    (hcell : ∀ i ∈ S, ∀ x ∈ A i, ∀ y ∈ A i, edist x y ^ 2 ≤ e)
    (hD : ∀ x ∈ ⋃ i ∈ S, A i, ∀ y ∈ ⋃ i ∈ S, A i, edist x y ^ 2 ≤ D) :
    ∃ π : Measure (X × X), IsCoupling π μ ν ∧
      ∫⁻ z, edist z.1 z.2 ^ 2 ∂π ≤ e + D * ∑ i ∈ S, (μ (A i) - ν (A i)) := by
  set U : Set X := ⋃ i ∈ S, A i with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion S fun i _ => hA i
  have hmass : μ Set.univ = ν Set.univ := by simp
  obtain ⟨ρ, hρ, hcoup, hρuniv⟩ := TauCeti.exists_isCoupling_add_of_le_marginals
    (π := cellPlan μ ν S A) hmass (cellPlan_fst_le μ ν S A hA hd) (cellPlan_snd_le μ ν S A hA hd)
  refine ⟨cellPlan μ ν S A + ρ, ⟨hcoup.fst_eq, hcoup.snd_eq⟩, ?_⟩
  rw [lintegral_add_measure]
  have h1 : cellPlan μ ν S A Set.univ ≤ 1 := by
    have := Measure.le_iff'.1 (cellPlan_fst_le μ ν S A hA hd) Set.univ
    rw [Measure.fst_univ] at this
    exact this.trans (by simp)
  have hA1 : ∫⁻ z, edist z.1 z.2 ^ 2 ∂cellPlan μ ν S A ≤ e := by
    refine (lintegral_cellPlan_le μ ν S A hA _ fun i hi x hx y hy => hcell i hi x hx y hy).trans ?_
    calc _ ≤ e * 1 := by gcongr
      _ = e := mul_one e
  -- the remainder lives on `U × U`
  have hρU1 : ρ (Uᶜ ×ˢ Set.univ) = 0 := by
    rw [hρ.measure_prod_univ hUm.compl]
    refine le_antisymm ?_ bot_le
    calc _ ≤ μ Uᶜ := Measure.le_iff'.1 Measure.sub_le _
      _ = 0 := hμU
  have hρU2 : ρ (Set.univ ×ˢ Uᶜ) = 0 := by
    rw [hρ.measure_univ_prod hUm.compl]
    refine le_antisymm ?_ bot_le
    calc _ ≤ ν Uᶜ := Measure.le_iff'.1 Measure.sub_le _
      _ = 0 := hνU
  have hae : ∀ᵐ z ∂ρ, z.1 ∈ U ∧ z.2 ∈ U := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) (measure_union_null hρU1 hρU2)
    by_cases h1 : z.1 ∈ U
    · right
      exact ⟨Set.mem_univ _, fun h2 => hz ⟨h1, h2⟩⟩
    · left
      exact ⟨h1, Set.mem_univ _⟩
  have hρ2 : ∫⁻ z, edist z.1 z.2 ^ 2 ∂ρ ≤ D * ρ Set.univ := by
    calc _ ≤ ∫⁻ _, D ∂ρ := lintegral_mono_ae (hae.mono fun z hz => hD _ hz.1 _ hz.2)
      _ = D * ρ Set.univ := by rw [lintegral_const, mul_comm]
  -- mass of the remainder
  have hsum1 : ∑ i ∈ S, μ (A i) = 1 := by
    rw [← measure_biUnion_finset hd fun i _ => hA i, ← hU]
    have := prob_compl_eq_zero_iff hUm |>.1 hμU
    exact this
  have hmin : ∑ i ∈ S, min (μ (A i)) (ν (A i)) ≠ ∞ :=
    (ENNReal.sum_lt_top.2 fun i _ => lt_of_le_of_lt (min_le_left _ _)
      (measure_lt_top _ _)).ne
  have hρmass : ρ Set.univ = ∑ i ∈ S, (μ (A i) - ν (A i)) := by
    rw [hρuniv, cellPlan_univ, measure_univ]
    refine ENNReal.sub_eq_of_eq_add hmin ?_
    rw [← hsum1, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ => (tsub_add_min (μ (A i)) (ν (A i))).symm.trans
      (add_comm _ _)).symm ▸ rfl
  rw [hρmass] at hρ2
  exact add_le_add hA1 hρ2

end Partition



/-- For a jointly measurable distance, `eLpNorm 2` squared is the squared-distance integral. -/
theorem eLpNorm_two_sq {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X => edist z.1 z.2) (π : Measure (X × X)) :
    eLpNorm (fun z : X × X => edist z.1 z.2) 2 π ^ 2 = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := π) (p := (2 : ℝ≥0)) (f := fun z : X × X => edist z.1 z.2)
    (by norm_num) hd.aestronglyMeasurable
  simpa using h

/-- Squared `wasserstein 2` bound from the cell-wise coupling. -/
theorem wasserstein_two_sq_le {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X => edist z.1 z.2)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ι : Type*} (S : Finset ι) (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hd' : (S : Set ι).Pairwise (Function.onFun Disjoint A))
    (hμU : μ (⋃ i ∈ S, A i)ᶜ = 0) (hνU : ν (⋃ i ∈ S, A i)ᶜ = 0) {e D : ℝ≥0∞}
    (hcell : ∀ i ∈ S, ∀ x ∈ A i, ∀ y ∈ A i, edist x y ^ 2 ≤ e)
    (hD : ∀ x ∈ ⋃ i ∈ S, A i, ∀ y ∈ ⋃ i ∈ S, A i, edist x y ^ 2 ≤ D) :
    wasserstein 2 μ ν ^ 2 ≤ e + D * ∑ i ∈ S, (μ (A i) - ν (A i)) := by
  obtain ⟨π, hπ, hcost⟩ := exists_isCoupling_lintegral_edist_sq_le μ ν S A hA hd' hμU hνU hcell hD
  calc wasserstein 2 μ ν ^ 2
      ≤ eLpNorm (fun z : X × X => edist z.1 z.2) 2 π ^ 2 := by
        gcongr
        exact iInf₂_le π hπ
    _ = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := eLpNorm_two_sq hd π
    _ ≤ _ := hcost

end TerminalFieldCoulomb.Transport
