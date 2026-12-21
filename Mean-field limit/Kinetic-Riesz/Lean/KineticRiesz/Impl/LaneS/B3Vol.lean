module

public import KineticRiesz.Impl.LaneS.B3Dom

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): block rearrangement, part 2 (chart volume and constants)

Source l.6713-6722 ([B3] (ii)). The chart parts of the groups are collected by `Jp` into the chart input
`Fiv5In d k = ((C_j, P_j)_{j < k-1}, w, C_l)`; `(Measure.pi lamB).map Jp` is Lebesgue measure on `Fiv5In d k`
(`map_Jp_pi_lamB`). Only the `k` special groups (`j < k - 1` and `l`) carry nontrivial constants, so the
product constants are bounded by `c ^ k`, uniformly in `n` (`prod_le_pow_special`). `dom_le`: the law of
(chart input, rests) is bounded by `c ^ k • vol ⊗ Measure.pi nuB`.

Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Collect the chart parts into the chart input. -/
def Jp {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (x : Fin n → GX d) : Fiv5In d k :=
  ((fun i : Fin (k - 1) => (x ⟨i.val, by omega⟩).1), (x ⟨0, by omega⟩).2, (x l).1.1)

theorem measurable_Jp {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) :
    Measurable (Jp (d := d) hkn hk l) := by
  unfold Jp
  refine Measurable.prodMk ?_ (((measurable_pi_apply _).snd).prodMk (measurable_pi_apply _).fst.fst)
  exact measurable_pi_iff.2 fun i => (measurable_pi_apply _).fst

/-- Lebesgue measure on the chart input `Fiv5In d k` (written as an explicit product). -/
abbrev volF (d k : ℕ) : Measure (Fiv5In d k) :=
  (Measure.pi fun _ : Fin (k - 1) => (volume : Measure (Pos d)).prod (volume : Measure (Pos d))).prod
    ((volume : Measure (Pos d)).prod (volume : Measure (Pos d)))

/-- A product over `Fin n` of a function that vanishes past `k - 1`. -/
theorem prod_fin_dite {n k : ℕ} (hkn : k ≤ n) (S : Fin (k - 1) → ℝ≥0∞) :
    ∏ i : Fin n, (if h : i.val < k - 1 then S ⟨i.val, h⟩ else 1) = ∏ j : Fin (k - 1), S j := by
  set F : ℕ → ℝ≥0∞ := fun m => if h : m < k - 1 then S ⟨m, h⟩ else 1 with hF
  have h1 : ∏ i : Fin n, (if h : i.val < k - 1 then S ⟨i.val, h⟩ else 1) = ∏ i : Fin n, F i.val := rfl
  have h2 : ∏ j : Fin (k - 1), S j = ∏ j : Fin (k - 1), F j.val := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hF, j.isLt, ↓reduceDIte]
  rw [h1, h2, Fin.prod_univ_eq_prod_range F n, Fin.prod_univ_eq_prod_range F (k - 1),
    ← Finset.prod_range_mul_prod_Ico F (by omega : k - 1 ≤ n)]
  have h3 : ∏ m ∈ Finset.Ico (k - 1) n, F m = 1 := by
    refine Finset.prod_eq_one fun m hm => ?_
    have : ¬ m < k - 1 := by rw [Finset.mem_Ico] at hm; omega
    simp only [hF, this, ↓reduceDIte]
  rw [h3, mul_one]

theorem lamB_apply_box {n k : ℕ} (hk : 2 ≤ k) (l : Fin n) (hl : k - 1 ≤ l.val)
    (S : Fin (k - 1) → Set (Pos d × Pos d)) (B C : Set (Pos d)) (i : Fin n) :
    lamB k l i ((if h : i.val < k - 1 then S ⟨i.val, h⟩ ×ˢ (if i.val = 0 then B else univ)
        else if i = l then (C ×ˢ univ) ×ˢ univ else univ)) =
      (if h : i.val < k - 1 then volume (S ⟨i.val, h⟩) else 1) *
        (if i.val = 0 then volume B else 1) * (if i = l then volume C else 1) := by
  unfold lamB
  by_cases h0 : i.val = 0
  · have h1 : 0 < k - 1 := by omega
    have hil : i ≠ l := fun h => by rw [h] at h0; omega
    simp only [h0, h1, hil, ↓reduceIte, ↓reduceDIte, mul_one]
    exact Measure.prod_prod _ _
  · by_cases h1 : i.val < k - 1
    · have hil : i ≠ l := fun h => by rw [h] at h1; omega
      simp only [h0, h1, hil, ↓reduceIte, ↓reduceDIte, mul_one, Measure.prod_prod, measure_univ]
    · by_cases h2 : i = l
      · subst h2
        simp only [h0, h1, ↓reduceIte, ↓reduceDIte, one_mul, Measure.prod_prod, measure_univ,
          mul_one]
      · simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, mul_one, measure_univ]

/-- **Chart volume**: `(Measure.pi lamB).map Jp` is Lebesgue measure on `Fiv5In d k`. -/
theorem map_Jp_pi_lamB {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (hl : k - 1 ≤ l.val) :
    (Measure.pi (lamB (d := d) k l)).map (Jp hkn hk l) = volF d k := by
  symm
  refine Measure.prod_eq_generateFrom generateFrom_pi generateFrom_prod isPiSystem_pi isPiSystem_prod
    (Measure.FiniteSpanningSetsIn.pi fun _ =>
      ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))).toFiniteSpanningSetsIn)
    ((volume : Measure (Pos d)).toFiniteSpanningSetsIn.prod
      (volume : Measure (Pos d)).toFiniteSpanningSetsIn) ?_
  rintro _ ⟨S, hS, rfl⟩ _ ⟨B, hB, C, hC, rfl⟩
  have hSm : ∀ i, MeasurableSet (S i) := fun i => hS i (mem_univ _)
  have hBm : MeasurableSet B := hB
  have hCm : MeasurableSet C := hC
  set T : ∀ i : Fin n, Set (GX d) := fun i =>
    if h : i.val < k - 1 then S ⟨i.val, h⟩ ×ˢ (if i.val = 0 then B else univ)
      else if i = l then (C ×ˢ univ) ×ˢ univ else univ with hT
  have hTm : ∀ i, MeasurableSet (T i) := fun i => by
    simp only [hT]
    split_ifs
    · exact (hSm _).prod hBm
    · exact (hSm _).prod MeasurableSet.univ
    · exact (hCm.prod MeasurableSet.univ).prod MeasurableSet.univ
    · exact MeasurableSet.univ
  have hpre : Jp hkn hk l ⁻¹' (Set.pi univ S ×ˢ (B ×ˢ C)) = Set.pi univ T := by
    ext x
    simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, true_implies, Jp, hT]
    constructor
    · rintro ⟨hx, hxB, hxC⟩ i
      by_cases h : i.val < k - 1
      · rw [dif_pos h]
        refine ⟨hx ⟨i.val, h⟩, ?_⟩
        split_ifs with h0
        · have : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [this]; exact hxB
        · exact mem_univ _
      · rw [dif_neg h]
        split_ifs with hil
        · subst hil; exact ⟨⟨hxC, mem_univ _⟩, mem_univ _⟩
        · exact mem_univ _
    · intro hx
      refine ⟨fun j => ?_, ?_, ?_⟩
      · have := hx ⟨j.val, by omega⟩
        rw [dif_pos j.isLt] at this
        exact this.1
      · have := hx ⟨0, by omega⟩
        rw [dif_pos (show (0 : ℕ) < k - 1 by omega)] at this
        simpa using this.2
      · have := hx l
        simp only [show ¬ (l.val < k - 1) by omega, ↓reduceDIte, ↓reduceIte, mem_prod, mem_univ,
          and_true] at this
        exact this
  rw [Measure.map_apply (measurable_Jp hkn hk l)
    ((MeasurableSet.univ_pi hSm).prod (hBm.prod hCm)), hpre, Measure.pi_pi]
  simp only [hT]
  simp_rw [lamB_apply_box hk l hl S B C]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_fin_dite hkn (fun j => volume (S j)), Measure.prod_prod,
    Measure.pi_pi]
  have hb : ∏ i : Fin n, (if i.val = 0 then volume B else 1) = volume B := by
    have : ∀ i : Fin n, (i.val = 0) = (i = ⟨0, by omega⟩) := fun i => by
      apply propext; constructor
      · intro h; exact Fin.ext h
      · intro h; rw [h]
    simp_rw [this]
    rw [Finset.prod_ite_eq' Finset.univ (⟨0, by omega⟩ : Fin n)]
    simp
  have hc : ∏ i : Fin n, (if i = l then volume C else 1) = volume C := by
    rw [Finset.prod_ite_eq' Finset.univ l]; simp
  rw [hb, hc, mul_assoc]
  rfl

/-- Products over `Fin n` with at most `k` special factors. -/
theorem prod_le_pow_special {n k : ℕ} (hk : 1 ≤ k) (l : Fin n) (f : Fin n → ℝ≥0∞) {V : ℝ≥0∞} (hV : 1 ≤ V)
    (hsp : ∀ i, (i.val < k - 1 ∨ i = l) → f i ≤ V) (hgen : ∀ i, ¬(i.val < k - 1 ∨ i = l) → f i ≤ 1) :
    ∏ i, f i ≤ V ^ k := by
  classical
  calc ∏ i, f i ≤ ∏ i, (if i.val < k - 1 ∨ i = l then V else 1) := by
        refine Finset.prod_le_prod fun i _ => ?_
        split_ifs with h
        · exact hsp i h
        · exact hgen i h
    _ = V ^ (Finset.univ.filter fun i : Fin n => i.val < k - 1 ∨ i = l).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    _ ≤ V ^ k := by
        refine pow_le_pow_right₀ hV ?_
        have h1 : (Finset.univ.filter fun i : Fin n => i.val < k - 1 ∨ i = l) ⊆
            (Finset.univ.filter fun i : Fin n => i.val < k - 1) ∪ {l} := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          exact hi
        have h2 : (Finset.univ.filter fun i : Fin n => i.val < k - 1).card ≤ k - 1 := by
          calc (Finset.univ.filter fun i : Fin n => i.val < k - 1).card
              ≤ (Finset.range (k - 1)).card := by
                refine Finset.card_le_card_of_injOn (fun i => i.val) (fun i hi => ?_)
                  (fun i _ j _ h => Fin.ext h)
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Finset.mem_coe,
                  Finset.mem_filter] at hi
                simpa using hi
            _ = k - 1 := Finset.card_range _
        calc _ ≤ ((Finset.univ.filter fun i : Fin n => i.val < k - 1) ∪ {l}).card :=
              Finset.card_le_card h1
          _ ≤ (Finset.univ.filter fun i : Fin n => i.val < k - 1).card + ({l} : Finset (Fin n)).card :=
              Finset.card_union_le _ _
          _ ≤ k := by rw [Finset.card_singleton]; omega

/-- **Domination of the group law in the chart variables.** -/
theorem dom_le {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (hl : k - 1 ≤ l.val) {σ : ℝ}
    (e : Pos d) (cC cP : Measure (Pos d)) (pPL : Measure (Q4 d)) (ν0 : Measure (Pos d × ℝ))
    [IsFiniteMeasure cC] [IsFiniteMeasure cP] [IsFiniteMeasure pPL] [IsFiniteMeasure ν0]
    {c1 c2 C0 c : ℝ≥0} (hC : cC ≤ c1 • volume) (hP : cP ≤ c2 • volume)
    (h0 : pPL.map (fun q => (wOf σ q, (nPP e σ q, q.2.2.2))) ≤ C0 • (volume : Measure (Pos d)).prod ν0)
    (hc0 : c1 * c2 * C0 ≤ c) (hc1 : c1 * c2 ≤ c) (hcl : c1 ≤ c) (hc : 1 ≤ c) :
    (Measure.pi fun _ : Fin n => (cC.prod cP).prod pPL).map
        (fun a => (Jp hkn hk l (fun i => (psiB k l σ e i (a i)).1), fun i => (psiB k l σ e i (a i)).2)) ≤
      ((c : ℝ≥0∞) ^ k) • (volF d k).prod (Measure.pi (nuB k l cC cP pPL ν0)) := by
  have : ∀ i, SigmaFinite (nuB k l cC cP pPL ν0 i) := fun i => sigmaFinite_nuB k l cC cP pPL ν0 i
  have hsplit := map_pi_le_of_map_le ((cC.prod cP).prod pPL) (psiB k l σ e)
    (measurable_psiB k l σ e) (lamB k l) (nuB k l cC cP pPL ν0) (cB k l c)
    (psiB_map_le cC cP pPL ν0 k hk l hl e hC hP h0 hc0 hc1 hcl)
  have hm : Measurable (fun (a : Fin n → GA d) =>
      ((fun i => (psiB k l σ e i (a i)).1), fun i => (psiB k l σ e i (a i)).2)) :=
    (measurable_pi_iff.2 fun i => ((measurable_psiB k l σ e i).comp (measurable_pi_apply i)).fst).prodMk
      (measurable_pi_iff.2 fun i => ((measurable_psiB k l σ e i).comp (measurable_pi_apply i)).snd)
  have hJ := measurable_Jp (d := d) hkn hk l
  have hcomp : (fun a : Fin n → GA d =>
      (Jp hkn hk l (fun i => (psiB k l σ e i (a i)).1), fun i => (psiB k l σ e i (a i)).2)) =
      Prod.map (Jp hkn hk l) id ∘ (fun a =>
        ((fun i => (psiB k l σ e i (a i)).1), fun i => (psiB k l σ e i (a i)).2)) := by
    funext a; rfl
  have hprod : ∏ i, ((cB k l c i : ℝ≥0) : ℝ≥0∞) ≤ (c : ℝ≥0∞) ^ k := by
    refine prod_le_pow_special (by omega) l _ (ENNReal.one_le_coe_iff.2 hc) (fun i hi => ?_) (fun i hi => ?_)
    · simp only [cB, hi, ↓reduceIte, le_refl]
    · simp only [cB, hi, ↓reduceIte, ENNReal.coe_one, le_refl]
  rw [hcomp, ← Measure.map_map (hJ.prodMap measurable_id) hm]
  calc ((Measure.pi fun _ : Fin n => (cC.prod cP).prod pPL).map _).map (Prod.map (Jp hkn hk l) id)
      ≤ ((∏ i, ((cB k l c i : ℝ≥0) : ℝ≥0∞)) •
          (Measure.pi (lamB k l)).prod (Measure.pi (nuB k l cC cP pPL ν0))).map
          (Prod.map (Jp hkn hk l) id) := Measure.map_mono hsplit (hJ.prodMap measurable_id)
    _ = (∏ i, ((cB k l c i : ℝ≥0) : ℝ≥0∞)) •
          (volF d k).prod (Measure.pi (nuB k l cC cP pPL ν0)) := by
        rw [Measure.map_smul, ← Measure.map_prod_map _ _ hJ measurable_id, Measure.map_id,
          map_Jp_pi_lamB hkn hk l hl]
        exact (hJ.prodMap measurable_id).aemeasurable
    _ ≤ ((c : ℝ≥0∞) ^ k) • (volF d k).prod (Measure.pi (nuB k l cC cP pPL ν0)) :=
        Measure.le_iff'.2 fun s => by
          rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
          gcongr

/-- Total mass of the rests. -/
theorem pi_nuB_univ_le {n k : ℕ} (hk : 2 ≤ k) (l : Fin n) (hl : k - 1 ≤ l.val) (cC cP : Measure (Pos d))
    (pPL : Measure (Q4 d)) (ν0 : Measure (Pos d × ℝ)) [IsFiniteMeasure cC] [IsFiniteMeasure cP]
    [IsFiniteMeasure pPL] [IsFiniteMeasure ν0] {V : ℝ≥0∞} (hV : 1 ≤ V)
    (h0 : ν0 univ ≤ V) (h1 : pPL univ ≤ V) (hl' : cP univ * pPL univ ≤ V)
    (hg : cC univ * cP univ * pPL univ ≤ 1) :
    Measure.pi (nuB k l cC cP pPL ν0) univ ≤ V ^ k := by
  rw [Measure.pi_univ]
  refine prod_le_pow_special (by omega) l _ hV (fun i hi => ?_) (fun i hi => ?_)
  · unfold nuB
    by_cases h0' : i.val = 0
    · simp only [h0', ↓reduceIte]
      rw [Measure.map_apply measurable_emb0 MeasurableSet.univ, preimage_univ]; exact h0
    · by_cases h1' : i.val < k - 1
      · simp only [h0', h1', ↓reduceIte]
        rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]; exact h1
      · have h2 : i = l := by tauto
        subst h2
        simp only [h0', h1', ↓reduceIte]
        rw [Measure.map_apply measurable_embL MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
          Measure.prod_prod]
        exact hl'
  · unfold nuB
    have h0' : i.val ≠ 0 := by omega
    have h1' : ¬ i.val < k - 1 := by tauto
    have h2' : i ≠ l := by tauto
    simp only [h0', h1', h2', ↓reduceIte]
    rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod]
    exact hg

end KineticRiesz.Impl.LaneS.B3
