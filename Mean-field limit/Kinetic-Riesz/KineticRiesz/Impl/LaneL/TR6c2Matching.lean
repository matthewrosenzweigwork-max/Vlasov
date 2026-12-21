module

public import KineticRiesz.LaneG.RoundKernelComp
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# th:round, node TR6c2 (Lane L, probe L01): matching combinatorics, merge and marginal lemmas.
Copied from Workers/G/probes/trm2/TRM2C1.lean lines 229-571 (G's sections MatchComb, MargConst, MatchStep, MatchMerge).
Imports the staged KineticRiesz.LaneG.RoundKernelComp (TR6c1 rev 3) instead of re-inlining it.
Statement text pending H review (see Workers/L/notes/TR6C2_STATEMENT.txt).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneL.Round

open MeasureTheory Function Finset
open KineticRiesz.Impl.LaneG.Round
open scoped ENNReal

section MatchComb

variable {ι : Type*} [LinearOrder ι]

/-- `τ` is a perfect matching (fixed-point-free involution) of the finite label set `U`, and the identity off `U`. -/
@[expose] def IsMatchOn (U : Finset ι) (τ : ι → ι) : Prop :=
  (∀ i ∈ U, τ i ∈ U ∧ τ i ≠ i ∧ τ (τ i) = i) ∧ ∀ i, i ∉ U → τ i = i

instance [Fintype ι] (U : Finset ι) : DecidablePred (IsMatchOn U) := fun τ => by
  unfold IsMatchOn; infer_instance

/-- All perfect matchings of `U` (as functions on the finite label type). -/
@[expose] def matchings [Fintype ι] (U : Finset ι) : Finset (ι → ι) := Finset.univ.filter (IsMatchOn U)

variable {α : Type*}

/-- Product of edge kernels over the edges `{i, τ i}` of `U` (each edge once, at its smaller end). -/
@[expose] def edgeProd (U : Finset ι) (τ : ι → ι) (O : ι → α → α → ℝ≥0∞) (y : ι → α) : ℝ≥0∞ :=
  ∏ i ∈ U.filter (fun i => i < τ i), O i (y i) (y (τ i))

/-- Splitting off the edge at its smaller end `i0`. -/
theorem filter_split {U : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ U, τ i ∈ U ∧ τ i ≠ i ∧ τ (τ i) = i)
    {i0 : ι} (hi0 : i0 ∈ U) (hlt : i0 < τ i0) :
    U.filter (fun i => i < τ i) = insert i0 (((U.erase i0).erase (τ i0)).filter (fun i => i < τ i)) ∧
      i0 ∉ ((U.erase i0).erase (τ i0)).filter (fun i => i < τ i) := by
  refine ⟨?_, by simp⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hiU, hi⟩
    by_cases h0 : i = i0
    · exact Or.inl h0
    · refine Or.inr ⟨⟨?_, h0, hiU⟩, hi⟩
      rintro rfl
      rw [(hτ i0 hi0).2.2] at hi
      exact absurd (hlt.trans hi) (lt_irrefl _)
  · rintro (rfl | ⟨⟨_, _, hiU⟩, hi⟩)
    · exact ⟨hi0, hlt⟩
    · exact ⟨hiU, hi⟩

theorem edgeProd_split {U : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ U, τ i ∈ U ∧ τ i ≠ i ∧ τ (τ i) = i)
    {i0 : ι} (hi0 : i0 ∈ U) (hlt : i0 < τ i0) (O : ι → α → α → ℝ≥0∞) (y : ι → α) :
    edgeProd U τ O y = O i0 (y i0) (y (τ i0)) * edgeProd ((U.erase i0).erase (τ i0)) τ O y := by
  obtain ⟨h1, h2⟩ := filter_split hτ hi0 hlt
  unfold edgeProd
  rw [h1, Finset.prod_insert h2]

theorem edgeSum_split {U : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ U, τ i ∈ U ∧ τ i ≠ i ∧ τ (τ i) = i)
    {i0 : ι} (hi0 : i0 ∈ U) (hlt : i0 < τ i0) (ℓ : ι → ℕ) :
    ∑ i ∈ U.filter (fun i => i < τ i), ℓ i =
      ℓ i0 + ∑ i ∈ ((U.erase i0).erase (τ i0)).filter (fun i => i < τ i), ℓ i := by
  obtain ⟨h1, h2⟩ := filter_split hτ hi0 hlt
  rw [h1, Finset.sum_insert h2]

/-- Restriction of a matching after removing the edge `{a, c}`. -/
theorem isMatchOn_erase {U : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ U, τ i ∈ U ∧ τ i ≠ i ∧ τ (τ i) = i)
    {a : ι} (ha : a ∈ U) : ∀ i ∈ (U.erase a).erase (τ a),
      τ i ∈ (U.erase a).erase (τ a) ∧ τ i ≠ i ∧ τ (τ i) = i := by
  intro i hi
  simp only [Finset.mem_erase] at hi
  obtain ⟨hia, hia', hiU⟩ := hi
  obtain ⟨h1, h2, h3⟩ := hτ i hiU
  refine ⟨?_, h2, h3⟩
  simp only [Finset.mem_erase]
  exact ⟨fun h => hia' (by rw [← h3, h, (hτ a ha).2.2]), fun h => hia (by rw [← h3, h]), h1⟩

theorem edgeProd_congr {U : Finset ι} {τ τ' : ι → ι} {O O' : ι → α → α → ℝ≥0∞}
    (hτ : ∀ i ∈ U, τ' i = τ i) (hO : ∀ i ∈ U, O' i = O i) (y : ι → α) :
    edgeProd U τ' O' y = edgeProd U τ O y := by
  unfold edgeProd
  rw [Finset.filter_congr fun i hi => by rw [hτ i hi]]
  exact Finset.prod_congr rfl fun i hi => by
    have hiU := (Finset.mem_filter.1 hi).1
    rw [hτ i hiU, hO i hiU]

theorem edgeSum_congr {U : Finset ι} {τ τ' : ι → ι} {ℓ ℓ' : ι → ℕ}
    (hτ : ∀ i ∈ U, τ' i = τ i) (hℓ : ∀ i ∈ U, ℓ' i = ℓ i) :
    ∑ i ∈ U.filter (fun i => i < τ' i), ℓ' i = ∑ i ∈ U.filter (fun i => i < τ i), ℓ i := by
  rw [Finset.filter_congr fun i hi => by rw [hτ i hi]]
  exact Finset.sum_congr rfl fun i hi => hℓ i (Finset.mem_filter.1 hi).1

/-- The edge product does not see labels outside `U ∪ τ U`. -/
theorem edgeProd_update {U : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ U, τ i ∈ U) {a : ι} (ha : a ∉ U)
    (O : ι → α → α → ℝ≥0∞) (y : ι → α) (x : α) :
    edgeProd U τ O (update y a x) = edgeProd U τ O y := by
  unfold edgeProd
  refine Finset.prod_congr rfl fun i hi => ?_
  have hiU := (Finset.mem_filter.1 hi).1
  have h1 : i ≠ a := fun h => ha (h ▸ hiU)
  have h2 : τ i ≠ a := fun h => ha (h ▸ hτ i hiU)
  rw [update_of_ne h1, update_of_ne h2]

end MatchComb

section MargConst

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [SigmaFinite P]
variable {ι : Type*} [DecidableEq ι]

omit [SigmaFinite P] in
theorem lmarginal_const_mul (s : Finset ι) (C : ℝ≥0∞) {f : (ι → α) → ℝ≥0∞} (hf : Measurable f)
    (y : ι → α) :
    (∫⋯∫⁻_s, (fun y => C * f y) ∂fun _ => P) y = C * (∫⋯∫⁻_s, f ∂fun _ => P) y := by
  simp only [lmarginal]
  exact lintegral_const_mul _ (hf.comp measurable_updateFinset)

theorem measurable_edgeProd {ι : Type*} [LinearOrder ι] (U : Finset ι) (τ : ι → ι)
    {O : ι → α → α → ℝ≥0∞} (hO : ∀ i, Measurable (uncurry (O i))) :
    Measurable (edgeProd U τ O) := by
  unfold edgeProd
  refine Finset.measurable_prod _ fun i _ => ?_
  have h2 : Measurable (fun y : ι → α => (y i, y (τ i))) := by fun_prop
  exact (hO i).comp h2

end MargConst

section MatchStep

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [SigmaFinite P]
variable {ι : Type*} [LinearOrder ι]

/-- The pair integral `∫_{P^{⊗U}} ∏_σ O ∏_τ k` (as an `lmarginal`, constant in the labels of `U`). -/
@[expose] def pairInt (k : α → α → ℝ≥0∞) (U : Finset ι) (σ : ι → ι) (O : ι → α → α → ℝ≥0∞) (τ : ι → ι)
    (y : ι → α) : ℝ≥0∞ :=
  (∫⋯∫⁻_U, (fun y => edgeProd U σ O y * edgeProd U τ (fun _ => k) y) ∂fun _ => P) y

omit [SigmaFinite P] in
theorem pairInt_congr {k : α → α → ℝ≥0∞} {U : Finset ι} {σ σ' τ τ' : ι → ι} {O O' : ι → α → α → ℝ≥0∞}
    (hσ : ∀ i ∈ U, σ' i = σ i) (hO : ∀ i ∈ U, O' i = O i) (hτ : ∀ i ∈ U, τ' i = τ i) (y : ι → α) :
    pairInt P k U σ' O' τ' y = pairInt P k U σ O τ y := by
  unfold pairInt
  congr 1
  funext y
  rw [edgeProd_congr hσ hO, edgeProd_congr (O := fun _ => k) (O' := fun _ => k) hτ fun _ _ => rfl]

omit [MeasurableSpace α] in
/-- Splitting off the edge `{i0, σ i0}` at either end (uses the consistency `O (σ i) x z = O i z x`). -/
theorem edgeProd_split_any {U : Finset ι} {σ : ι → ι} (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i)
    {O : ι → α → α → ℝ≥0∞} (hcons : ∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x) {i0 : ι} (hi0 : i0 ∈ U)
    (y : ι → α) :
    edgeProd U σ O y = O i0 (y i0) (y (σ i0)) * edgeProd ((U.erase i0).erase (σ i0)) σ O y := by
  rcases lt_or_gt_of_ne (hσ i0 hi0).2.1 with h | h
  · have hj := (hσ i0 hi0).1
    have hlt : σ i0 < σ (σ i0) := by rw [(hσ i0 hi0).2.2]; exact h
    rw [edgeProd_split hσ hj hlt, (hσ i0 hi0).2.2, hcons i0 hi0, Finset.erase_right_comm]
  · exact edgeProd_split hσ hi0 h O y

theorem edgeSum_split_any {U : Finset ι} {σ : ι → ι} (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i)
    {ℓ : ι → ℕ} (hℓ : ∀ i ∈ U, ℓ (σ i) = ℓ i) {i0 : ι} (hi0 : i0 ∈ U) :
    ∑ i ∈ U.filter (fun i => i < σ i), ℓ i =
      ℓ i0 + ∑ i ∈ ((U.erase i0).erase (σ i0)).filter (fun i => i < σ i), ℓ i := by
  rcases lt_or_gt_of_ne (hσ i0 hi0).2.1 with h | h
  · have hj := (hσ i0 hi0).1
    have hlt : σ i0 < σ (σ i0) := by rw [(hσ i0 hi0).2.2]; exact h
    rw [edgeSum_split hσ hj hlt, (hσ i0 hi0).2.2, hℓ i0 hi0, Finset.erase_right_comm]
  · exact edgeSum_split hσ hi0 h ℓ

omit [MeasurableSpace α] in
theorem edgeProd_update_two {U : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ U, τ i ∈ U) {a c : ι} (ha : a ∉ U)
    (hc : c ∉ U) (O : ι → α → α → ℝ≥0∞) :
    (∀ y x, edgeProd U τ O (update y a x) = edgeProd U τ O y) ∧
      ∀ y x, edgeProd U τ O (update y c x) = edgeProd U τ O y :=
  ⟨edgeProd_update hτ ha O, edgeProd_update hτ hc O⟩

/-- `U = (U ∖ {a, c}) ∪ {a, c}` as an `lmarginal` split. -/
theorem lmarginal_split_pair {U : Finset ι} {a c : ι} (ha : a ∈ U) (hc : c ∈ U) (hac : a ≠ c)
    (f : (ι → α) → ℝ≥0∞) (hf : Measurable f) :
    (∫⋯∫⁻_U, f ∂fun _ => P) = ∫⋯∫⁻_((U.erase a).erase c), (∫⋯∫⁻_{a, c}, f ∂fun _ => P) ∂fun _ => P := by
  have hU : ((U.erase a).erase c) ∪ {a, c} = U := by
    ext i
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨_, _, h⟩ | rfl | rfl) <;> assumption
    · intro h
      by_cases h1 : i = a
      · exact Or.inr (Or.inl h1)
      by_cases h2 : i = c
      · exact Or.inr (Or.inr h2)
      exact Or.inl ⟨h2, h1, h⟩
  have hd : Disjoint ((U.erase a).erase c) {a, c} := by
    rw [Finset.disjoint_left]
    intro i hi
    simp only [Finset.mem_erase] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hi.2.1, hi.1⟩
  have := lmarginal_union (μ := fun _ : ι => P) f hf hd
  rw [hU] at this
  exact this

/-- Exposing a closing edge `τ a = σ a`. -/
theorem pairInt_close {k : α → α → ℝ≥0∞} (hk : Measurable (uncurry k)) {U : Finset ι} {σ τ : ι → ι}
    {O : ι → α → α → ℝ≥0∞} (hO : ∀ i, Measurable (uncurry (O i)))
    (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) (hτ : ∀ i ∈ U, τ i ∈ U ∧ τ i ≠ i ∧ τ (τ i) = i)
    {a : ι} (ha : a ∈ U) (hlt : a < σ a) (hτa : τ a = σ a) (y : ι → α) :
    pairInt P k U σ O τ y =
      (∫⁻ x, ∫⁻ z, O a x z * k x z ∂P ∂P) * pairInt P k ((U.erase a).erase (σ a)) σ O τ y := by
  have hc : σ a ∈ U := (hσ a ha).1
  have hac : a ≠ σ a := (hσ a ha).2.1.symm
  have hσ' := isMatchOn_erase hσ ha
  have hτ' := isMatchOn_erase hτ ha
  rw [hτa] at hτ'
  have haU' : a ∉ (U.erase a).erase (σ a) := by simp
  have hcU' : σ a ∉ (U.erase a).erase (σ a) := by simp
  have hkk : ∀ _ : ι, Measurable (uncurry k) := fun _ => hk
  have hFm : Measurable fun y => edgeProd U σ O y * edgeProd U τ (fun _ => k) y :=
    (measurable_edgeProd U σ hO).mul (measurable_edgeProd U τ hkk)
  have hGm : Measurable fun y => edgeProd ((U.erase a).erase (σ a)) σ O y *
      edgeProd ((U.erase a).erase (σ a)) τ (fun _ => k) y :=
    (measurable_edgeProd _ σ hO).mul (measurable_edgeProd _ τ hkk)
  have hsplit : (fun y => edgeProd U σ O y * edgeProd U τ (fun _ => k) y) =
      fun y => (edgeProd ((U.erase a).erase (σ a)) σ O y *
        edgeProd ((U.erase a).erase (σ a)) τ (fun _ => k) y) * (O a (y a) (y (σ a)) * k (y a) (y (σ a))) := by
    funext y
    rw [edgeProd_split hσ ha hlt, edgeProd_split hτ ha (hτa ▸ hlt), hτa]
    ring
  have hGa : ∀ y x, (fun y => edgeProd ((U.erase a).erase (σ a)) σ O y *
      edgeProd ((U.erase a).erase (σ a)) τ (fun _ => k) y) (update y a x) =
      (fun y => edgeProd ((U.erase a).erase (σ a)) σ O y *
        edgeProd ((U.erase a).erase (σ a)) τ (fun _ => k) y) y := fun y x => by
    simp only [edgeProd_update (fun i hi => (hσ' i hi).1) haU',
      edgeProd_update (fun i hi => (hτ' i hi).1) haU']
  have hGc : ∀ y x, (fun y => edgeProd ((U.erase a).erase (σ a)) σ O y *
      edgeProd ((U.erase a).erase (σ a)) τ (fun _ => k) y) (update y (σ a) x) =
      (fun y => edgeProd ((U.erase a).erase (σ a)) σ O y *
        edgeProd ((U.erase a).erase (σ a)) τ (fun _ => k) y) y := fun y x => by
    simp only [edgeProd_update (fun i hi => (hσ' i hi).1) hcU',
      edgeProd_update (fun i hi => (hτ' i hi).1) hcU']
  unfold pairInt
  rw [lmarginal_split_pair P ha hc hac _ hFm, hsplit]
  have hin := lmarginal_close P hac hGm hGa hGc (hO a) hk

  have hin' : (∫⋯∫⁻_{a, σ a}, (fun y => (edgeProd ((U.erase a).erase (σ a)) σ O y *
        edgeProd ((U.erase a).erase (σ a)) τ (fun _ => k) y) * (O a (y a) (y (σ a)) * k (y a) (y (σ a))))
        ∂fun _ => P) =
      fun y => (∫⁻ x, ∫⁻ z, O a x z * k x z ∂P ∂P) * (edgeProd ((U.erase a).erase (σ a)) σ O y *
        edgeProd ((U.erase a).erase (σ a)) τ (fun _ => k) y) := by
    funext y
    rw [hin y, mul_comm]
  rw [hin', lmarginal_const_mul P _ _ hGm]

end MatchStep

section MatchMerge

variable {α : Type*} [MeasurableSpace α] (P : Measure α)
variable {ι : Type*} [LinearOrder ι]

/-- Second matching after merging the paths through `{a, c}`: `σ a ↔ σ c`. -/
@[expose] def mergeσ (σ : ι → ι) (a c : ι) : ι → ι := update (update σ (σ a) (σ c)) (σ c) (σ a)

/-- Merged path kernel `O_{σ a} ∘ k ∘ O_c` (from `σ a` to `σ c`). -/
@[expose] def mergeK (k : α → α → ℝ≥0∞) (O : ι → α → α → ℝ≥0∞) (σ : ι → ι) (a c : ι) : α → α → ℝ≥0∞ :=
  kcomp P (kcomp P (O (σ a)) k) (O c)

/-- Path kernels after the merge (the reverse kernel at `σ c`). -/
@[expose] def mergeO (k : α → α → ℝ≥0∞) (O : ι → α → α → ℝ≥0∞) (σ : ι → ι) (a c : ι) :
    ι → α → α → ℝ≥0∞ :=
  update (update O (σ a) (mergeK P k O σ a c)) (σ c) (fun x z => mergeK P k O σ a c z x)

/-- Path lengths after the merge. -/
@[expose] def mergeℓ (ℓ : ι → ℕ) (σ : ι → ι) (a c : ι) : ι → ℕ :=
  update (update ℓ (σ a) (ℓ (σ a) + 1 + ℓ c)) (σ c) (ℓ (σ a) + 1 + ℓ c)

/-- The facts about `a, c, σ a, σ c` used in a merge. -/
theorem merge_facts {U : Finset ι} {σ : ι → ι} (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i)
    {a c : ι} (ha : a ∈ U) (hc : c ∈ U) (hca : c ≠ a) (hcσ : c ≠ σ a) :
    σ a ≠ a ∧ σ a ≠ c ∧ σ c ≠ a ∧ σ c ≠ c ∧ σ a ≠ σ c := by
  refine ⟨(hσ a ha).2.1, fun h => hcσ h.symm, fun h => hcσ ?_, (hσ c hc).2.1, fun h => hca ?_⟩
  · rw [← h, (hσ c hc).2.2]
  · rw [← (hσ c hc).2.2, ← h, (hσ a ha).2.2]

theorem mergeσ_match {U : Finset ι} {σ : ι → ι} (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i)
    {a c : ι} (ha : a ∈ U) (hc : c ∈ U) (hca : c ≠ a) (hcσ : c ≠ σ a) :
    ∀ i ∈ (U.erase a).erase c, mergeσ σ a c i ∈ (U.erase a).erase c ∧ mergeσ σ a c i ≠ i ∧
      mergeσ σ a c (mergeσ σ a c i) = i := by
  obtain ⟨hpa, hpc, hqa, hqc, hpq⟩ := merge_facts hσ ha hc hca hcσ
  have hpU := (hσ a ha).1
  have hqU := (hσ c hc).1
  intro i hi
  simp only [Finset.mem_erase] at hi
  obtain ⟨hic, hia, hiU⟩ := hi
  unfold mergeσ
  by_cases hiq : i = σ c
  · subst hiq
    simp only [update_self, update_of_ne hpq, Finset.mem_erase]
    exact ⟨⟨hpc, hpa, hpU⟩, hpq, trivial⟩
  by_cases hip : i = σ a
  · subst hip
    simp only [update_of_ne hpq, update_self, update_of_ne hpq.symm, Finset.mem_erase]
    exact ⟨⟨hqc, hqa, hqU⟩, hpq.symm, trivial⟩
  have h1 : σ i ≠ σ a := fun h => hia (by rw [← (hσ i hiU).2.2, h, (hσ a ha).2.2])
  have h2 : σ i ≠ σ c := fun h => hic (by rw [← (hσ i hiU).2.2, h, (hσ c hc).2.2])
  have h3 : σ i ≠ a := fun h => hip (by rw [← h, (hσ i hiU).2.2])
  have h4 : σ i ≠ c := fun h => hiq (by rw [← h, (hσ i hiU).2.2])
  rw [update_of_ne hiq, update_of_ne hip, update_of_ne h2, update_of_ne h1]
  simp only [Finset.mem_erase]
  exact ⟨⟨h4, h3, (hσ i hiU).1⟩, (hσ i hiU).2.1, (hσ i hiU).2.2⟩

/-- Membership and value facts for the merged matching (Lane L helpers; statements are G's). -/
theorem mergeσ_ne {σ : ι → ι} {a c i : ι} (h1 : i ≠ σ a) (h2 : i ≠ σ c) :
    mergeσ σ a c i = σ i := by
  unfold mergeσ; rw [update_of_ne h2, update_of_ne h1]

theorem mergeσ_σa {σ : ι → ι} {a c : ι} (hpq : σ a ≠ σ c) : mergeσ σ a c (σ a) = σ c := by
  unfold mergeσ; rw [update_of_ne hpq, update_self]

theorem mergeσ_σc {σ : ι → ι} {a c : ι} : mergeσ σ a c (σ c) = σ a := by
  unfold mergeσ; rw [update_self]

theorem mergeO_ne (k : α → α → ℝ≥0∞) (O : ι → α → α → ℝ≥0∞) (σ : ι → ι) {a c i : ι}
    (h1 : i ≠ σ a) (h2 : i ≠ σ c) : mergeO P k O σ a c i = O i := by
  unfold mergeO; rw [update_of_ne h2, update_of_ne h1]

theorem mergeO_σa (k : α → α → ℝ≥0∞) (O : ι → α → α → ℝ≥0∞) (σ : ι → ι) (a c : ι)
    (hpq : σ a ≠ σ c) : mergeO P k O σ a c (σ a) = mergeK P k O σ a c := by
  unfold mergeO; rw [update_of_ne hpq, update_self]

theorem mergeO_σc (k : α → α → ℝ≥0∞) (O : ι → α → α → ℝ≥0∞) (σ : ι → ι) (a c : ι) :
    mergeO P k O σ a c (σ c) = fun x z => mergeK P k O σ a c z x := by
  unfold mergeO; rw [update_self]

theorem mergeℓ_ne (ℓ : ι → ℕ) (σ : ι → ι) {a c i : ι} (h1 : i ≠ σ a) (h2 : i ≠ σ c) :
    mergeℓ ℓ σ a c i = ℓ i := by
  unfold mergeℓ; rw [update_of_ne h2, update_of_ne h1]

theorem mergeℓ_σa (ℓ : ι → ℕ) (σ : ι → ι) (a c : ι) (hpq : σ a ≠ σ c) :
    mergeℓ ℓ σ a c (σ a) = ℓ (σ a) + 1 + ℓ c := by
  unfold mergeℓ; rw [update_of_ne hpq, update_self]

theorem mergeℓ_σc (ℓ : ι → ℕ) (σ : ι → ι) (a c : ι) :
    mergeℓ ℓ σ a c (σ c) = ℓ (σ a) + 1 + ℓ c := by
  unfold mergeℓ; rw [update_self]

theorem mergeO_cons {k : α → α → ℝ≥0∞} {U : Finset ι} {σ : ι → ι}
    (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) {O : ι → α → α → ℝ≥0∞}
    (hcons : ∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x)
    {a c : ι} (ha : a ∈ U) (hc : c ∈ U) (hca : c ≠ a) (hcσ : c ≠ σ a) :
    ∀ i ∈ (U.erase a).erase c, ∀ x z,
      mergeO P k O σ a c (mergeσ σ a c i) x z = mergeO P k O σ a c i z x := by
  obtain ⟨hpa, hpc, hqa, hqc, hpq⟩ := merge_facts hσ ha hc hca hcσ
  intro i hi x z
  simp only [Finset.mem_erase] at hi
  obtain ⟨hic, hia, hiU⟩ := hi
  by_cases hiq : i = σ c
  · subst hiq
    rw [mergeσ_σc, mergeO_σa P k O σ a c hpq, mergeO_σc P k O σ a c]
  by_cases hip : i = σ a
  · subst hip
    rw [mergeσ_σa hpq, mergeO_σc P k O σ a c, mergeO_σa P k O σ a c hpq]
  have h1 : σ i ≠ σ a := fun h => hia (by rw [← (hσ i hiU).2.2, h, (hσ a ha).2.2])
  have h2 : σ i ≠ σ c := fun h => hic (by rw [← (hσ i hiU).2.2, h, (hσ c hc).2.2])
  rw [mergeσ_ne hip hiq, mergeO_ne P k O σ h1 h2, mergeO_ne P k O σ hip hiq]
  exact hcons i hiU x z

theorem mergeℓ_cons {U : Finset ι} {σ : ι → ι} (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i)
    {ℓ : ι → ℕ} (hℓ : ∀ i ∈ U, ℓ (σ i) = ℓ i)
    {a c : ι} (ha : a ∈ U) (hc : c ∈ U) (hca : c ≠ a) (hcσ : c ≠ σ a) :
    ∀ i ∈ (U.erase a).erase c, mergeℓ ℓ σ a c (mergeσ σ a c i) = mergeℓ ℓ σ a c i := by
  obtain ⟨hpa, hpc, hqa, hqc, hpq⟩ := merge_facts hσ ha hc hca hcσ
  intro i hi
  simp only [Finset.mem_erase] at hi
  obtain ⟨hic, hia, hiU⟩ := hi
  by_cases hiq : i = σ c
  · subst hiq
    rw [mergeσ_σc, mergeℓ_σa ℓ σ a c hpq, mergeℓ_σc ℓ σ a c]
  by_cases hip : i = σ a
  · subst hip
    rw [mergeσ_σa hpq, mergeℓ_σc ℓ σ a c, mergeℓ_σa ℓ σ a c hpq]
  have h1 : σ i ≠ σ a := fun h => hia (by rw [← (hσ i hiU).2.2, h, (hσ a ha).2.2])
  have h2 : σ i ≠ σ c := fun h => hic (by rw [← (hσ i hiU).2.2, h, (hσ c hc).2.2])
  rw [mergeσ_ne hip hiq, mergeℓ_ne ℓ σ h1 h2, mergeℓ_ne ℓ σ hip hiq]
  exact hℓ i hiU

end MatchMerge

end KineticRiesz.Impl.LaneL.Round
end
end
