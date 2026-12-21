module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import KineticRiesz.Frozen.LaneG.DensLaw
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import KineticRiesz.Frozen.LaneH.IsProbDens
public import KineticRiesz.Frozen.LaneH.CenterEvent
public import KineticRiesz.Frozen.LaneH.ParamLaw
public import KineticRiesz.Frozen.LaneH.RestrictDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Deletion core for sec:many (the development workspace, LANE B)

Generic separation-probability bounds for i.i.d. configurations (source l.6139ff, used at
l.7681-7684, l.7833-7834, l.7846-7848): the insertion step, the deletion ratio
`(1 - (n+k) q)^k P(Sep_n) ≤ P(Sep_{n+k})`, positivity, permutation invariance, the product
upper bound used for deleting a block of indices, and the neighbourhood bound for `c ⊗ p`
with `c ≤ M`; step 4 (counting concentration given separation, `pos_sep_bad_le`); (a)
`centerEvent_eventually_pos` (+ `paramLaw_eventually_isProbabilityMeasure`); (b)
`paramLaw_map_firstK_le`; the sup bridge `restrictDensity_kind_bddAbove`. Internal
helpers only; no frozen statement is restated here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
public section
noncomputable section
namespace KineticRiesz.Impl.Deletion
open MeasureTheory
open scoped ENNReal

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- Pairwise `δ`-separation of the `g`-images of a configuration indexed by `ι`. -/
def sepSet (g : α → E) (δ : ℝ) (ι : Type*) : Set (ι → α) :=
  {ϖ | ∀ i j, i ≠ j → δ < ‖g (ϖ i) - g (ϖ j)‖}

theorem measurableSet_sepSet {g : α → E} (hg : Measurable g) (δ : ℝ) (ι : Type*) [Countable ι] :
    MeasurableSet (sepSet g δ ι) := by
  have : sepSet g δ ι = ⋂ i, ⋂ j, {ϖ : ι → α | i ≠ j → δ < ‖g (ϖ i) - g (ϖ j)‖} := by
    ext ϖ; simp [sepSet]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, forall_const]
    exact measurableSet_lt measurable_const
      (((hg.comp (measurable_pi_apply i)).sub (hg.comp (measurable_pi_apply j))).norm)

theorem insertNth_mem_sepSet {g : α → E} {δ : ℝ} {n : ℕ} (i : Fin (n + 1)) {y : α}
    {a : Fin n → α} (ha : a ∈ sepSet g δ (Fin n)) (hy : ∀ j, δ < ‖g y - g (a j)‖) :
    (Fin.insertNth i y a : Fin (n + 1) → α) ∈ sepSet g δ (Fin (n + 1)) := by
  intro k l hkl
  rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨k, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove i l with hl | ⟨l, rfl⟩
  · exact absurd (hk.trans hl.symm) hkl
  · subst hk; simpa using hy l
  · subst hl; simpa [norm_sub_rev] using hy k
  · have : k ≠ l := fun h => hkl (h ▸ rfl)
    simpa using ha k l this

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A point avoiding the `δ`-neighbourhoods of `n` given points has probability `≥ 1 - n q`. -/
theorem one_sub_le_measure_far (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ)
    (q : ℝ≥0∞) (hq : ∀ x, μ {y | ‖g y - g x‖ ≤ δ} ≤ q) {n : ℕ} (b : Fin n → α) :
    1 - n * q ≤ μ {x | ∀ j, δ < ‖g x - g (b j)‖} := by
  set F := {x | ∀ j, δ < ‖g x - g (b j)‖}
  have hc : Fᶜ ⊆ ⋃ j, {y | ‖g y - g (b j)‖ ≤ δ} := by
    intro x hx
    simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hx
    simpa using hx
  have h1 : μ Fᶜ ≤ n * q := by
    calc μ Fᶜ ≤ μ (⋃ j, {y | ‖g y - g (b j)‖ ≤ δ}) := measure_mono hc
      _ ≤ ∑ j, μ {y | ‖g y - g (b j)‖ ≤ δ} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin n, q := Finset.sum_le_sum fun j _ => hq (b j)
      _ = n * q := by simp
  have h2 : 1 ≤ μ F + μ Fᶜ := by
    calc (1 : ℝ≥0∞) = μ (F ∪ Fᶜ) := by simp
      _ ≤ μ F + μ Fᶜ := measure_union_le _ _
  calc 1 - n * q ≤ 1 - μ Fᶜ := tsub_le_tsub_left h1 _
    _ ≤ μ F := tsub_le_iff_right.2 h2

/-- Insertion step: adding one independent point keeps separation with probability `≥ 1 - n q`. -/
theorem sep_succ_ge (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E} (hg : Measurable g)
    (δ : ℝ) (q : ℝ≥0∞) (hq : ∀ x, μ {y | ‖g y - g x‖ ≤ δ} ≤ q) (n : ℕ) :
    (1 - n * q) * Measure.pi (fun _ : Fin n => μ) (sepSet g δ (Fin n)) ≤
      Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1))) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)
  set π := Measure.pi (fun _ : Fin n => μ)
  have hS := measurableSet_sepSet hg δ (Fin (n + 1))
  rw [← hmp.symm.measure_preimage hS.nullMeasurableSet]
  set T : Set (α × (Fin n → α)) :=
    {p | p.2 ∈ sepSet g δ (Fin n) ∧ ∀ j, δ < ‖g p.1 - g (p.2 j)‖} with hTdef
  have hT : MeasurableSet T := by
    refine (measurable_snd (measurableSet_sepSet hg δ (Fin n))).inter ?_
    have : {p : α × (Fin n → α) | ∀ j, δ < ‖g p.1 - g (p.2 j)‖} =
        ⋂ j, {p | δ < ‖g p.1 - g (p.2 j)‖} := by ext; simp
    have h2 : MeasurableSet {p : α × (Fin n → α) | ∀ j, δ < ‖g p.1 - g (p.2 j)‖} :=
      this ▸ MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      ((hg.comp measurable_fst).sub (hg.comp ((measurable_pi_apply j).comp measurable_snd))).norm
    exact h2
  have hsub : T ⊆ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (Fin.last n)).symm ⁻¹'
      sepSet g δ (Fin (n + 1)) := by
    rintro ⟨y, a⟩ ⟨ha, hy⟩
    have := insertNth_mem_sepSet (Fin.last n) ha hy
    simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact this
  refine le_trans ?_ (measure_mono hsub)
  change (1 - n * q) * π (sepSet g δ (Fin n)) ≤ (μ.prod π) T
  rw [Measure.prod_apply_symm hT, ← lintegral_indicator_const (measurableSet_sepSet hg δ (Fin n))]
  refine lintegral_mono fun b => ?_
  by_cases hb : b ∈ sepSet g δ (Fin n)
  · rw [Set.indicator_of_mem hb]
    refine (one_sub_le_measure_far μ g δ q hq b).trans (measure_mono ?_)
    intro x hx
    exact ⟨hb, hx⟩
  · rw [Set.indicator_of_notMem hb]
    exact bot_le

omit [SecondCountableTopology E] [BorelSpace E] [MeasurableSpace E] in
theorem sepSet_fin_zero (g : α → E) (δ : ℝ) : sepSet g δ (Fin 0) = Set.univ := by
  ext ϖ; simp only [Set.mem_univ, iff_true]; intro i; exact i.elim0

/-- Deletion ratio: adding `k` points to `n` separated ones costs at most a factor
`(1 - (n+k) q)^k`. -/
theorem sep_add_ge (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E} (hg : Measurable g)
    (δ : ℝ) (q : ℝ≥0∞) (hq : ∀ x, μ {y | ‖g y - g x‖ ≤ δ} ≤ q) (n k : ℕ) :
    (1 - ((n + k : ℕ) : ℝ≥0∞) * q) ^ k * Measure.pi (fun _ : Fin n => μ) (sepSet g δ (Fin n)) ≤
      Measure.pi (fun _ : Fin (n + k) => μ) (sepSet g δ (Fin (n + k))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : (1 - ((n + (k + 1) : ℕ) : ℝ≥0∞) * q) ≤ 1 - ((n + k : ℕ) : ℝ≥0∞) * q := by
      refine tsub_le_tsub_left (mul_le_mul_left ?_ _) _
      exact_mod_cast (by omega : n + k ≤ n + (k + 1))
    have hmono' : (1 - ((n + (k + 1) : ℕ) : ℝ≥0∞) * q) ^ k ≤
        (1 - ((n + k : ℕ) : ℝ≥0∞) * q) ^ k := pow_le_pow_left' hmono k
    calc (1 - ((n + (k + 1) : ℕ) : ℝ≥0∞) * q) ^ (k + 1) *
          Measure.pi (fun _ : Fin n => μ) (sepSet g δ (Fin n))
        ≤ (1 - ((n + k : ℕ) : ℝ≥0∞) * q) * ((1 - ((n + k : ℕ) : ℝ≥0∞) * q) ^ k *
          Measure.pi (fun _ : Fin n => μ) (sepSet g δ (Fin n))) := by
          rw [pow_succ, mul_comm _ (1 - ((n + (k + 1) : ℕ) : ℝ≥0∞) * q), mul_assoc]
          gcongr
      _ ≤ (1 - ((n + k : ℕ) : ℝ≥0∞) * q) *
          Measure.pi (fun _ : Fin (n + k) => μ) (sepSet g δ (Fin (n + k))) := by gcongr
      _ ≤ _ := sep_succ_ge μ hg δ q hq (n + k)

/-- Separation lower bound: `(1 - n q)^n ≤ P(Sep_n)`. -/
theorem pow_le_sep (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E} (hg : Measurable g)
    (δ : ℝ) (q : ℝ≥0∞) (hq : ∀ x, μ {y | ‖g y - g x‖ ≤ δ} ≤ q) (n : ℕ) :
    (1 - (n : ℝ≥0∞) * q) ^ n ≤ Measure.pi (fun _ : Fin n => μ) (sepSet g δ (Fin n)) := by
  have h := sep_add_ge μ hg δ q hq 0 n
  simp only [sepSet_fin_zero, measure_univ, mul_one] at h
  rwa [Nat.zero_add] at h

theorem sep_ne_zero (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E} (hg : Measurable g)
    (δ : ℝ) (q : ℝ≥0∞) (hq : ∀ x, μ {y | ‖g y - g x‖ ≤ δ} ≤ q) {n : ℕ} (hn : (n : ℝ≥0∞) * q < 1) :
    Measure.pi (fun _ : Fin n => μ) (sepSet g δ (Fin n)) ≠ 0 :=
  (pow_ne_zero n (tsub_pos_iff_lt.2 hn).ne').bot_lt.trans_le (pow_le_sep μ hg δ q hq n) |>.ne'

omit [SecondCountableTopology E] [BorelSpace E] [MeasurableSpace E] in
theorem sepSet_preimage_arrowCongr {ι ι' : Type*} (g : α → E) (δ : ℝ) (e : ι ≃ ι') :
    (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl α)) ⁻¹' sepSet g δ ι' = sepSet g δ ι := by
  ext ϖ
  simp only [Set.mem_preimage, sepSet, Set.mem_ofPred_eq, MeasurableEquiv.arrowCongr',
    MeasurableEquiv.coe_mk, Equiv.arrowCongr', Equiv.arrowCongr_apply, MeasurableEquiv.refl,
    Function.comp_apply]
  constructor
  · intro h i j hij
    simpa using h (e i) (e j) (e.injective.ne hij)
  · intro h i j hij
    exact h _ _ (e.symm.injective.ne hij)

/-- The separation probability depends only on the cardinality of the index type. -/
theorem pi_sepSet_congr (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ)
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    Measure.pi (fun _ : ι => μ) (sepSet g δ ι) = Measure.pi (fun _ : ι' => μ) (sepSet g δ ι') := by
  have hmp := measurePreserving_arrowCongr' (fun _ : ι => μ) (fun _ : ι' => μ) e
    (MeasurableEquiv.refl α) (fun _ => MeasurePreserving.id μ)
  rw [← sepSet_preimage_arrowCongr g δ e, hmp.measure_preimage_equiv]

theorem pi_sepSet_eq_card (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ)
    (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι => μ) (sepSet g δ ι) =
      Measure.pi (fun _ : Fin (Fintype.card ι) => μ) (sepSet g δ (Fin (Fintype.card ι))) :=
  pi_sepSet_congr μ g δ (Fintype.equivFin ι)

omit [SecondCountableTopology E] [BorelSpace E] [MeasurableSpace E] in
/-- Product upper bound: separation of a configuration on `ι ⊕ ι'` with the `ι`-part in `A`
forces the `ι'`-part to be separated. -/
theorem pi_sepSet_inter_le (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ)
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (A : Set (ι → α)) :
    Measure.pi (fun _ : ι ⊕ ι' => μ)
        (sepSet g δ (ι ⊕ ι') ∩ {ϖ | (fun i => ϖ (Sum.inl i)) ∈ A}) ≤
      Measure.pi (fun _ : ι => μ) A * Measure.pi (fun _ : ι' => μ) (sepSet g δ ι') := by
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι' => μ)
  rw [← Measure.prod_prod, ← hmp.measure_preimage_equiv]
  refine measure_mono ?_
  rintro ϖ ⟨hsep, hA⟩
  refine ⟨hA, ?_⟩
  intro i j hij
  exact hsep (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij)

section Dens

variable {P : Type*} [MeasureSpace P] [SFinite (volume : Measure P)]

theorem isProbabilityMeasure_densLaw {c : P → ℝ} (hc : KineticRiesz.LaneH.IsProbDens c) :
    IsProbabilityMeasure (KineticRiesz.LaneG.densLaw c) := by
  constructor
  rw [KineticRiesz.LaneG.densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hc.2.1 (ae_of_all _ hc.1), hc.2.2, ENNReal.ofReal_one]

theorem densLaw_le (c : P → ℝ) {M : ℝ} (hM : ∀ x, c x ≤ M) (s : Set P) :
    KineticRiesz.LaneG.densLaw c s ≤ ENNReal.ofReal M * volume s := by
  rw [KineticRiesz.LaneG.densLaw, withDensity_apply' _ s, ← setLIntegral_const]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hM x)

end Dens

section Phase

variable {P : Type*} [NormedAddCommGroup P] [MeasureSpace P] [SFinite (volume : Measure P)]

/-- The neighbourhood bound `q` for a product law `c ⊗ p` and the projection `Prod.fst`. -/
theorem densLaw_prod_near_le (c p : P → ℝ) (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ}
    (hM : ∀ x, c x ≤ M) (r : ℝ) (x : P × P) :
    ((KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
        {y | ‖y.1 - x.1‖ ≤ r} ≤ ENNReal.ofReal M * volume (Metric.closedBall x.1 r) := by
  have := isProbabilityMeasure_densLaw hp
  have : {y : P × P | ‖y.1 - x.1‖ ≤ r} = Metric.closedBall x.1 r ×ˢ Set.univ := by
    ext y; simp [dist_eq_norm]
  rw [this, Measure.prod_prod, measure_univ, mul_one]
  exact densLaw_le c hM _

end Phase

/-- The separation half of the frozen `CenterEvent` is exactly `sepSet Prod.fst (8 B)`. -/
theorem centerEvent_iff {d L : ℕ} (B C₀ R₀ : ℝ) (ϖ : Fin L → KineticRiesz.Pos d × KineticRiesz.Pos d) :
    KineticRiesz.LaneH.CenterEvent B C₀ R₀ ϖ ↔
      ϖ ∈ sepSet Prod.fst (8 * B) (Fin L) ∧ ∀ i, ∀ R, B ≤ R → R ≤ R₀ →
        ((Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R)).card : ℝ) ≤
          C₀ * ((L : ℝ) * R ^ d + Real.log L) := Iff.rfl

theorem centerEvent_subset_sepSet {d L : ℕ} (B C₀ R₀ : ℝ) :
    {ϖ : Fin L → KineticRiesz.Pos d × KineticRiesz.Pos d |
      KineticRiesz.LaneH.CenterEvent B C₀ R₀ ϖ} ⊆ sepSet Prod.fst (8 * B) (Fin L) :=
  fun _ h => h.1


omit [SecondCountableTopology E] [BorelSpace E] [MeasurableSpace E] in
/-- Block deletion for a subset of indices given by a predicate. -/
theorem pi_sepSet_inter_subtype_le (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ)
    {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (A : Set (Subtype p → α)) :
    Measure.pi (fun _ : ι => μ) (sepSet g δ ι ∩ {ϖ | (fun i : Subtype p => ϖ i) ∈ A}) ≤
      Measure.pi (fun _ : Subtype p => μ) A *
        Measure.pi (fun _ : {i // ¬ p i} => μ) (sepSet g δ {i // ¬ p i}) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  rw [← Measure.prod_prod, ← hmp.measure_preimage_equiv]
  refine measure_mono ?_
  rintro ϖ ⟨hsep, hA⟩
  refine ⟨hA, ?_⟩
  intro i j hij
  exact hsep i j (fun h => hij (Subtype.ext h))

/-- Cluster bound: separated configurations where the points indexed by `J` (relative to `i`)
all lie within `r` of point `i`. -/
theorem cluster_le (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E} (hg : Measurable g)
    (δ r : ℝ) (pr : ℝ≥0∞) (hpr : ∀ y, μ {x | ‖g x - g y‖ < r} ≤ pr) {n : ℕ} (i : Fin (n + 1))
    (J : Finset (Fin n)) :
    Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1)) ∩
        {ϖ | ∀ l ∈ J, ‖g (ϖ (i.succAbove l)) - g (ϖ i)‖ < r}) ≤
      pr ^ J.card * Measure.pi (fun _ : Fin (n - J.card) => μ) (sepSet g δ (Fin (n - J.card))) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  set π := Measure.pi (fun _ : Fin n => μ)
  set T : Set (α × (Fin n → α)) :=
    {p | p.2 ∈ sepSet g δ (Fin n) ∧ ∀ l ∈ J, ‖g (p.2 l) - g p.1‖ < r} with hTdef
  have hT : MeasurableSet T := by
    refine (measurable_snd (measurableSet_sepSet hg δ (Fin n))).inter ?_
    have : {p : α × (Fin n → α) | ∀ l ∈ J, ‖g (p.2 l) - g p.1‖ < r} =
        ⋂ l ∈ J, {p | ‖g (p.2 l) - g p.1‖ < r} := by ext; simp
    have h2 : MeasurableSet {p : α × (Fin n → α) | ∀ l ∈ J, ‖g (p.2 l) - g p.1‖ < r} :=
      this ▸ MeasurableSet.biInter J.countable_toSet fun l _ => measurableSet_lt
        ((hg.comp ((measurable_pi_apply l).comp measurable_snd)).sub
          (hg.comp measurable_fst)).norm measurable_const
    exact h2
  have hsub : sepSet g δ (Fin (n + 1)) ∩
      {ϖ | ∀ l ∈ J, ‖g (ϖ (i.succAbove l)) - g (ϖ i)‖ < r} ⊆
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i) ⁻¹' T := by
    rintro ϖ ⟨hsep, hJ⟩
    refine ⟨fun k l hkl => hsep _ _ (Fin.succAbove_right_injective.ne hkl), ?_⟩
    simpa [MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth] using hJ
  refine (measure_mono hsub).trans ?_
  rw [hmp.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT]
  have hpt : ∀ y, π (Prod.mk y ⁻¹' T) ≤ pr ^ J.card *
      Measure.pi (fun _ : Fin (n - J.card) => μ) (sepSet g δ (Fin (n - J.card))) := by
    intro y
    have hsub2 : Prod.mk y ⁻¹' T ⊆ sepSet g δ (Fin n) ∩
        {a | (fun l : {l // l ∈ J} => a l) ∈ Set.pi Set.univ (fun _ => {x | ‖g x - g y‖ < r})} := by
      rintro a ⟨ha, hJ⟩
      exact ⟨ha, fun l _ => hJ l l.2⟩
    refine (measure_mono hsub2).trans ((pi_sepSet_inter_subtype_le μ g δ (· ∈ J) _).trans ?_)
    have h1 : Measure.pi (fun _ : {l : Fin n // l ∈ J} => μ)
        (Set.pi Set.univ (fun _ => {x | ‖g x - g y‖ < r})) ≤ pr ^ J.card := by
      rw [Measure.pi_pi]
      refine (Finset.prod_le_prod fun _ _ => hpr y).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have h2 : Measure.pi (fun _ : {l : Fin n // ¬ l ∈ J} => μ) (sepSet g δ {l : Fin n // ¬ l ∈ J}) =
        Measure.pi (fun _ : Fin (n - J.card) => μ) (sepSet g δ (Fin (n - J.card))) := by
      have hc : Fintype.card {l : Fin n // ¬ l ∈ J} = n - J.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rw [pi_sepSet_eq_card μ g δ {l : Fin n // ¬ l ∈ J}, hc]
    convert mul_le_mul' h1 h2.le using 4
  calc ∫⁻ y, π (Prod.mk y ⁻¹' T) ∂μ ≤ ∫⁻ _y, pr ^ J.card *
        Measure.pi (fun _ : Fin (n - J.card) => μ) (sepSet g δ (Fin (n - J.card))) ∂μ :=
        lintegral_mono hpt
    _ = _ := by simp

omit [MeasurableSpace α] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem card_filter_ne_succAbove {n : ℕ} (i : Fin (n + 1)) (P : Fin (n + 1) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun l => l ≠ i ∧ P l)).card =
      (Finset.univ.filter (fun l : Fin n => P (i.succAbove l))).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  simp [Fin.succAbove_ne]

/-- Radius attached to a cluster of size `m`: `C₀ L ρ^d = m`. -/
def clusterRadius (C₀ : ℝ) (L d m : ℕ) : ℝ := ((m : ℝ) / (C₀ * L)) ^ ((d : ℝ)⁻¹)

omit [MeasurableSpace α] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Combinatorial union bound: a separated configuration violating the counting bound at some
center `i` and radius `R ≥ 0` contains a cluster `J` of size `m > C₀ log L` within
`clusterRadius C₀ L d m` of `i`. -/
theorem bad_subset (g : α → E) (δ : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    sepSet g δ (Fin (n + 1)) ∩ {ϖ | ∃ i R, 0 ≤ R ∧ C₀ * (((n + 1 : ℕ) : ℝ) * R ^ d +
        Real.log (n + 1 : ℕ)) <
        ((Finset.univ.filter (fun l => l ≠ i ∧ ‖g (ϖ l) - g (ϖ i)‖ ≤ R)).card : ℝ)} ⊆
      ⋃ i : Fin (n + 1), ⋃ m ∈ (Finset.range (n + 1)).filter
          (fun m : ℕ => C₀ * Real.log (n + 1 : ℕ) < m),
        ⋃ J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          (sepSet g δ (Fin (n + 1)) ∩
            {ϖ | ∀ l ∈ J, ‖g (ϖ (i.succAbove l)) - g (ϖ i)‖ < clusterRadius C₀ (n + 1) d m}) := by
  rintro ϖ ⟨hsep, i, R, hR, hbad⟩
  rw [card_filter_ne_succAbove i] at hbad
  set J := Finset.univ.filter (fun l : Fin n => ‖g (ϖ (i.succAbove l)) - g (ϖ i)‖ ≤ R) with hJ
  have hL : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog : 0 ≤ Real.log (n + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
  have hRd : 0 ≤ ((n + 1 : ℕ) : ℝ) * R ^ d := by positivity
  simp only [Set.mem_iUnion]
  refine ⟨i, J.card, ?_, J, ?_, hsep, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le ((Finset.card_le_univ J).trans (Fintype.card_fin n).le), ?_⟩
    nlinarith
  · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
  · intro l hl
    have hlR : ‖g (ϖ (i.succAbove l)) - g (ϖ i)‖ ≤ R := (Finset.mem_filter.1 hl).2
    refine hlR.trans_lt ?_
    have hm : (0 : ℝ) ≤ (J.card : ℝ) / (C₀ * ((n + 1 : ℕ) : ℝ)) := by positivity
    refine lt_of_pow_lt_pow_left₀ d (Real.rpow_nonneg hm _) ?_
    rw [clusterRadius, Real.rpow_inv_natCast_pow hm hd, lt_div_iff₀ (by positivity)]
    nlinarith

/-- Union bound for the counting failure on separated configurations. -/
theorem sep_bad_le (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E} (hg : Measurable g)
    (δ : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) {d : ℕ} (hd : d ≠ 0) (n : ℕ) (pr : ℕ → ℝ≥0∞)
    (hpr : ∀ m y, μ {x | ‖g x - g y‖ < clusterRadius C₀ (n + 1) d m} ≤ pr m) :
    Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1)) ∩
      {ϖ | ∃ i R, 0 ≤ R ∧ C₀ * (((n + 1 : ℕ) : ℝ) * R ^ d + Real.log (n + 1 : ℕ)) <
        ((Finset.univ.filter (fun l => l ≠ i ∧ ‖g (ϖ l) - g (ϖ i)‖ ≤ R)).card : ℝ)}) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * ∑ m ∈ (Finset.range (n + 1)).filter
          (fun m : ℕ => C₀ * Real.log (n + 1 : ℕ) < m),
        (n.choose m : ℝ≥0∞) * pr m ^ m *
          Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m))) := by
  refine (measure_mono (bad_subset g δ hC₀ hd n)).trans ?_
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin (n + 1) => ∑ m ∈ (Finset.range (n + 1)).filter
          (fun m : ℕ => C₀ * Real.log (n + 1 : ℕ) < m),
        (n.choose m : ℝ≥0∞) * pr m ^ m *
          Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m)))) fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1)) ∩
          {ϖ | ∀ l ∈ J, ‖g (ϖ (i.succAbove l)) - g (ϖ i)‖ < clusterRadius C₀ (n + 1) d m})
      ≤ ∑ _J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), pr m ^ m *
          Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m))) := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have hc := (Finset.mem_powersetCard.1 hJ).2
        have := cluster_le μ hg δ _ (pr m) (hpr m) i J
        rw [hc] at this
        exact this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- Real estimate for one cluster size `m > C₀ log L`. -/
theorem cluster_term_le {K C₀ : ℝ} (hK : 0 ≤ K) (hC₀ : 4 ≤ C₀)
    (hθ : 2 * Real.exp 1 * K / C₀ ≤ Real.exp (-1)) (n m : ℕ)
    (hm : C₀ * Real.log (n + 1 : ℕ) < m) :
    (n.choose m : ℝ) * (K * m / (C₀ * (n + 1 : ℕ))) ^ m * 2 ^ (m + 1) ≤
      2 / ((n + 1 : ℕ) : ℝ) ^ 4 := by
  set L : ℝ := ((n + 1 : ℕ) : ℝ) with hLdef
  have hL : 0 < L := by positivity
  have hL1 : 1 ≤ L := by rw [hLdef]; exact_mod_cast (by omega : 1 ≤ n + 1)
  have hC0 : 0 < C₀ := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hch : (n.choose m : ℝ) ≤ L ^ m / m.factorial := by
    refine (Nat.choose_le_pow_div m n).trans ?_
    gcongr
    rw [hLdef]; push_cast; linarith
  have ha : 0 ≤ K * m / (C₀ * L) := by positivity
  have hstep1 : (n.choose m : ℝ) * (K * m / (C₀ * L)) ^ m ≤ (K / C₀) ^ m * ((m : ℝ) ^ m / m.factorial) := by
    refine (mul_le_mul_of_nonneg_right hch (pow_nonneg ha m)).trans_eq ?_
    rw [div_pow, mul_pow, mul_pow, div_pow]
    field_simp
  have hstep2 : (K / C₀) ^ m * ((m : ℝ) ^ m / m.factorial) ≤ (K / C₀) ^ m * Real.exp 1 ^ m := by
    gcongr
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg m) m
  have hθ0 : 0 ≤ 2 * Real.exp 1 * K / C₀ := by positivity
  have hstep3 : (K / C₀) ^ m * Real.exp 1 ^ m * 2 ^ (m + 1) = 2 * (2 * Real.exp 1 * K / C₀) ^ m := by
    rw [pow_succ]; rw [show 2 * Real.exp 1 * K / C₀ = (K / C₀) * Real.exp 1 * 2 by ring]
    rw [mul_pow, mul_pow]; ring
  have hstep4 : (2 * Real.exp 1 * K / C₀) ^ m ≤ Real.exp (-1) ^ m := pow_le_pow_left₀ hθ0 hθ m
  have hstep5 : Real.exp (-1) ^ m ≤ 1 / L ^ 4 := by
    rw [← Real.exp_nat_mul, mul_neg_one]
    have : Real.exp (-(m : ℝ)) ≤ Real.exp (-(4 * Real.log L)) := by
      rw [Real.exp_le_exp]; nlinarith
    refine this.trans_eq ?_
    rw [Real.exp_neg, show 4 * Real.log L = Real.log (L ^ 4) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), one_div]
  calc (n.choose m : ℝ) * (K * m / (C₀ * L)) ^ m * 2 ^ (m + 1)
      ≤ (K / C₀) ^ m * Real.exp 1 ^ m * 2 ^ (m + 1) := by
        exact mul_le_mul_of_nonneg_right (hstep1.trans hstep2) (by positivity)
    _ = 2 * (2 * Real.exp 1 * K / C₀) ^ m := hstep3
    _ ≤ 2 * (1 / L ^ 4) := by gcongr; exact hstep4.trans hstep5
    _ = 2 / L ^ 4 := by ring

/-- When `(n+1) q ≤ 1/2`, deleting `m+1` of `n+1` points raises the separation probability
by at most `2^(m+1)`. -/
theorem sep_sub_le (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E} (hg : Measurable g)
    (δ : ℝ) (q : ℝ≥0∞) (hq : ∀ x, μ {y | ‖g y - g x‖ ≤ δ} ≤ q) {n : ℕ}
    (hnq : ((n + 1 : ℕ) : ℝ≥0∞) * q ≤ 2⁻¹) {m : ℕ} (hm : m ≤ n) :
    Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m))) ≤
      2 ^ (m + 1) * Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1))) := by
  have h := sep_add_ge μ hg δ q hq (n - m) (m + 1)
  have he : n - m + (m + 1) = n + 1 := by omega
  rw [he] at h
  have h2 : (2⁻¹ : ℝ≥0∞) ≤ 1 - ((n + 1 : ℕ) : ℝ≥0∞) * q := by
    rw [← ENNReal.one_sub_inv_two]; exact tsub_le_tsub_left hnq _
  have h3 : (2⁻¹ : ℝ≥0∞) ^ (m + 1) *
      Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m))) ≤
      Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1))) :=
    le_trans (by gcongr) h
  calc Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m)))
      = 2 ^ (m + 1) * ((2⁻¹ : ℝ≥0∞) ^ (m + 1) *
          Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m)))) := by
        rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow,
          one_mul]
    _ ≤ _ := by gcongr

/-- Step 4: the counting failure has conditional probability `≤ 2 / L^2` given separation. -/
theorem sep_bad_le_inv_sq (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E}
    (hg : Measurable g) (δ : ℝ) (q : ℝ≥0∞) (hq : ∀ x, μ {y | ‖g y - g x‖ ≤ δ} ≤ q)
    {C₀ K : ℝ} (hC₀ : 4 ≤ C₀) (hK : 0 ≤ K) (hθ : 2 * Real.exp 1 * K / C₀ ≤ Real.exp (-1))
    {d : ℕ} (hd : d ≠ 0) (n : ℕ) (hnq : ((n + 1 : ℕ) : ℝ≥0∞) * q ≤ 2⁻¹)
    (hpr : ∀ m y, μ {x | ‖g x - g y‖ < clusterRadius C₀ (n + 1) d m} ≤
      ENNReal.ofReal (K * m / (C₀ * (n + 1 : ℕ)))) :
    Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1)) ∩
      {ϖ | ∃ i R, 0 ≤ R ∧ C₀ * (((n + 1 : ℕ) : ℝ) * R ^ d + Real.log (n + 1 : ℕ)) <
        ((Finset.univ.filter (fun l => l ≠ i ∧ ‖g (ϖ l) - g (ϖ i)‖ ≤ R)).card : ℝ)}) ≤
      ENNReal.ofReal (2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
        Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1))) := by
  have hC0 : 0 < C₀ := by linarith
  set S := Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet g δ (Fin (n + 1)))
  set L : ℝ := ((n + 1 : ℕ) : ℝ) with hLdef
  have hL : 0 < L := by positivity
  refine (sep_bad_le μ hg δ hC0 hd n _ hpr).trans ?_
  have hterm : ∀ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ => C₀ * Real.log (n + 1 : ℕ) < m),
      (n.choose m : ℝ≥0∞) * ENNReal.ofReal (K * m / (C₀ * (n + 1 : ℕ))) ^ m *
        Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m))) ≤
      ENNReal.ofReal (2 / L ^ 4) * S := by
    intro m hm
    obtain ⟨hmr, hmC⟩ := Finset.mem_filter.1 hm
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hmr)
    have ha : 0 ≤ K * m / (C₀ * (n + 1 : ℕ)) := by positivity
    calc (n.choose m : ℝ≥0∞) * ENNReal.ofReal (K * m / (C₀ * (n + 1 : ℕ))) ^ m *
          Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m)))
        ≤ (n.choose m : ℝ≥0∞) * ENNReal.ofReal (K * m / (C₀ * (n + 1 : ℕ))) ^ m *
          (2 ^ (m + 1) * S) := by gcongr; exact sep_sub_le μ hg δ q hq hnq hmn
      _ = ENNReal.ofReal ((n.choose m : ℝ) * (K * m / (C₀ * (n + 1 : ℕ))) ^ m * 2 ^ (m + 1)) *
          S := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow ha, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
        ring
      _ ≤ ENNReal.ofReal (2 / L ^ 4) * S := by
        gcongr; exact cluster_term_le hK hC₀ hθ n m hmC
  calc ((n + 1 : ℕ) : ℝ≥0∞) * ∑ m ∈ (Finset.range (n + 1)).filter
          (fun m : ℕ => C₀ * Real.log (n + 1 : ℕ) < m),
        (n.choose m : ℝ≥0∞) * ENNReal.ofReal (K * m / (C₀ * (n + 1 : ℕ))) ^ m *
          Measure.pi (fun _ : Fin (n - m) => μ) (sepSet g δ (Fin (n - m)))
      ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 / L ^ 4) * S)) := by
        gcongr
        refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    _ = ENNReal.ofReal (2 / L ^ 2) * S := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hL.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← hLdef]; field_simp

/-- Block bound for the first `k` coordinates. -/
theorem pi_sepSet_inter_firstK_le (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ)
    {k L : ℕ} (hk : k ≤ L) (A : Set (Fin k → α)) :
    Measure.pi (fun _ : Fin L => μ)
        (sepSet g δ (Fin L) ∩ {ϖ | (fun i : Fin k => ϖ (Fin.castLE hk i)) ∈ A}) ≤
      Measure.pi (fun _ : Fin k => μ) A *
        Measure.pi (fun _ : Fin (L - k) => μ) (sepSet g δ (Fin (L - k))) := by
  let P : Fin L → Prop := fun l => (l : ℕ) < k
  let e : Subtype P ≃ Fin k :=
    { toFun := fun l => ⟨l.1, l.2⟩
      invFun := fun i => ⟨Fin.castLE hk i, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmp := measurePreserving_arrowCongr' (fun _ : Subtype P => μ) (fun _ : Fin k => μ) e
    (MeasurableEquiv.refl α) (fun _ => MeasurePreserving.id μ)
  have hset : {ϖ : Fin L → α | (fun i : Fin k => ϖ (Fin.castLE hk i)) ∈ A} =
      {ϖ | (fun l : Subtype P => ϖ l) ∈
        (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl α)) ⁻¹' A} := rfl
  rw [hset]
  refine (pi_sepSet_inter_subtype_le μ g δ P _).trans_eq ?_
  have hcP : Fintype.card (Subtype P) = k := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hc : Fintype.card {l : Fin L // ¬ P l} = L - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcP]
  rw [hmp.measure_preimage_equiv, pi_sepSet_eq_card μ g δ {l : Fin L // ¬ P l}, hc]

section PosD

open KineticRiesz

/-- Lebesgue volume of the unit ball of `Pos d`, as a real number. -/
def posBallVol (d : ℕ) : ℝ := (volume (Metric.ball (0 : Pos d) 1)).toReal

theorem posBallVol_nonneg (d : ℕ) : 0 ≤ posBallVol d := ENNReal.toReal_nonneg

theorem volume_ball_pos_eq {d : ℕ} (hd : 1 ≤ d) (x : Pos d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ d * posBallVol d) := by
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin, posBallVol,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem volume_closedBall_pos_eq {d : ℕ} (hd : 1 ≤ d) (x : Pos d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ d * posBallVol d) := by
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, posBallVol,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- Open-ball version of `densLaw_prod_near_le` on `Pos d`. -/
theorem densLaw_prod_ball_le {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ)
    (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, c x ≤ M) {r : ℝ}
    (hr : 0 ≤ r) (x : Pos d × Pos d) :
    ((KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
        {y | ‖y.1 - x.1‖ < r} ≤ ENNReal.ofReal (M * (r ^ d * posBallVol d)) := by
  have := isProbabilityMeasure_densLaw hp
  have hs : {y : Pos d × Pos d | ‖y.1 - x.1‖ < r} = Metric.ball x.1 r ×ˢ Set.univ := by
    ext y; simp [dist_eq_norm]
  rw [hs, Measure.prod_prod, measure_univ, mul_one, ENNReal.ofReal_mul hM0,
    ← volume_ball_pos_eq hd x.1 hr]
  exact densLaw_le c hM _

/-- Step 4 on `Pos d`: for `C₀` large and `(n+1) q ≤ 1/2`, the counting failure among
`δ`-separated configurations has probability `≤ 2/L^2` times the separation probability. -/
theorem pos_sep_bad_le {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ)
    (hc : KineticRiesz.LaneH.IsProbDens c) (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, c x ≤ M) {C₀ : ℝ} (hC₀4 : 4 ≤ C₀)
    (hC₀ : 2 * Real.exp 1 ^ 2 * (M * posBallVol d) ≤ C₀) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hnq : ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (M * (δ ^ d * posBallVol d)) ≤ 2⁻¹) :
    Measure.pi (fun _ : Fin (n + 1) =>
        (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
      (sepSet Prod.fst δ (Fin (n + 1)) ∩
      {ϖ | ∃ i R, 0 ≤ R ∧ C₀ * (((n + 1 : ℕ) : ℝ) * R ^ d + Real.log (n + 1 : ℕ)) <
        ((Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R)).card : ℝ)}) ≤
      ENNReal.ofReal (2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
        Measure.pi (fun _ : Fin (n + 1) =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
          (sepSet Prod.fst δ (Fin (n + 1))) := by
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  have hC0 : 0 < C₀ := by linarith
  have hd0 : d ≠ 0 := by omega
  have hK : 0 ≤ M * posBallVol d := mul_nonneg hM0 (posBallVol_nonneg d)
  have hθ : 2 * Real.exp 1 * (M * posBallVol d) / C₀ ≤ Real.exp (-1) := by
    rw [div_le_iff₀ hC0, Real.exp_neg]
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    calc 2 * Real.exp 1 * (M * posBallVol d)
        = (Real.exp 1)⁻¹ * (2 * Real.exp 1 ^ 2 * (M * posBallVol d)) := by field_simp
      _ ≤ (Real.exp 1)⁻¹ * C₀ := by gcongr
  refine sep_bad_le_inv_sq _ measurable_fst δ _ ?_ hC₀4 hK hθ hd0 n hnq ?_
  · intro x
    refine (densLaw_prod_near_le c p hp hM δ x).trans ?_
    rw [volume_closedBall_pos_eq hd x.1 hδ, ← ENNReal.ofReal_mul hM0]
  · intro m y
    have hm : (0 : ℝ) ≤ (m : ℝ) / (C₀ * ((n + 1 : ℕ) : ℝ)) := by positivity
    refine (densLaw_prod_ball_le hd c p hp hM0 hM (Real.rpow_nonneg hm _) y).trans_eq ?_
    rw [Real.rpow_inv_natCast_pow hm hd0]
    congr 1
    field_simp

/-- The constant threshold `C₀₀ = max 4 (2 e² M |B₁|)` for the deletion bounds. -/
def delC₀ (M : ℝ) (d : ℕ) : ℝ := max 4 (2 * Real.exp 1 ^ 2 * (M * posBallVol d))

/-- The neighbourhood mass `q = M (8B)^d |B₁|` of the separation scale `8B`. -/
def sepQ (M : ℝ) (d : ℕ) (B : ℝ) : ℝ := M * ((8 * B) ^ d * posBallVol d)

/-- Key inequality: `P(Sep) ≤ (2/L²) P(Sep) + P(CenterEvent)` for `L = n+1`. -/
theorem sep_le_centerEvent {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ)
    (hc : KineticRiesz.LaneH.IsProbDens c) (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, c x ≤ M) {C₀ : ℝ} (hC₀ : delC₀ M d ≤ C₀) {B : ℝ} (hB : 0 ≤ B)
    (R₀ : ℝ) (n : ℕ) (hnq : ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (sepQ M d B) ≤ 2⁻¹) :
    Measure.pi (fun _ : Fin (n + 1) =>
        (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
        (sepSet Prod.fst (8 * B) (Fin (n + 1))) ≤
      ENNReal.ofReal (2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
        Measure.pi (fun _ : Fin (n + 1) =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
          (sepSet Prod.fst (8 * B) (Fin (n + 1))) +
      Measure.pi (fun _ : Fin (n + 1) =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
        {ϖ | KineticRiesz.LaneH.CenterEvent B C₀ R₀ ϖ} := by
  have h4 : 4 ≤ C₀ := (le_max_left _ _).trans hC₀
  have h2 : 2 * Real.exp 1 ^ 2 * (M * posBallVol d) ≤ C₀ := (le_max_right _ _).trans hC₀
  have hsub : sepSet (Prod.fst : Pos d × Pos d → Pos d) (8 * B) (Fin (n + 1)) ⊆
      (sepSet Prod.fst (8 * B) (Fin (n + 1)) ∩
        {ϖ | ∃ i R, 0 ≤ R ∧ C₀ * (((n + 1 : ℕ) : ℝ) * R ^ d + Real.log (n + 1 : ℕ)) <
          ((Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R)).card : ℝ)}) ∪
      {ϖ | KineticRiesz.LaneH.CenterEvent B C₀ R₀ ϖ} := by
    intro ϖ hϖ
    by_cases hbad : ∃ i R, 0 ≤ R ∧ C₀ * (((n + 1 : ℕ) : ℝ) * R ^ d + Real.log (n + 1 : ℕ)) <
          ((Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R)).card : ℝ)
    · exact Or.inl ⟨hϖ, hbad⟩
    · refine Or.inr ⟨hϖ, fun i R hBR _ => ?_⟩
      by_contra hlt
      exact hbad ⟨i, R, hB.trans hBR, lt_of_not_ge hlt⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  exact pos_sep_bad_le hd c p hc hp hM0 hM h4 h2 (by positivity) n hnq

/-- Eventually (in `L = n+1`) the scaled neighbourhood mass `L · k · q(8 L^{-D})` is small. -/
theorem eventually_sepQ_le {d : ℕ} (hd : 1 ≤ d) (M : ℝ) {D : ℝ}
    (hD : 1 / (d : ℝ) < D) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 1 : ℕ) : ℝ) * sepQ M d (((n + 1 : ℕ) : ℝ) ^ (-D)) ≤ t := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hy : 0 < D * d - 1 := by
    rw [div_lt_iff₀ hd0] at hD; linarith
  have hL : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hT : Filter.Tendsto (fun n : ℕ => 8 ^ d * (M * posBallVol d) *
      ((n + 1 : ℕ) : ℝ) ^ (-(D * d - 1))) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop hy).comp hL).const_mul (8 ^ d * (M * posBallVol d))
  filter_upwards [hT.eventually (Iic_mem_nhds ht)] with n hn
  refine le_of_eq_of_le ?_ hn
  have hLpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [sepQ]
  rw [show -(D * d - 1) = -D * d + 1 by ring, Real.rpow_add_one hLpos.ne',
    Real.rpow_mul_natCast hLpos.le, mul_pow]
  ring

theorem eventually_of_succ {P : ℕ → Prop} (h : ∀ᶠ n in Filter.atTop, P (n + 1)) :
    ∀ᶠ L in Filter.atTop, P L := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨N + 1, fun L hL => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  exact hN n (by omega)

theorem ofReal_half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- (a) Positivity of the center event: for `C₀ ≥ delC₀ M d`, eventually in `L`,
`P(CenterEvent (L^{-D}) C₀ R₀) ≠ 0`. -/
theorem centerEvent_pos_of_le {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ)
    (hc : KineticRiesz.LaneH.IsProbDens c) (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ}
    (hM : ∀ x, c x ≤ M) (D : ℝ) (hD : 1 / (d : ℝ) < D) (R₀ : ℝ) {C₀ : ℝ}
    (hC₀ : delC₀ M d ≤ C₀) :
    ∀ᶠ L in Filter.atTop, Measure.pi (fun _ : Fin L =>
        (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
        {ϖ | KineticRiesz.LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ} ≠ 0 := by
  have hM0 : 0 ≤ M := (hc.1 0).trans (hM 0)
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  refine eventually_of_succ (P := fun L => Measure.pi (fun _ : Fin L =>
        (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
        {ϖ | KineticRiesz.LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ} ≠ 0) ?_
  show ∀ᶠ n in Filter.atTop, Measure.pi (fun _ : Fin (n + 1) =>
        (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
        {ϖ | KineticRiesz.LaneH.CenterEvent ((((n + 1 : ℕ)) : ℝ) ^ (-D)) C₀ R₀ ϖ} ≠ 0
  filter_upwards [eventually_sepQ_le hd M hD (one_half_pos), Filter.eventually_ge_atTop 1]
    with n hn hn1
  set B : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-D)
  have hB : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq0 : 0 ≤ sepQ M d B := mul_nonneg hM0 (mul_nonneg (pow_nonneg (by positivity) _)
    (posBallVol_nonneg d))
  have hnq : ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (sepQ M d B) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ofReal_half]
    exact ENNReal.ofReal_le_ofReal hn
  have hkey := sep_le_centerEvent hd c p hc hp hM0 hM hC₀ hB R₀ n hnq
  have hq : ∀ x : Pos d × Pos d, ((KineticRiesz.LaneG.densLaw c).prod
      (KineticRiesz.LaneG.densLaw p)) {y | ‖y.1 - x.1‖ ≤ 8 * B} ≤ ENNReal.ofReal (sepQ M d B) := by
    intro x
    refine (densLaw_prod_near_le c p hp hM (8 * B) x).trans ?_
    rw [volume_closedBall_pos_eq hd x.1 (by positivity), ← ENNReal.ofReal_mul hM0, sepQ]
  have hS0 := sep_ne_zero _ measurable_fst (8 * B) _ hq
    (hnq.trans_lt (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
  have hSt : Measure.pi (fun _ : Fin (n + 1) =>
      (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
      (sepSet Prod.fst (8 * B) (Fin (n + 1))) ≠ ⊤ := measure_ne_top _ _
  intro hE
  rw [hE, add_zero] at hkey
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have := hkey
    rw [← one_mul (Measure.pi _ _)] at this
    exact (ENNReal.mul_le_mul_iff_left hS0 hSt).1 (by simpa using hkey)
  have h2 : 2 / ((n + 1 : ℕ) : ℝ) ^ 2 < 1 := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
    rw [div_lt_one (by positivity)]; nlinarith
  exact absurd (ENNReal.one_le_ofReal.1 h1) (not_le.2 h2)

/-- (a), existential form (approved shape). -/
theorem centerEvent_eventually_pos {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ)
    (hc : KineticRiesz.LaneH.IsProbDens c) (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ}
    (hM : ∀ x, c x ≤ M) (D : ℝ) (hD : 1 / (d : ℝ) < D) (R₀ : ℝ) :
    ∃ C₀₀, ∀ C₀ ≥ C₀₀, ∀ᶠ L in Filter.atTop, Measure.pi (fun _ : Fin L =>
        (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))
        {ϖ | KineticRiesz.LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ} ≠ 0 :=
  ⟨delC₀ M d, fun _ hC₀ => centerEvent_pos_of_le hd c p hc hp hM D hD R₀ hC₀⟩

/-- Corollary of (a): the parameter law is eventually a probability measure. -/
theorem paramLaw_eventually_isProbabilityMeasure {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ)
    (hc : KineticRiesz.LaneH.IsProbDens c) (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ}
    (hM : ∀ x, c x ≤ M) (D : ℝ) (hD : 1 / (d : ℝ) < D) (R₀ : ℝ) {C₀ : ℝ}
    (hC₀ : delC₀ M d ≤ C₀) :
    ∀ᶠ L in Filter.atTop,
      IsProbabilityMeasure (KineticRiesz.LaneH.paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀) := by
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  filter_upwards [centerEvent_pos_of_le hd c p hc hp hM D hD R₀ hC₀] with L hL
  exact ProbabilityTheory.cond_isProbabilityMeasure hL

/-- Real inequality behind the `(1+ε)` bound. -/
theorem one_le_ratio {ε a b : ℝ} (k : ℕ) (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha : a ≤ ε / (2 * (1 + ε))) (hb0 : 0 ≤ b) (hkb : k * b ≤ ε / (2 * (1 + ε))) (hb1 : b ≤ 1) :
    1 ≤ (1 + ε) * ((1 - a) * (1 - b) ^ k) := by
  have hpos : 0 < 2 * (1 + ε) := by positivity
  have hη : ε / (2 * (1 + ε)) * (2 * (1 + ε)) = ε := div_mul_cancel₀ _ hpos.ne'
  have hηlt : ε / (2 * (1 + ε)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]; linarith
  have h1 : 1 - k * b ≤ (1 - b) ^ k := by
    have := one_add_mul_le_pow (a := -b) (by linarith) k
    simpa [sub_eq_add_neg] using this
  have h1a : 0 ≤ 1 - a := by linarith
  have hkb0 : 0 ≤ k * b := by positivity
  have h2 : 1 - a - k * b ≤ (1 - a) * (1 - b) ^ k := by
    calc 1 - a - k * b ≤ (1 - a) * (1 - k * b) := by nlinarith
      _ ≤ (1 - a) * (1 - b) ^ k := by gcongr
  have h3 : 1 ≤ (1 + ε) * (1 - a - k * b) := by
    have : 1 - 2 * (ε / (2 * (1 + ε))) ≤ 1 - a - k * b := by linarith
    calc (1 : ℝ) = (1 + ε) * (1 - 2 * (ε / (2 * (1 + ε)))) := by field_simp; ring
      _ ≤ (1 + ε) * (1 - a - k * b) := by gcongr
  exact h3.trans (by gcongr)

/-- (b) Near-independence of the first `k` centers under the parameter law: for
`C₀ ≥ delC₀ M d` and `ε > 0`, eventually the law of the first `k` coordinates is at most
`(1 + ε)` times the product law. -/
theorem paramLaw_map_firstK_le_of_le {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ)
    (hc : KineticRiesz.LaneH.IsProbDens c) (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ}
    (hM : ∀ x, c x ≤ M) (D : ℝ) (hD : 1 / (d : ℝ) < D) (R₀ : ℝ) {C₀ : ℝ}
    (hC₀ : delC₀ M d ≤ C₀) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in Filter.atTop, ∀ hk : k ≤ L,
      (KineticRiesz.LaneH.paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p)) := by
  have hM0 : 0 ≤ M := (hc.1 0).trans (hM 0)
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  set η : ℝ := ε / (2 * (1 + ε)) with hηdef
  have hη : 0 < η := by positivity
  have hηlt : η ≤ 1 / 2 := by
    rw [hηdef, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  refine eventually_of_succ (P := fun L => ∀ hk : k ≤ L,
      (KineticRiesz.LaneH.paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))) ?_
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  filter_upwards [eventually_sepQ_le hd M hD (div_pos hη hk1), Filter.eventually_ge_atTop N,
    (Filter.tendsto_add_atTop_nat 1).eventually (centerEvent_pos_of_le hd c p hc hp hM D hD R₀ hC₀)]
    with n hn hnN hE0
  intro hk
  set μ := (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p)
  set B : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-D)
  set E := {ϖ : Fin (n + 1) → Pos d × Pos d | KineticRiesz.LaneH.CenterEvent B C₀ R₀ ϖ}
  have hB : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq0 : 0 ≤ sepQ M d B := mul_nonneg hM0 (mul_nonneg (pow_nonneg (by positivity) _)
    (posBallVol_nonneg d))
  set b : ℝ := ((n + 1 : ℕ) : ℝ) * sepQ M d B with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hbη : b ≤ η := hn.trans (div_le_self hη.le (by linarith))
  have hkb : (k : ℝ) * b ≤ η := by
    calc (k : ℝ) * b ≤ k * (η / (k + 1)) := by gcongr
      _ ≤ η := by rw [mul_div_assoc', div_le_iff₀ hk1]; nlinarith
  have hnq : ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (sepQ M d B) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ofReal_half]
    exact ENNReal.ofReal_le_ofReal (hbη.trans hηlt)
  set a : ℝ := 2 / ((n + 1 : ℕ) : ℝ) ^ 2 with hadef
  have hL1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have ha0 : 0 ≤ a := by positivity
  have haη : a ≤ η := by
    have h1 : 2 / η < ((n + 1 : ℕ) : ℝ) := by
      refine hN.trans_le ?_; exact_mod_cast (by omega : N ≤ n + 1)
    have h2 : 2 / ((n + 1 : ℕ) : ℝ) < η := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hη] at h1; linarith
    refine le_trans ?_ h2.le
    rw [hadef]; gcongr; nlinarith
  have hq : ∀ x : Pos d × Pos d, μ {y | ‖y.1 - x.1‖ ≤ 8 * B} ≤ ENNReal.ofReal (sepQ M d B) := by
    intro x
    refine (densLaw_prod_near_le c p hp hM (8 * B) x).trans ?_
    rw [volume_closedBall_pos_eq hd x.1 (by positivity), ← ENNReal.ofReal_mul hM0, sepQ]
  have hkey := sep_le_centerEvent hd c p hc hp hM0 hM hC₀ hB R₀ n hnq
  set S := Measure.pi (fun _ : Fin (n + 1) => μ) (sepSet Prod.fst (8 * B) (Fin (n + 1)))
  set S' := Measure.pi (fun _ : Fin (n + 1 - k) => μ) (sepSet Prod.fst (8 * B) (Fin (n + 1 - k)))
  have hSt : S ≠ ⊤ := measure_ne_top _ _
  have hlow : ENNReal.ofReal (1 - a) * S ≤ Measure.pi (fun _ : Fin (n + 1) => μ) E := by
    rw [ENNReal.ofReal_sub _ ha0, ENNReal.ofReal_one, ENNReal.sub_mul (fun _ _ => hSt), one_mul]
    exact tsub_le_iff_left.2 hkey
  have hdel : ENNReal.ofReal (1 - b) ^ k * S' ≤ S := by
    have h := sep_add_ge μ measurable_fst (8 * B) _ hq (n + 1 - k) k
    have he : n + 1 - k + k = n + 1 := by omega
    rw [he] at h
    refine le_of_eq_of_le ?_ h
    rw [ENNReal.ofReal_sub _ hb0, ENNReal.ofReal_one, hbdef, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hS'E : S' ≤ ENNReal.ofReal (1 + ε) * Measure.pi (fun _ : Fin (n + 1) => μ) E := by
    have hr := one_le_ratio k hε ha0 haη hb0 hkb (hbη.trans (hηlt.trans (by norm_num)))
    calc S' ≤ ENNReal.ofReal ((1 + ε) * ((1 - a) * (1 - b) ^ k)) * S' := by
          conv_lhs => rw [← one_mul S']
          gcongr
          exact ENNReal.one_le_ofReal.2 hr
      _ = ENNReal.ofReal (1 + ε) * (ENNReal.ofReal (1 - a) * (ENNReal.ofReal (1 - b) ^ k * S')) := by
          have h1a : 0 ≤ 1 - a := by linarith
          have h1b : 0 ≤ 1 - b := by linarith
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul h1a, ENNReal.ofReal_pow h1b]
          ring
      _ ≤ ENNReal.ofReal (1 + ε) * (ENNReal.ofReal (1 - a) * S) := by gcongr
      _ ≤ _ := by gcongr
  have hf : Measurable (fun (ϖ : Fin (n + 1) → Pos d × Pos d) (i : Fin k) => ϖ (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castLE hk i)
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.map_apply hf hA, KineticRiesz.LaneH.paramLaw,
    ProbabilityTheory.cond_apply' (hf hA), Measure.smul_apply, smul_eq_mul]
  have hEt : Measure.pi (fun _ : Fin (n + 1) => μ) E ≠ ⊤ := measure_ne_top _ _
  have hsubE : E ∩ (fun (ϖ : Fin (n + 1) → Pos d × Pos d) (i : Fin k) => ϖ (Fin.castLE hk i)) ⁻¹' A ⊆
      sepSet Prod.fst (8 * B) (Fin (n + 1)) ∩
        {ϖ | (fun i : Fin k => ϖ (Fin.castLE hk i)) ∈ A} :=
    fun ϖ h => ⟨h.1.1, h.2⟩
  calc (Measure.pi (fun _ : Fin (n + 1) => μ) E)⁻¹ *
        Measure.pi (fun _ : Fin (n + 1) => μ) (E ∩
          (fun (ϖ : Fin (n + 1) → Pos d × Pos d) (i : Fin k) => ϖ (Fin.castLE hk i)) ⁻¹' A)
      ≤ (Measure.pi (fun _ : Fin (n + 1) => μ) E)⁻¹ *
          (Measure.pi (fun _ : Fin k => μ) A * S') := by
        gcongr
        exact (measure_mono hsubE).trans (pi_sepSet_inter_firstK_le μ Prod.fst (8 * B) hk A)
    _ ≤ (Measure.pi (fun _ : Fin (n + 1) => μ) E)⁻¹ *
          (Measure.pi (fun _ : Fin k => μ) A *
            (ENNReal.ofReal (1 + ε) * Measure.pi (fun _ : Fin (n + 1) => μ) E)) := by gcongr
    _ = ((Measure.pi (fun _ : Fin (n + 1) => μ) E)⁻¹ * Measure.pi (fun _ : Fin (n + 1) => μ) E) *
          (ENNReal.ofReal (1 + ε) * Measure.pi (fun _ : Fin k => μ) A) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hE0 hEt, one_mul]

/-- (b), existential form (approved shape). -/
theorem paramLaw_map_firstK_le {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ)
    (hc : KineticRiesz.LaneH.IsProbDens c) (hp : KineticRiesz.LaneH.IsProbDens p) {M : ℝ}
    (hM : ∀ x, c x ≤ M) (D : ℝ) (hD : 1 / (d : ℝ) < D) (R₀ : ℝ) :
    ∃ C₀₀, ∀ C₀ ≥ C₀₀, ∀ k : ℕ, ∀ ε > 0, ∀ᶠ L in Filter.atTop, ∀ hk : k ≤ L,
      (KineticRiesz.LaneH.paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p)) :=
  ⟨delC₀ M d, fun _ hC₀ k _ hε =>
    paramLaw_map_firstK_le_of_le hd c p hc hp hM D hD R₀ hC₀ k hε⟩

/-- Sup bridge: a restricted density of a function continuous on the closed ball is bounded. -/
theorem restrictDensity_bddAbove {d : ℕ} (r : ℝ) (c : Pos d → ℝ)
    (hc : ContinuousOn c (Metric.closedBall 0 r)) :
    ∃ M : ℝ, ∀ x, KineticRiesz.LaneH.restrictDensity r c x ≤ M := by
  classical
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos d) r).exists_bound_of_continuousOn hc
  set Z : ℝ := ∫ y, (if ‖y‖ ≤ r then c y else 0)
  refine ⟨max C 0 / |Z|, fun x => ?_⟩
  have hnum : |(if ‖x‖ ≤ r then c x else 0)| ≤ max C 0 := by
    split_ifs with hx
    · exact (hC x (by simpa using hx)).trans (le_max_left _ _)
    · simp
  have hval : KineticRiesz.LaneH.restrictDensity r c x = (if ‖x‖ ≤ r then c x else 0) / Z := by
    simp only [KineticRiesz.LaneH.restrictDensity, Z]
  rw [hval]
  refine (le_abs_self _).trans ?_
  rw [abs_div]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg Z)

/-- Continuity of the radial densities of either kind in `lem:gavg` (l.7659-7660). -/
theorem continuous_of_kind {d : ℕ} (positiveKind : Bool) (q : Pos d → ℝ)
    (hfalse : positiveKind = false → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
      ∀ x, 1 ≤ ‖x‖ → q x = 0)
    (htrue : positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2))) :
    Continuous q := by
  cases positiveKind with
  | false => exact (hfalse rfl).1.continuous
  | true =>
    obtain ⟨κ, hκ⟩ := htrue rfl
    have : q = fun x => κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)) := funext hκ
    rw [this]
    fun_prop

/-- Sup bridge for `c_η = restrictDensity (restrictRadius pk η) c` of either kind. -/
theorem restrictDensity_kind_bddAbove {d : ℕ} (positiveKind : Bool) (r : ℝ) (q : Pos d → ℝ)
    (hfalse : positiveKind = false → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
      ∀ x, 1 ≤ ‖x‖ → q x = 0)
    (htrue : positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2))) :
    ∃ M : ℝ, ∀ x, KineticRiesz.LaneH.restrictDensity r q x ≤ M :=
  restrictDensity_bddAbove r q (continuous_of_kind positiveKind q hfalse htrue).continuousOn

end PosD

end KineticRiesz.Impl.Deletion
