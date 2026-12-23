module

public import KineticRiesz.Impl.LaneG.FailEntCentral
public import KineticRiesz.Impl.LaneG.FailEntPerm

/-!
# th:failure (iv), node Fiv2 (part d3-3): the support of the central law reads off the groups

Source: sec:jointentropy l.6443-6446 ("Different partitions have disjoint supports at the central
time, since within-group diameters are `o(B)` and center distances exceed `8B`").

* `grpSep m n τ`: configurations whose partition into groups is `‖x_a - x_b‖ < τ`;
* `comp_blkPerm_mem_grpSep_iff`, `comp_blkPerm_mem_grpBlocks_pi_iff`: both support pieces are
  unchanged by moving whole groups;
* `centralLaw_grpSep_compl`: if allowed centres are `8B`-separated and every member sits within
  `ε` of its group centre (`θ`-a.e.), with `2ε < B`, the central law is carried by `grpSep (4B)`.

Proof-internal helpers for th:failure; no frozen statement. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set ProbabilityTheory KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- The partition into groups is read off from position distances below `τ`. -/
@[expose] def grpSep (d m n : ℕ) (τ : ℝ) : Set (Config d (m * n)) :=
  {Z | ∀ a b, grpIdx a = grpIdx b ↔ ‖(Z a).1 - (Z b).1‖ < τ}

theorem measurableSet_grpSep (m n : ℕ) (τ : ℝ) : MeasurableSet (grpSep d m n τ) := by
  have : grpSep d m n τ = ⋂ a, ⋂ b, {Z : Config d (m * n) |
      grpIdx a = grpIdx b ↔ ‖(Z a).1 - (Z b).1‖ < τ} := by
    ext Z; simp [grpSep]
  rw [this]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  have hm : MeasurableSet {Z : Config d (m * n) | ‖(Z a).1 - (Z b).1‖ < τ} :=
    measurableSet_lt (((measurable_pi_apply a).fst.sub (measurable_pi_apply b).fst).norm)
      measurable_const
  by_cases h : grpIdx a = grpIdx b
  · simpa [h] using hm
  · simpa [h] using measurableSet_le measurable_const
      (((measurable_pi_apply a).fst.sub (measurable_pi_apply b).fst).norm)

theorem grpIdx_blkPerm {m n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin (m * n)) :
    grpIdx (blkPerm (m := m) τ a) = τ (grpIdx a) := by
  simp [grpIdx, blkPerm]

theorem blkPerm_mul {m n : ℕ} (τ τ' : Equiv.Perm (Fin n)) (a : Fin (m * n)) :
    blkPerm (m := m) τ (blkPerm (m := m) τ' a) = blkPerm (m := m) (τ * τ') a := by
  simp [blkPerm]

theorem blkPerm_one {m n : ℕ} (a : Fin (m * n)) :
    blkPerm (m := m) (1 : Equiv.Perm (Fin n)) a = a :=
  finProdFinEquiv.apply_symm_apply a

/-- A set is unchanged by moving whole groups once it is mapped into itself by every such move. -/
theorem comp_blkPerm_iff_of_imp {X : Type*} {m n : ℕ} {T : Set (Fin (m * n) → X)}
    (h : ∀ (τ : Equiv.Perm (Fin n)) Z, Z ∈ T → Z ∘ blkPerm τ ∈ T) (τ : Equiv.Perm (Fin n))
    (Z : Fin (m * n) → X) : Z ∘ blkPerm τ ∈ T ↔ Z ∈ T := by
  refine ⟨fun hZ => ?_, h τ Z⟩
  have := h τ⁻¹ _ hZ
  have he : (Z ∘ blkPerm τ) ∘ blkPerm τ⁻¹ = Z := by
    funext a; simp [Function.comp, blkPerm_mul, blkPerm_one]
  rwa [he] at this

theorem comp_blkPerm_mem_grpSep_iff {m n : ℕ} (r : ℝ) (τ : Equiv.Perm (Fin n))
    (Z : Config d (m * n)) : Z ∘ blkPerm τ ∈ grpSep d m n r ↔ Z ∈ grpSep d m n r := by
  refine comp_blkPerm_iff_of_imp (T := grpSep d m n r) (fun τ Z hZ a b => ?_) τ Z
  show grpIdx a = grpIdx b ↔ ‖(Z (blkPerm τ a)).1 - (Z (blkPerm τ b)).1‖ < r
  rw [← hZ (blkPerm τ a) (blkPerm τ b), grpIdx_blkPerm, grpIdx_blkPerm]
  exact τ.injective.eq_iff.symm

theorem comp_blkPerm_mem_grpBlocks_pi_iff {X : Type*} {m n : ℕ} (T₁ : Set (Fin m → X))
    (τ : Equiv.Perm (Fin n)) (Z : Fin (m * n) → X) :
    Z ∘ blkPerm τ ∈ grpBlocks ⁻¹' Set.pi univ (fun _ => T₁) ↔
      Z ∈ grpBlocks ⁻¹' Set.pi univ (fun _ => T₁) := by
  refine comp_blkPerm_iff_of_imp (T := grpBlocks ⁻¹' Set.pi univ (fun _ => T₁))
    (fun τ Z hZ i _ => ?_) τ Z
  show grpBlocks (Z ∘ blkPerm τ) i ∈ T₁
  have heq : grpBlocks (Z ∘ blkPerm τ) i = grpBlocks Z (τ i) := by
    funext a; simp [grpBlocks, blkPerm]
  rw [heq]; exact hZ (τ i) (mem_univ _)

/-- Fiv2d3-3: the central law is carried by `grpSep (4B)`. -/
theorem centralLaw_grpSep_compl {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (cp : Measure (Pos d × Pos d)) [IsFiniteMeasure cp] (θ : Measure Θ) [IsFiniteMeasure θ]
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop) (W : Θ → ℝ → Config d m)
    (hW : AEMeasurable (grpPhase W) (cp.prod θ)) {B ε : ℝ} (hεB : 2 * ε < B)
    (hsep : ∀ C P, allowed C P → ∀ i l, i ≠ l → 8 * B < ‖C i - C l‖)
    (hε : ∀ᵐ t ∂θ, ∀ a, ‖(W t 0 a).1‖ ≤ ε) :
    centralLaw cp θ allowed W (grpSep d m n (4 * B))ᶜ = 0 := by
  set ν := cp.prod θ
  set μ := Measure.pi fun _ : Fin n => ν
  set Aω := {ω : Fin n → (Pos d × Pos d) × Θ | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)}
  set Sep := {ω : Fin n → (Pos d × Pos d) × Θ |
    ∀ i l, i ≠ l → 8 * B < ‖(ω i).1.1 - (ω l).1.1‖}
  set Φ : (Fin n → (Pos d × Pos d) × Θ) → Fin n → Config d m := fun ω i => grpPhase W (ω i)
  have hG : (fun ω : Fin n → (Pos d × Pos d) × Θ =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) =
        grpJoin ∘ Φ := by
    funext ω; exact grpConfig_zero_eq W ω
  have hΦ : AEMeasurable Φ μ :=
    AEMeasurable.of_eval fun i =>
      hW.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hGm : AEMeasurable (grpJoin ∘ Φ) (μ[|Aω]) :=
    measurable_grpJoin.comp_aemeasurable (hΦ.mono_ac cond_absolutelyContinuous)
  have hSepm : MeasurableSet Sep := by
    have : Sep = ⋂ i, ⋂ l, {ω : Fin n → (Pos d × Pos d) × Θ |
        i ≠ l → 8 * B < ‖(ω i).1.1 - (ω l).1.1‖} := by ext ω; simp [Sep]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun l => ?_
    by_cases h : i = l
    · simp [h]
    · simpa [h] using measurableSet_lt measurable_const
        (((measurable_pi_apply i).fst.fst.sub (measurable_pi_apply l).fst.fst).norm)
  -- a.e. every member sits within `ε` of its centre
  have hν : ∀ᵐ x ∂ν, ∀ a, ‖(W x.2 0 a).1‖ ≤ ε := by
    rw [ae_iff] at hε ⊢
    have : {x : (Pos d × Pos d) × Θ | ¬ ∀ a, ‖(W x.2 0 a).1‖ ≤ ε} =
        univ ×ˢ {t | ¬ ∀ a, ‖(W t 0 a).1‖ ≤ ε} := by ext x; simp
    rw [this, Measure.prod_prod, hε, mul_zero]
  have hμ : ∀ᵐ ω ∂μ, ∀ i, ∀ a, ‖(W (ω i).2 0 a).1‖ ≤ ε :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae
      (p := fun x => ∀ a, ‖(W x.2 0 a).1‖ ≤ ε) hν
  have hgood : ∀ᵐ ω ∂μ, ω ∈ Sep → (grpJoin ∘ Φ) ω ∈ grpSep d m n (4 * B) := by
    filter_upwards [hμ] with ω hω hS a b
    simp only [Function.comp, grpJoin, Φ, grpPhase]
    set i := (finProdFinEquiv.symm a).2
    set l := (finProdFinEquiv.symm b).2
    have ha := hω i (finProdFinEquiv.symm a).1
    have hb := hω l (finProdFinEquiv.symm b).1
    change i = l ↔ _
    have hdiff : (ω i).1.1 + (W (ω i).2 0 (finProdFinEquiv.symm a).1).1 -
        ((ω l).1.1 + (W (ω l).2 0 (finProdFinEquiv.symm b).1).1) =
        ((ω i).1.1 - (ω l).1.1) + ((W (ω i).2 0 (finProdFinEquiv.symm a).1).1 -
          (W (ω l).2 0 (finProdFinEquiv.symm b).1).1) := by abel
    have hsmall := norm_sub_le (W (ω i).2 0 (finProdFinEquiv.symm a).1).1
      (W (ω l).2 0 (finProdFinEquiv.symm b).1).1
    have hn0 := norm_nonneg (W (ω l).2 0 (finProdFinEquiv.symm b).1).1
    have hn0' := norm_nonneg (W (ω i).2 0 (finProdFinEquiv.symm a).1).1
    rw [hdiff]
    constructor
    · intro hil
      have h0 : (ω i).1.1 - (ω l).1.1 = 0 := by rw [hil, sub_self]
      rw [h0, zero_add]
      linarith
    · intro hlt
      by_contra hil
      have h8 := hS i l hil
      have := norm_sub_norm_le ((ω i).1.1 - (ω l).1.1)
        (-((W (ω i).2 0 (finProdFinEquiv.symm a).1).1 - (W (ω l).2 0 (finProdFinEquiv.symm b).1).1))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
  have hAS : Aω ⊆ Sep := fun ω hω => hsep _ _ hω
  unfold centralLaw
  rw [hG, Measure.map_apply_of_aemeasurable hGm (measurableSet_grpSep m n _).compl,
    ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul]
  have h0 : μ.restrict Aω ((grpJoin ∘ Φ) ⁻¹' (grpSep d m n (4 * B))ᶜ) = 0 := by
    refine le_antisymm ?_ bot_le
    calc μ.restrict Aω ((grpJoin ∘ Φ) ⁻¹' (grpSep d m n (4 * B))ᶜ)
        ≤ μ.restrict Sep ((grpJoin ∘ Φ) ⁻¹' (grpSep d m n (4 * B))ᶜ) :=
          Measure.restrict_mono hAS le_rfl _
      _ = μ ((grpJoin ∘ Φ) ⁻¹' (grpSep d m n (4 * B))ᶜ ∩ Sep) := Measure.restrict_apply' hSepm
      _ = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hgood] with ω hω hmem
          exact hmem.1 (hω hmem.2)
  rw [h0, mul_zero]

end KineticRiesz.Impl.LaneG.FailEnt
