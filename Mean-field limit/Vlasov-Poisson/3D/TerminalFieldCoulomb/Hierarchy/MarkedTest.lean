import Mathlib
import TerminalFieldCoulomb.Hierarchy.IsC12Algebra
import TerminalFieldCoulomb.Hierarchy.MarkedMarginal

/-!
# The marked tests of the corresponding source passage and their generator (`cmp_marked_eq`)

Source (the corresponding source passage): "Use a smooth test of `Z_k` times `∏_{j>k} w(s, z_j)` in the full forward
equation."  With `N = k + m` (omitted labels last, as in `markedMarginal`):

* `retProj`, `omProj j`: the continuous linear projections `y ↦ Z_k` and `y ↦ z_{k+j}`
  (`retProj_eq`, `omProj_eq`: they are the two components of `markSplit`);
* `markedTest φ w s y = φ(s, Z_k) ∏_j w(s, z_{k+j})`, with time-dependent marks `w(s, ·)`;
* `isC12On_markedTest`: `C^{1,2}` if `φ` and `w` are (general finite products,
  `isC12On_finset_prod`);
* `genDrift_finset_prod`: for factors of which, in each noise direction, at most one has a
  nonzero derivative ("the independent velocity noises have zero cross variation"), the generator
  of the product is `∑_a (L F_a) ∏_{a' ≠ a} F_{a'}`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology
open TerminalFieldCoulomb.Existence

section Prod

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Type*} [DecidableEq α] {T : ℝ}

theorem isC12On_const (T c : ℝ) : HRS.IsC12On T univ (fun (_ : ℝ) (_ : E) => c) where
  cont := continuousOn_const
  hasFDerivAt _ _ _ _ := (differentiableAt_const c).hasFDerivAt
  hasFDerivAt_fderiv _ _ _ _ := by
    simp only [fderiv_fun_const]
    exact (differentiableAt_const _).hasFDerivAt
  cont_fderiv := by simp only [fderiv_fun_const, Pi.zero_apply]; exact continuousOn_const
  cont_fderiv₂ := by simp only [fderiv_fun_const, Pi.zero_def]; exact continuousOn_const
  hasDerivWithinAt _ _ _ _ := by
    simp only [derivWithin_fun_const, Pi.zero_apply]
    exact hasDerivWithinAt_const _ _ _
  cont_deriv := by simp only [derivWithin_fun_const, Pi.zero_apply]; exact continuousOn_const

/-- Finite products of `C^{1,2}` functions are `C^{1,2}`. -/
theorem isC12On_finset_prod (hT : 0 < T) (S : Finset α) {F : α → ℝ → E → ℝ}
    (hF : ∀ a ∈ S, HRS.IsC12On T univ (F a)) :
    HRS.IsC12On T univ (fun s y => ∏ a ∈ S, F a s y) := by
  induction S using Finset.induction_on with
  | empty => simpa using isC12On_const (E := E) T 1
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact isC12On_mul hT (hF a (Finset.mem_insert_self a S))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- If every factor has zero derivative in direction `e`, so has the product. -/
theorem fderiv_finset_prod_apply_eq_zero (hT : 0 < T) (S : Finset α) {F : α → ℝ → E → ℝ}
    (hF : ∀ a ∈ S, HRS.IsC12On T univ (F a)) {s : ℝ} (hs : s ∈ Icc 0 T) (y e : E)
    (h0 : ∀ a ∈ S, fderiv ℝ (F a s) y e = 0) :
    fderiv ℝ (fun y => ∏ a ∈ S, F a s y) y e = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hF' : ∀ b ∈ S, HRS.IsC12On T univ (F b) := fun b hb => hF b (Finset.mem_insert_of_mem hb)
    simp only [Finset.prod_insert ha]
    rw [isC12On_fderiv_mul_eq (hF a (Finset.mem_insert_self a S))
      (isC12On_finset_prod hT S hF') hs y]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ih hF' fun b hb => h0 b (Finset.mem_insert_of_mem hb), h0 a (Finset.mem_insert_self a S)]
    ring

/-- **Generator of a product with no cross variation.** -/
theorem genDrift_finset_prod (hT : 0 < T) (S : Finset α) {F : α → ℝ → E → ℝ}
    (hF : ∀ a ∈ S, HRS.IsC12On T univ (F a)) (b : ℝ → E → E) (σ : ι → E) {s : ℝ}
    (hs : s ∈ Icc 0 T) (y : E)
    (horth : ∀ k, ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
      fderiv ℝ (F a s) y (σ k) = 0 ∨ fderiv ℝ (F a' s) y (σ k) = 0) :
    genDrift T (fun s y => ∏ a ∈ S, F a s y) b σ s y =
      ∑ a ∈ S, genDrift T (F a) b σ s y * ∏ a' ∈ S.erase a, F a' s y := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    unfold genDrift
    simp
  | insert a S ha ih =>
    have hF' : ∀ b ∈ S, HRS.IsC12On T univ (F b) := fun b hb => hF b (Finset.mem_insert_of_mem hb)
    have hFa := hF a (Finset.mem_insert_self a S)
    have e : (fun s y => ∏ a ∈ insert a S, F a s y) =
        fun s y => F a s y * ∏ a ∈ S, F a s y := by
      funext s y; rw [Finset.prod_insert ha]
    rw [e, genDrift_mul hT hFa (isC12On_finset_prod hT S hF') hs y,
      ih hF' fun k b hb b' hb' hbb' => horth k b (Finset.mem_insert_of_mem hb) b'
        (Finset.mem_insert_of_mem hb') hbb']
    have hcross : ∑ k, fderiv ℝ (F a s) y (σ k) * fderiv ℝ (fun y => ∏ a ∈ S, F a s y) y (σ k)
        = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : fderiv ℝ (F a s) y (σ k) = 0
      · rw [h, zero_mul]
      · rw [fderiv_finset_prod_apply_eq_zero hT S hF' hs y (σ k) fun b hb =>
          (horth k a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb)
            (fun e => ha (e ▸ hb))).resolve_left h, mul_zero]
    rw [hcross, add_zero, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    have : ∀ c ∈ S, (insert a S).erase c = insert a (S.erase c) := fun c hc =>
      Finset.erase_insert_of_ne (fun e => ha (e ▸ hc))
    have hR : ∑ c ∈ S, genDrift T (F c) b σ s y * ∏ a' ∈ (insert a S).erase c, F a' s y =
        ∑ c ∈ S, F a s y * (genDrift T (F c) b σ s y * ∏ a' ∈ S.erase c, F a' s y) :=
      Finset.sum_congr rfl fun c hc => by
        rw [this c hc, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
    rw [hR]
    ring

end Prod

section Marked

variable {k m : ℕ}

/-- The retained projection `y ↦ Z_k = (z_1, …, z_k)`. -/
noncomputable def retProj (k m : ℕ) : PS (k + m) →L[ℝ] (Fin k → Phase1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y i => (y.1 (Fin.castAdd m i), y.2 (Fin.castAdd m i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The projection `y ↦ z_{k+j}` onto an omitted label. -/
noncomputable def omProj (k m : ℕ) (j : Fin m) : PS (k + m) →L[ℝ] Phase1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (y.1 (Fin.natAdd k j), y.2 (Fin.natAdd k j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem retProj_apply (y : PS (k + m)) (i : Fin k) :
    retProj k m y i = (y.1 (Fin.castAdd m i), y.2 (Fin.castAdd m i)) := rfl

@[simp] theorem omProj_apply (j : Fin m) (y : PS (k + m)) :
    omProj k m j y = (y.1 (Fin.natAdd k j), y.2 (Fin.natAdd k j)) := rfl

theorem retProj_eq (y : PS (k + m)) : retProj k m y = (markSplit k m y).1 := by
  funext i
  simp only [markSplit, MeasurableEquiv.trans_apply, splitEquiv_apply_fst, labelEquiv_apply,
    retProj_apply]

theorem omProj_eq (j : Fin m) (y : PS (k + m)) : omProj k m j y = (markSplit k m y).2 j := by
  simp only [markSplit, MeasurableEquiv.trans_apply, splitEquiv_apply_snd, labelEquiv_apply,
    omProj_apply]

/-- The marked test `φ(s, Z_k) ∏_{j} w(s, z_{k+j})` of the corresponding source passage. -/
noncomputable def markedTest (k m : ℕ) (φ : ℝ → (Fin k → Phase1) → ℝ) (w : ℝ → Phase1 → ℝ) :
    ℝ → PS (k + m) → ℝ :=
  fun s y => φ s (retProj k m y) * ∏ j, w s (omProj k m j y)

theorem isC12On_markProd {T : ℝ} (hT : 0 < T) {w : ℝ → Phase1 → ℝ}
    (hw : HRS.IsC12On T univ w) :
    HRS.IsC12On T univ (fun s (y : PS (k + m)) => ∏ j, w s (omProj k m j y)) :=
  isC12On_finset_prod hT Finset.univ fun j _ => isC12On_comp_clm (omProj k m j) hw

/-- **The marked tests are `C^{1,2}`.** -/
theorem isC12On_markedTest {T : ℝ} (hT : 0 < T) {φ : ℝ → (Fin k → Phase1) → ℝ}
    (hφ : HRS.IsC12On T univ φ) {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) :
    HRS.IsC12On T univ (markedTest k m φ w) :=
  isC12On_mul hT (isC12On_comp_clm (retProj k m) hφ) (isC12On_markProd hT hw)

end Marked

end TerminalFieldCoulomb.Hierarchy
