module

public import KineticRiesz.Impl.LaneC.FailIII.LabelAvg
public import KineticRiesz.Impl.LaneC.FailIII.Section

/-!
# th:failure (iii), node Fiii5 (5e): from the per-selection bound to the label average

* `sum_J_eq`: a sum over the label maps `φ` with `grpIdx ∘ φ` injective is the sum over the injective group choices `g` and the member
  choices `a` of `f (secIdx g a)` (the bijection `(g, a) ↦ finProdFinEquiv ∘ (a, g)`);
* `card_J_eq`: the corresponding count;
* `avg_bound`: if for every injective `g` the member-sum of `Q.map (pick (secIdx g a))` is bounded by `W * m ^ k * P B`, then the uniform
  average over label maps is bounded by `W * P B`.
Generic. Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Finset KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

/-- The labels picked by a label map. -/
@[expose] def pick {d N k : ℕ} (φ : Fin k → Fin N) : Config d N → Config d k := fun Z i => Z (φ i)

theorem measurable_pick {d N k : ℕ} (φ : Fin k → Fin N) : Measurable (pick (d := d) φ) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (φ i)

/-- The (group, member) decomposition of the label maps. -/
@[expose] def labelEquiv (m n k : ℕ) : (Fin k → Fin m) × (Fin k → Fin n) ≃ (Fin k → Fin (m * n)) :=
  { toFun := fun p l => finProdFinEquiv (p.1 l, p.2 l)
    invFun := fun φ => (fun l => (finProdFinEquiv.symm (φ l)).1, fun l => (finProdFinEquiv.symm (φ l)).2)
    left_inv := fun p => by simp
    right_inv := fun φ => funext fun l =>
      finProdFinEquiv.apply_symm_apply (φ l) }

theorem labelEquiv_apply {m n k : ℕ} (a : Fin k → Fin m) (g : Fin k → Fin n) :
    labelEquiv m n k (a, g) = secIdx g a := rfl

theorem grpIdx_secIdx {m n k : ℕ} (g : Fin k → Fin n) (a : Fin k → Fin m) (l : Fin k) :
    grpIdx (m := m) (secIdx g a l) = g l := by
  simp [grpIdx, secIdx]

theorem sum_J_eq {m n k : ℕ} (f : (Fin k → Fin (m * n)) → ℝ≥0∞) :
    ∑ φ ∈ univ.filter (fun φ : Fin k → Fin (m * n) => Function.Injective fun i => grpIdx (m := m) (φ i)),
        f φ =
      ∑ g ∈ univ.filter (fun g : Fin k → Fin n => Function.Injective g),
        ∑ a : Fin k → Fin m, f (secIdx g a) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp (labelEquiv m n k)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : Function.Injective g
  · simp only [labelEquiv_apply, hg, ite_true]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (fun i => grpIdx (m := m) (secIdx g a i)) = g := funext fun i => grpIdx_secIdx g a i
    simp [this, hg]
  · simp only [hg, ite_false]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : (fun i => grpIdx (m := m) (secIdx g a i)) = g := funext fun i => grpIdx_secIdx g a i
    simp [labelEquiv_apply, this, hg]

theorem card_J_eq {m n k : ℕ} :
    ((univ.filter (fun φ : Fin k → Fin (m * n) =>
        Function.Injective fun i => grpIdx (m := m) (φ i))).card : ℝ≥0∞) =
      ((univ.filter (fun g : Fin k → Fin n => Function.Injective g)).card : ℝ≥0∞) * (m : ℝ≥0∞) ^ k := by
  have h := sum_J_eq (m := m) (n := n) (k := k) (fun _ => (1 : ℝ≥0∞))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at h
  rw [h]
  push_cast
  ring

theorem avg_bound {d m n k : ℕ} (hm : 0 < m) (hnk : k ≤ n) (Q : Measure (Config d (m * n)))
    (P : Measure (Config d k)) (c₀ W : ℝ≥0∞)
    (hPG : ∀ g : Fin k → Fin n, Function.Injective g → ∀ B : Set (Config d k), MeasurableSet B →
      c₀ * ∑ a : Fin k → Fin m, (Q.map (pick (secIdx g a))) B ≤ W * (m : ℝ≥0∞) ^ k * P B)
    {B : Set (Config d k)} (hB : MeasurableSet B) :
    c₀ * ((((univ.filter fun φ : Fin k → Fin (m * n) =>
          Function.Injective fun i => grpIdx (m := m) (φ i)).card : ℝ≥0∞)⁻¹) •
      ∑ φ ∈ univ.filter (fun φ : Fin k → Fin (m * n) =>
          Function.Injective fun i => grpIdx (m := m) (φ i)), Q.map (pick φ)) B ≤ W * P B := by
  set J := univ.filter (fun φ : Fin k → Fin (m * n) =>
      Function.Injective fun i => grpIdx (m := m) (φ i)) with hJ
  set I := univ.filter (fun g : Fin k → Fin n => Function.Injective g) with hI
  have hIne : I.Nonempty := by
    refine ⟨fun i => Fin.castLE hnk i, ?_⟩
    simp only [hI, mem_filter, mem_univ, true_and]
    exact Fin.castLE_injective hnk
  have hI0 : (I.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hIne.card_pos.ne'
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hJ0 : (J.card : ℝ≥0∞) ≠ 0 := by
    rw [hJ, card_J_eq]
    exact mul_ne_zero hI0 (pow_ne_zero _ hm0)
  have hJt : (J.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  have h1 : ∑ φ ∈ J, (Q.map (pick φ)) B =
      ∑ g ∈ I, ∑ a : Fin k → Fin m, (Q.map (pick (secIdx g a))) B :=
    sum_J_eq (fun φ => (Q.map (pick φ)) B)
  rw [h1, mul_left_comm, Finset.mul_sum]
  calc (J.card : ℝ≥0∞)⁻¹ * ∑ g ∈ I, c₀ * ∑ a : Fin k → Fin m, (Q.map (pick (secIdx g a))) B
      ≤ (J.card : ℝ≥0∞)⁻¹ * ∑ g ∈ I, W * (m : ℝ≥0∞) ^ k * P B := by
        refine mul_le_mul_right (Finset.sum_le_sum fun g hg => ?_) _
        exact hPG g (by simpa [hI] using hg) B hB
    _ = (J.card : ℝ≥0∞)⁻¹ * ((I.card : ℝ≥0∞) * (m : ℝ≥0∞) ^ k * (W * P B)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = W * P B := by
        rw [← mul_assoc, ← card_J_eq, ← hJ, ENNReal.inv_mul_cancel hJ0 hJt, one_mul]

end KineticRiesz.Impl.LaneC.FailIII
