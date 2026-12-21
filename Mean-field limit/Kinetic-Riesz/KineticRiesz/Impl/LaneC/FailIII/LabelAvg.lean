module

public import KineticRiesz.Impl.LaneG.FailEntBadMarg
public import KineticRiesz.Impl.LaneG.FailEntPerm

/-!
# th:failure (iii), node Fiii5 (part 5b): the label average of I3-Dk is an average over label maps

The left side of I3-Dk averages the laws of the labels `σ (castLE i)` over the permutations `σ` whose first
`k` labels lie in distinct groups. Every label map `φ : Fin k → Fin N` with `grpIdx ∘ φ` injective is the
restriction of the same number of permutations (F's `exists_perm_castLE_eq`), so the average equals the
uniform average over such `φ`.

* `card_fiber_castLE`, `labelAvg_eq`. Generic. Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Finset KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

/-- The permutations restricting to an injection `φ` are as many as those fixing the first `k` points. -/
theorem card_fiber_castLE {N k : ℕ} (hk : k ≤ N) (φ : Fin k → Fin N) (hφ : Function.Injective φ) :
    (univ.filter fun σ : Equiv.Perm (Fin N) => (fun i => σ (Fin.castLE hk i)) = φ).card =
      (univ.filter fun σ : Equiv.Perm (Fin N) =>
        (fun i => σ (Fin.castLE hk i)) = Fin.castLE hk).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_castLE_eq hk φ hφ
  refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    funext i
    have h1 : σ (Fin.castLE hk i) = φ i := congrFun hσ i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1]
    rw [← hτ i, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    refine ⟨τ * σ, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      funext i
      have h1 : σ (Fin.castLE hk i) = Fin.castLE hk i := congrFun hσ i
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, hτ]
    · rw [← mul_assoc, inv_mul_cancel, one_mul]

variable {X : Type*} [MeasurableSpace X]

/-- Fiii5 (5b): the I3-Dk label average equals the uniform average over label maps `φ` with
`grpIdx ∘ φ` injective. -/
theorem labelAvg_eq {m n k : ℕ} (hk : k ≤ m * n) (Q : Measure (Fin (m * n) → X)) :
    ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
          Function.Injective fun i : Fin k => grpIdx (m := m) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m * n)) =>
          Function.Injective fun i : Fin k => grpIdx (m := m) (σ (Fin.castLE hk i))),
        Q.map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) =
    ((((Finset.univ.filter fun φ : Fin k → Fin (m * n) =>
          Function.Injective fun i : Fin k => grpIdx (m := m) (φ i)).card : ℝ≥0∞)⁻¹) •
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin (m * n) =>
          Function.Injective fun i : Fin k => grpIdx (m := m) (φ i)),
        Q.map fun Z (i : Fin k) => Z (φ i)) := by
  set I := Finset.univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
    Function.Injective fun i : Fin k => grpIdx (m := m) (σ (Fin.castLE hk i)) with hI
  set J := Finset.univ.filter fun φ : Fin k → Fin (m * n) =>
    Function.Injective fun i : Fin k => grpIdx (m := m) (φ i) with hJ
  set r : Equiv.Perm (Fin (m * n)) → Fin k → Fin (m * n) := fun σ i => σ (Fin.castLE hk i) with hr
  set f : (Fin k → Fin (m * n)) → Measure (Fin k → X) := fun φ => Q.map fun Z (i : Fin k) => Z (φ i)
  set c := (univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
    (fun i => σ (Fin.castLE hk i)) = Fin.castLE hk).card with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Finset.card_ne_zero]
    exact ⟨1, by simp⟩
  have hmaps : ∀ σ ∈ I, r σ ∈ J := fun σ hσ => by
    simp only [hI, hJ, mem_filter, mem_univ, true_and] at hσ ⊢
    exact hσ
  have hfib : ∀ φ ∈ J, (I.filter fun σ => r σ = φ).card = c := fun φ hφ => by
    have hφ' : Function.Injective φ := by
      simp only [hJ, mem_filter, mem_univ, true_and] at hφ
      exact hφ.of_comp.of_comp
    have hset : (I.filter fun σ => r σ = φ) =
        univ.filter fun σ : Equiv.Perm (Fin (m * n)) => (fun i => σ (Fin.castLE hk i)) = φ := by
      ext σ
      simp only [hI, hJ, mem_filter, mem_univ, true_and, hr] at hφ ⊢
      constructor
      · exact fun h => h.2
      · intro h; subst h; exact ⟨hφ, rfl⟩
    rw [hset, card_fiber_castLE hk φ hφ', hc]
  have hcard : I.card = c * J.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hsum : ∑ σ ∈ I, Q.map (fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) =
      (c : ℝ≥0∞) • ∑ φ ∈ J, f φ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f φ) (fun σ hσ => by
        simp only [mem_filter] at hσ
        rw [← hσ.2]), Finset.sum_const, hfib φ hφ, Nat.cast_smul_eq_nsmul]
  rw [hsum, hcard, smul_smul, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast hc0))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_comm (c : ℝ≥0∞)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hc0) (ENNReal.natCast_ne_top _), mul_one]

end KineticRiesz.Impl.LaneC.FailIII
