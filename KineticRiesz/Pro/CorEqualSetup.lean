module
public import KineticRiesz.Frozen.LaneF.GridIdx
public import KineticRiesz.Impl.LaneA.ThClassGridChar

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-- The common-grid stop scales in the printed proof. No bound on β−A′ and no ExtraCond:
choose A just beyond 2/(p−1), and in p=2 also strictly below four. -/
theorem common_exponents (p : ℕ) (hp : 2 ≤ p) {β e : ℝ}
    (hβ : 2 / ((p:ℝ)-1) < β) (he0 : 0 ≤ e) (he : e < 1/4) :
    ∃ A R θ : ℝ,
      2 / ((p:ℝ)-1) < A ∧ A < β ∧
      (p = 2 → (1 + A*e)/2 < R) ∧ (3 ≤ p → (1+e)/(p:ℝ) < R) ∧
      0 < R ∧ R < θ ∧ θ < 1 := by
  rcases eq_or_lt_of_le hp with rfl|hp'
  · have h2β : 2 < β := by norm_num at hβ; exact hβ
    obtain ⟨A,hA,hA'⟩ := exists_between (lt_min h2β (by norm_num : (2:ℝ)<4))
    have hA4 := hA'.trans_le (min_le_right β 4)
    have hAβ := hA'.trans_le (min_le_left β 4)
    have hAe : A*e < 1 := calc
      A*e ≤ 4*e := mul_le_mul_of_nonneg_right hA4.le he0
      _ < 1 := by linarith
    have hR0 : 0 < (1+A*e)/2 := by positivity
    obtain ⟨R,hR,hR'⟩ := exists_between (show (1+A*e)/2 < 1 by linarith)
    obtain ⟨θ,hθ,hθ'⟩ := exists_between hR'
    refine ⟨A,R,θ,by norm_num; exact hA,hAβ,fun _ => hR,fun hh => ?_,hR0.trans hR,hθ,hθ'⟩
    omega
  · have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    obtain ⟨A,hA,hA'⟩ := exists_between hβ
    have hR0 : 0 < (1+e)/(p:ℝ) := by positivity
    obtain ⟨R,hR,hR'⟩ := exists_between (show (1+e)/(p:ℝ) < 1 from
      (div_lt_iff₀ hp0).2 (by linarith))
    obtain ⟨θ,hθ,hθ'⟩ := exists_between hR'
    exact ⟨A,R,θ,hA,hA',fun heq => absurd heq hp'.ne',fun _ => hR,hR0.trans hR,hθ,hθ'⟩

def side (β : ℝ) (n q : ℕ) (_ : Fin n) (_ : Fin q) : ℕ := ⌈(n:ℝ)^β⌉₊

theorem side_pos {β : ℝ} {n q : ℕ} (hn : 0 < n) (i : Fin n) (j : Fin q) :
    0 < side β n q i j := by
  unfold side
  exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem cardinality (β : ℝ) (n q : ℕ) :
    Fintype.card (Σ i : Fin n, GridIdx (side β n q i)) = n * ⌈(n:ℝ)^β⌉₊ ^ q := by
  rw [Fintype.card_sigma]
  calc
    (∑ i : Fin n, Fintype.card (GridIdx (side β n q i))) =
        ∑ _i : Fin n, ⌈(n:ℝ)^β⌉₊ ^ q := by
      apply Finset.sum_congr rfl
      intro i _
      change Fintype.card (Fin q → Fin ⌈(n:ℝ)^β⌉₊) = ⌈(n:ℝ)^β⌉₊ ^ q
      rw [Fintype.card_pi_const, Fintype.card_fin]
    _ = _ := by simp

end KineticRiesz.Pro.EqualGrid
