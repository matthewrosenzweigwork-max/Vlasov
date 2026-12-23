module
public import KineticRiesz.Pro.ClassBoundary
public import KineticRiesz.Frozen.LaneF.PowersCond

/-! The three ordered families in the representative exit estimate. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF

variable {d q n : ℕ}

def touchPairs (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ (p.1 ∈ S ∨ p.2 ∈ S)

def famPairs (spec exc : Finset (Fin n)) : Fin 3 → Finset (Fin n × Fin n) :=
  ![touchPairs Finset.univ, touchPairs exc, touchPairs spec]

def famA (A A' A'' : ℝ) : Fin 3 → ℝ := ![A,A',A'']
def famU (η : ℝ) : Fin 3 → ℝ := ![2,1+η,1]

theorem famPair_ne (spec exc : Finset (Fin n)) :
    ∀ j, ∀ p ∈ famPairs spec exc j, p.1 ≠ p.2 := by
  intro j p hp
  fin_cases j <;> exact (Finset.mem_filter.mp hp).2.1

theorem famGrid {hq : 2*q ≤ d} {A A' A'' : ℝ} {spec exc : Finset (Fin n)} {x : Config d n} :
    onGrid hq (famPairs spec exc) (fun j => (n:ℝ)^(-famA A A' A'' j)) x ↔
      (∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (x i).1 (x j).1) ∧
      (∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) →
        (n:ℝ)^(-A') < gridDist q hq (x i).1 (x j).1) ∧
      (∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) →
        (n:ℝ)^(-A'') < gridDist q hq (x i).1 (x j).1) := by
  constructor
  · intro h
    exact ⟨fun i j hij => h 0 (i,j) (by simp [famPairs,touchPairs,hij]),
      fun i j hij h' => h 1 (i,j) (by simp [famPairs,touchPairs,hij,h']),
      fun i j hij h' => h 2 (i,j) (by simp [famPairs,touchPairs,hij,h'])⟩
  · rintro ⟨h1,h2,h3⟩ j p hp
    have h := famPair_ne spec exc j p hp
    fin_cases j
    · exact h1 _ _ h
    · exact h2 _ _ h (Finset.mem_filter.mp hp).2.2
    · exact h3 _ _ h (Finset.mem_filter.mp hp).2.2

theorem touchPairs_card (S : Finset (Fin n)) :
    ((touchPairs S).card : ℝ) ≤ 2*(n:ℝ)*S.card := by
  have h : touchPairs S ⊆ S ×ˢ Finset.univ ∪ Finset.univ ×ˢ S := by
    intro p hp
    simpa using (Finset.mem_filter.mp hp).2.2
  have h' := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h'
  have h'' : ((touchPairs S).card : ℝ) ≤ S.card*(n:ℝ) + n*(S.card:ℝ) := by exact_mod_cast h'
  linarith

theorem famCard {C η : ℝ} {spec exc : Finset (Fin n)}
    (he : (exc.card:ℝ) ≤ C*(n:ℝ)^η) (hs : (spec.card:ℝ) ≤ C) :
    ∀ j, ((famPairs spec exc j).card:ℝ) ≤ (1+2*|C|)*(n:ℝ)^(famU η j) := by
  intro j
  fin_cases j
  · change ((touchPairs Finset.univ : Finset (Fin n × Fin n)).card:ℝ) ≤ _ * (n:ℝ)^(2:ℝ)
    rw [Real.rpow_two]
    have h := Finset.card_le_univ (touchPairs (Finset.univ : Finset (Fin n)))
    rw [Fintype.card_prod,Fintype.card_fin] at h
    exact le_trans (by exact_mod_cast (show (touchPairs (Finset.univ : Finset (Fin n))).card ≤ n^2
      from by simpa [sq] using h)) (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (by positivity)))
  · by_cases hn : n = 0
    · subst n
      exact (touchPairs_card exc).trans (by simp; positivity)
    change ((touchPairs exc).card:ℝ) ≤ _ * (n:ℝ)^(1+η)
    rw [Real.rpow_add (by positivity),Real.rpow_one]
    refine (touchPairs_card exc).trans ?_
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(n:ℝ) by positivity)
    have h' := mul_le_mul_of_nonneg_right (le_abs_self C) (show 0 ≤ (n:ℝ) * (n:ℝ)^η by positivity)
    linarith [show 0 ≤ (n:ℝ) * (n:ℝ)^η by positivity]
  · change ((touchPairs spec).card:ℝ) ≤ _ * (n:ℝ)^(1:ℝ)
    rw [Real.rpow_one]
    refine (touchPairs_card spec).trans ?_
    linarith [mul_le_mul_of_nonneg_left (hs.trans (le_abs_self C)) (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]

theorem famRate {p : ℕ} {s eo β η lam A A' A'' R θ : ℝ}
    (hp : 2 ≤ p) (hP : PowersCond p q s eo β η lam A A' A'' R θ) :
    ∃ ξ:ℝ, 0 < ξ ∧ (∀ j, 0 < famA A A' A'' j) ∧ ∀ (l γ : ℝ), 3*l+γ ≤ ξ →
      ∀ j, 3*l+famU η j - famA A A' A'' j * ((p:ℝ)-1) ≤ -γ := by
  obtain ⟨_,_,_,_,_,hA,hA',hA'',_,_,_,_,h1,h2,h3,_⟩ := hP
  have hp' : 0 < (p:ℝ)-1 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [div_lt_iff₀ hp'] at h1 h2 h3
  refine ⟨min (A*((p:ℝ)-1)-2) (min (A'*((p:ℝ)-1)-(1+η)) (A''*((p:ℝ)-1)-1)),
    lt_min (sub_pos.mpr h1) (lt_min (sub_pos.mpr h2) (sub_pos.mpr h3)),?_,?_⟩
  · intro j
    fin_cases j <;> simp [famA] <;> linarith
  · intro l γ h j
    simp only [le_min_iff] at h
    fin_cases j <;> simp [famU,famA] <;> linarith

end KineticRiesz.Pro.Class
