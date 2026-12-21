module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Round
public import KineticRiesz.Frozen.Shared.Phase

/-!
# S2 (eq:good) generic geometry: a polynomial grid on a phase-space ball (l.1947-1950)

"A polynomial grid therefore suffices on each ball of radius `N^{D₀+1}`": an explicit finite set of
offsets of cardinality `≤ (2R/η + 3)^{2d}` that is `dη`-dense in the ball of radius `R`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz

/-- Rounding a point of `Pos d` with `‖x‖ ≤ R` to the grid `η ℤ^d ∩ [-Pη, Pη]^d`. -/
theorem exists_grid_pos (d : ℕ) {R η : ℝ} (hη : 0 < η) (hR : 0 ≤ R) :
    ∃ G : Finset (Pos d), (G.card : ℝ) ≤ (2 * R / η + 3) ^ d ∧
      ∀ x : Pos d, ‖x‖ ≤ R → ∃ o ∈ G, ‖x - o‖ ≤ d * η := by
  set P : ℤ := ⌈R / η⌉ with hP
  have hP0 : 0 ≤ P := Int.ceil_nonneg (div_nonneg hR hη.le)
  set I : Finset ℤ := Finset.Icc (-P) P with hI
  set G : Finset (Pos d) :=
    (Fintype.piFinset fun _ : Fin d => I).image fun p => WithLp.toLp 2 fun i => η * (p i : ℝ) with hG
  refine ⟨G, ?_, ?_⟩
  · have hc : (G.card : ℝ) ≤ ((Fintype.piFinset fun _ : Fin d => I).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    refine hc.trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have hIc : (I.card : ℝ) = 2 * P + 1 := by
      rw [hI, Int.card_Icc]
      have : (0 : ℤ) ≤ P + 1 - -P := by omega
      have h1 : (((P + 1 - -P).toNat : ℤ) : ℝ) = ((P + 1 - -P : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg this]
      rw [Int.cast_natCast] at h1
      rw [h1]; push_cast; ring
    rw [hIc]
    have hPle : (P : ℝ) ≤ R / η + 1 := (Int.ceil_lt_add_one _).le
    rw [mul_div_assoc]
    linarith
  · intro x hx
    set p : Fin d → ℤ := fun i => round (x i / η) with hp
    have hpI : p ∈ Fintype.piFinset fun _ : Fin d => I := by
      rw [Fintype.mem_piFinset]
      intro i
      have h1 := abs_sub_round (x i / η)
      have h2 : |x i / η| ≤ R / η := by
        rw [abs_div, abs_of_pos hη]
        exact div_le_div_of_nonneg_right ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans hx) hη.le
      have h3 : |(p i : ℝ)| ≤ R / η + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (p i : ℝ) (x i / η)
        rw [abs_sub_comm] at h1
        simp only [hp] at this ⊢
        linarith
      have h4 : R / η ≤ (P : ℝ) := Int.le_ceil _
      have h5 : |(p i : ℝ)| < P + 1 := by linarith
      have h6 : |p i| < P + 1 := by exact_mod_cast h5
      rw [hI, Finset.mem_Icc]
      constructor <;> [linarith [neg_abs_le (p i)]; linarith [le_abs_self (p i)]]
    refine ⟨_, Finset.mem_image_of_mem _ hpI, ?_⟩
    have hco : ∀ i, ‖(x - WithLp.toLp 2 fun i => η * (p i : ℝ)) i‖ ≤ η / 2 := by
      intro i
      rw [PiLp.sub_apply, PiLp.toLp_apply, Real.norm_eq_abs]
      have h1 := abs_sub_round (x i / η)
      have e : x i - η * (p i : ℝ) = η * (x i / η - round (x i / η)) := by
        simp only [hp]; field_simp
      rw [e, abs_mul, abs_of_pos hη]
      nlinarith
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i, ‖(x - WithLp.toLp 2 fun i => η * (p i : ℝ)) i‖ ^ 2 ≤ ((d : ℝ) * η) ^ 2 := by
      calc ∑ i, ‖(x - WithLp.toLp 2 fun i => η * (p i : ℝ)) i‖ ^ 2 ≤ ∑ _i : Fin d, (η / 2) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hco i) 2
        _ = (d : ℝ) * (η / 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((d : ℝ) * η) ^ 2 := by
            have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
            nlinarith [sq_nonneg η]
    calc √(∑ i, ‖(x - WithLp.toLp 2 fun i => η * (p i : ℝ)) i‖ ^ 2) ≤ √(((d : ℝ) * η) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = (d : ℝ) * η := Real.sqrt_sq (by positivity)

/-- The phase-space grid: offsets `G ⊆ Phase d`, `#G ≤ (2R/η + 3)^{2d}`, `dη`-dense in the `R`-ball. -/
theorem exists_grid (d : ℕ) {R η : ℝ} (hη : 0 < η) (hR : 0 ≤ R) :
    ∃ G : Finset (Phase d), (G.card : ℝ) ≤ (2 * R / η + 3) ^ (2 * d) ∧
      ∀ y : Phase d, ‖y‖ ≤ R → ∃ o ∈ G, ‖y - o‖ ≤ d * η := by
  obtain ⟨Gp, hc, hcov⟩ := exists_grid_pos d hη hR
  refine ⟨Gp ×ˢ Gp, ?_, fun y hy => ?_⟩
  · rw [Finset.card_product, Nat.cast_mul, pow_mul', sq]
    exact mul_le_mul hc hc (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)
  · obtain ⟨o₁, ho₁, h₁⟩ := hcov y.1 ((norm_fst_le y).trans hy)
    obtain ⟨o₂, ho₂, h₂⟩ := hcov y.2 ((norm_snd_le y).trans hy)
    refine ⟨(o₁, o₂), Finset.mem_product.2 ⟨ho₁, ho₂⟩, ?_⟩
    rw [Prod.norm_def]
    exact max_le h₁ h₂

end KineticRiesz.Impl.LaneC.ShiftsAux
