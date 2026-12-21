module

public import KineticRiesz.Impl.LaneA.ThClassAlias
public import KineticRiesz.Frozen.LaneF.GridDFT
public import KineticRiesz.Frozen.LaneF.FreqL1
public import KineticRiesz.Frozen.LaneF.GridAngle

/-!
# th:class TC-17c layer 1 (author A): characters of a rectangular grid

Finite Fourier analysis on `GridIdx S` with the angles `gridAngle` and the frozen `gridDFT`/`freqL1`:
- `gchar p α = e^{i p·θ(α)}`, `sum_gchar` (orthogonality: `∑_α gchar p α = M·1[S | p]`);
- `gridDFT_apply` (coordinate form of the frozen `gridDFT`), `gridDFT_inv` (inversion on the grid);
- shortest representatives: `two_mul_abs_shortRep_le`, `abs_shortRep_le_of_dvd` (minimality),
  `eq_of_dvd_shortRep_sub` (uniqueness of the residue), and `sum_exp_freqL1_ind_le`
  (at most one frequency in a residue class, of `|·|₁` at most that of any representative).
-/

set_option autoImplicit false

@[expose] public section

open Complex

namespace KineticRiesz.Impl.LaneA.ThClassAliasOp

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassAlias

/-- `e^{2πi x n / S}`. -/
noncomputable def e1 (S : ℕ) (x n : ℤ) : ℂ := Complex.exp (((2 * Real.pi * x * n / S : ℝ) : ℂ) * I)

theorem e1_mul (S : ℕ) (x n n' : ℤ) : e1 S x n * e1 S x n' = e1 S x (n + n') := by
  unfold e1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e1_comm (S : ℕ) (x n : ℤ) : e1 S x n = e1 S n x := by
  unfold e1
  congr 3
  ring

theorem e1_neg (S : ℕ) (x n : ℤ) : e1 S (-x) n = e1 S x (-n) := by
  unfold e1
  congr 3
  push_cast
  ring

theorem e1_add_mul (S : ℕ) (hS : 0 < S) (x n t : ℤ) : e1 S (x + S * t) n = e1 S x n := by
  unfold e1
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have : (((2 * Real.pi * ((x + S * t : ℤ) : ℝ) * n / S : ℝ) : ℂ) * I) =
      (((2 * Real.pi * x * n / S : ℝ) : ℂ) * I) + ((t * n : ℤ) : ℂ) * (2 * Real.pi * I) := by
    have e : (2 * Real.pi * ((x + S * t : ℤ) : ℝ) * n / S : ℝ) = 2 * Real.pi * x * n / S + 2 * Real.pi * (t * n) := by
      push_cast; field_simp
    rw [e]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The one-dimensional character sum. -/
theorem sum_e1 (S : ℕ) (hS : 0 < S) (n : ℤ) :
    ∑ a : Fin S, e1 S (a : ℕ) n = if (S : ℤ) ∣ n then (S : ℂ) else 0 := by
  rw [← sum_fourier_grid S hS n]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fourier_coe_apply]
  unfold e1
  congr 1
  push_cast
  ring

theorem shortRep_eq_add (S : ℕ) (k : Fin S) : ∃ t : ℤ, shortRep k = (k : ℕ) + S * t := by
  unfold shortRep
  split_ifs
  · exact ⟨0, by ring⟩
  · exact ⟨-1, by ring⟩

theorem e1_shortRep (S : ℕ) (hS : 0 < S) (k : Fin S) (n : ℤ) : e1 S (shortRep k) n = e1 S (k : ℕ) n := by
  obtain ⟨t, ht⟩ := shortRep_eq_add S k
  rw [ht, e1_add_mul S hS]

theorem two_mul_abs_shortRep_le (S : ℕ) (k : Fin S) : 2 * |shortRep k| ≤ (S : ℤ) := by
  have hk := k.isLt
  unfold shortRep
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h
  · rw [abs_of_neg (by omega)]; omega

/-- Minimality of the shortest representative in its residue class. -/
theorem abs_shortRep_le_of_dvd (S : ℕ) (k : Fin S) (p : ℤ) (h : (S : ℤ) ∣ p - shortRep k) :
    |shortRep k| ≤ |p| := by
  obtain ⟨t, ht⟩ := h
  have h2 := two_mul_abs_shortRep_le S k
  rcases eq_or_ne t 0 with rfl | ht0
  · have : p = shortRep k := by linarith
    rw [this]
  · have hp : p = shortRep k + S * t := by linarith
    have h1 : 1 ≤ |t| := Int.one_le_abs ht0
    have hS0 : (0 : ℤ) ≤ S := by positivity
    have h3 : (S : ℤ) ≤ |(S : ℤ) * t| := by
      rw [abs_mul, abs_of_nonneg hS0]; nlinarith
    have h4 : |(S : ℤ) * t| ≤ |p| + |shortRep k| := by
      have : (S : ℤ) * t = p - shortRep k := by linarith
      rw [this]; exact abs_sub _ _
    linarith

theorem eq_of_dvd_shortRep_sub (S : ℕ) (k k' : Fin S) (h : (S : ℤ) ∣ shortRep k - shortRep k') : k = k' := by
  obtain ⟨t, ht⟩ := shortRep_eq_add S k
  obtain ⟨t', ht'⟩ := shortRep_eq_add S k'
  rw [ht, ht'] at h
  have h' : (S : ℤ) ∣ (k : ℤ) - (k' : ℤ) := by
    have : (k : ℕ) + (S : ℤ) * t - ((k' : ℕ) + S * t') = ((k : ℤ) - (k' : ℤ)) + S * (t - t') := by ring
    rw [this] at h
    exact (dvd_add_left (dvd_mul_right _ _)).1 h
  have hk := k.isLt
  have hk' := k'.isLt
  ext
  have : ((k : ℕ) : ℤ) = ((k' : ℕ) : ℤ) :=
    Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; constructor <;> omega))
  exact_mod_cast this

variable {q : ℕ}

/-- The grid character `α ↦ e^{i p·θ(α)}`. -/
noncomputable def gchar {S : Fin q → ℕ} (p : Fin q → ℤ) (α : GridIdx S) : ℂ :=
  Complex.exp (I * ∑ l, (((p l : ℝ) * gridAngle α l : ℝ) : ℂ))

theorem gchar_eq_prod {S : Fin q → ℕ} (p : Fin q → ℤ) (α : GridIdx S) :
    gchar p α = ∏ l, e1 (S l) (p l) ((α l : ℕ) : ℤ) := by
  unfold gchar e1
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  congr 1
  simp only [gridAngle]
  push_cast
  ring

theorem gchar_add {S : Fin q → ℕ} (p p' : Fin q → ℤ) (α : GridIdx S) :
    gchar (p + p') α = gchar p α * gchar p' α := by
  unfold gchar
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add]
  push_cast
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem card_gridIdx (S : Fin q → ℕ) : Fintype.card (GridIdx S) = ∏ l, S l := by
  classical
  simp [GridIdx, Fintype.card_pi]

/-- Orthogonality of grid characters. -/
theorem sum_gchar {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (p : Fin q → ℤ) :
    ∑ α : GridIdx S, gchar p α = if ∀ l, (S l : ℤ) ∣ p l then (Fintype.card (GridIdx S) : ℂ) else 0 := by
  classical
  simp only [gchar_eq_prod]
  have : ∑ α : GridIdx S, ∏ l, e1 (S l) (p l) ((α l : ℕ) : ℤ) = ∏ l, ∑ a : Fin (S l), e1 (S l) (p l) ((a : ℕ) : ℤ) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [this]
  simp only [fun l => (show ∑ a : Fin (S l), e1 (S l) (p l) ((a : ℕ) : ℤ) =
    ∑ a : Fin (S l), e1 (S l) ((a : ℕ) : ℤ) (p l) from Finset.sum_congr rfl fun a _ => e1_comm _ _ _),
    fun l => sum_e1 (S l) (hS l) (p l)]
  split_ifs with h
  · rw [card_gridIdx]; push_cast
    exact Finset.prod_congr rfl fun l _ => by simp only [h l, ↓reduceIte]
  · simp only [not_forall] at h
    obtain ⟨l, hl⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp only [hl, ↓reduceIte])

/-- The shortest-representative frequency vector of `k`. -/
def kRep {S : Fin q → ℕ} (k : GridIdx S) : Fin q → ℤ := fun l => shortRep (k l)

theorem gridDFT_apply {d : ℕ} {S : Fin q → ℕ} (y : GridIdx S → Pos d) (k : GridIdx S) (c : Fin d) :
    (gridDFT y k).ofLp c = (Fintype.card (GridIdx S) : ℂ)⁻¹ * ∑ α, ((y α).ofLp c : ℂ) * gchar (-kRep k) α := by
  simp only [gridDFT, gchar, one_div]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 2
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Complex.ofReal_neg, Finset.sum_neg_distrib, mul_neg,
    Complex.ofReal_sum, kRep]

/-- Dual orthogonality: `∑_k e^{i k̃·(θ(α') - θ(β))} = M·1[α' = β]`. -/
theorem sum_gchar_dual {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (α' β : GridIdx S) :
    ∑ k : GridIdx S, gchar (kRep k) α' * gchar (-kRep k) β =
      if α' = β then (Fintype.card (GridIdx S) : ℂ) else 0 := by
  classical
  have hterm : ∀ k : GridIdx S, gchar (kRep k) α' * gchar (-kRep k) β =
      ∏ l, e1 (S l) ((k l : ℕ) : ℤ) (((α' l : ℕ) : ℤ) - ((β l : ℕ) : ℤ)) := by
    intro k
    rw [gchar_eq_prod, gchar_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [Pi.neg_apply, kRep]
    rw [e1_neg, e1_mul, ← sub_eq_add_neg, e1_shortRep (S l) (hS l)]
  simp only [hterm]
  have hps : ∑ k : GridIdx S, ∏ l, e1 (S l) ((k l : ℕ) : ℤ) (((α' l : ℕ) : ℤ) - ((β l : ℕ) : ℤ)) =
      ∏ l, ∑ a : Fin (S l), e1 (S l) ((a : ℕ) : ℤ) (((α' l : ℕ) : ℤ) - ((β l : ℕ) : ℤ)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hps]
  simp only [fun l => sum_e1 (S l) (hS l) (((α' l : ℕ) : ℤ) - ((β l : ℕ) : ℤ))]
  have hiff : ∀ l, (S l : ℤ) ∣ ((α' l : ℕ) : ℤ) - ((β l : ℕ) : ℤ) ↔ α' l = β l := by
    intro l
    constructor
    · intro h
      have h1 := (α' l).isLt
      have h2 := (β l).isLt
      ext
      have : ((α' l : ℕ) : ℤ) = ((β l : ℕ) : ℤ) :=
        Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega))
      exact_mod_cast this
    · intro h; rw [h, sub_self]; exact dvd_zero _
  simp only [hiff]
  split_ifs with h
  · subst h
    rw [card_gridIdx]; push_cast
    exact Finset.prod_congr rfl fun l _ => by simp only [↓reduceIte]
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp only [hl, ↓reduceIte])

/-- Inversion on the grid. -/
theorem gridDFT_inv {d : ℕ} {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (y : GridIdx S → Pos d) (α' : GridIdx S)
    (c : Fin d) :
    (((y α').ofLp c : ℝ) : ℂ) = ∑ k, (gridDFT y k).ofLp c * gchar (kRep k) α' := by
  have hM : (Fintype.card (GridIdx S) : ℂ) ≠ 0 := by
    rw [card_gridIdx]; push_cast
    exact Finset.prod_ne_zero_iff.2 fun l _ => by exact_mod_cast (hS l).ne'
  simp only [gridDFT_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ β : GridIdx S, ∑ k : GridIdx S, (Fintype.card (GridIdx S) : ℂ)⁻¹ * (((y β).ofLp c : ℂ) *
      gchar (-kRep k) β) * gchar (kRep k) α' =
      (Fintype.card (GridIdx S) : ℂ)⁻¹ * ((y β).ofLp c : ℂ) *
        ∑ k : GridIdx S, gchar (kRep k) α' * gchar (-kRep k) β := by
    intro β
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [this, sum_gchar_dual hS]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp

/-- At most one frequency lies in a residue class, and its `|·|₁` is at most that of any representative. -/
theorem sum_exp_freqL1_ind_le {S : Fin q → ℕ} (x p : Fin q → ℤ) (hp : ∀ l, (S l : ℤ) ∣ p l - x l)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ k : GridIdx S, (if ∀ l, (S l : ℤ) ∣ x l - kRep k l then Real.exp (ρ * freqL1 k) else 0) ≤
      Real.exp (ρ * ∑ l, ((p l).natAbs : ℝ)) := by
  classical
  rw [← Finset.sum_filter]
  set T := Finset.univ.filter fun k : GridIdx S => ∀ l, (S l : ℤ) ∣ x l - kRep k l with hT
  have hcard : T.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    funext l
    refine eq_of_dvd_shortRep_sub (S l) (a l) (b l) ?_
    have := dvd_sub (hb l) (ha l)
    simpa [kRep] using this
  have hle : ∀ k ∈ T, Real.exp (ρ * freqL1 k) ≤ Real.exp (ρ * ∑ l, ((p l).natAbs : ℝ)) := by
    intro k hk
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hρ)
    unfold freqL1
    push_cast
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : (S l : ℤ) ∣ p l - shortRep (k l) := by
      have := dvd_add (hp l) (hk l)
      simpa [kRep] using this
    have := abs_shortRep_le_of_dvd (S l) (k l) (p l) h1
    rw [Nat.cast_natAbs, Nat.cast_natAbs]
    exact_mod_cast this
  refine (Finset.sum_le_card_nsmul T _ _ hle).trans ?_
  rw [nsmul_eq_mul]
  have : (T.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  nlinarith [Real.exp_pos (ρ * ∑ l, ((p l).natAbs : ℝ))]

end KineticRiesz.Impl.LaneA.ThClassAliasOp
