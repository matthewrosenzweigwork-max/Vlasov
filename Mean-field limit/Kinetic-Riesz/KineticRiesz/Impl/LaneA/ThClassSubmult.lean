module

public import KineticRiesz.Impl.LaneA.ThClassGridChar

/-!
# th:class TC-18b/c layer 1 (author A): the analytic grid norm is submultiplicative

Source l.4624-4630: `|u|_{ρ,j} = ∑_k e^{ρ|k|₁}(1+|k|₁)^j |û(k)|`; "these norms are submultiplicative for scalar
functions, since reduction of a frequency to a shortest representative decreases its length".

- `sDFT`, `snorm`: scalar DFT and `|·|_{ρ,0}` for `ℂ`-valued grid functions; `anorm ρ j`: the vector norm of the
  interface (TC-18b/c), on the frozen `gridDFT`.
- `snorm_le_repr`, `anorm0_le_repr`: a function written as a combination of characters `∑ c_i e^{i p_i·θ}` has
  norm `≤ ∑ |c_i| e^{ρ|p_i|₁}`.
- `snorm_mul_le` (submultiplicativity), `snorm_prod_le`, `snorm_prod_sub_le` (telescoping),
  `anorm_smul_le` (scalar times vector), `snorm_coord_le`, `norm_le_anorm` (sup ≤ norm),
  `anorm_multilinear_le`, `anorm_multilinear_sub_le` (pointwise multilinear maps on `Pos d`).
-/

set_option autoImplicit false

@[expose] public section

open Finset Complex

namespace KineticRiesz.Impl.LaneA.ThClassSubmult

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassAliasOp

variable {d q : ℕ}

/-! ### 1. Frequencies -/

/-- `|p|₁` of an integer frequency vector. -/
def l1 (p : Fin q → ℤ) : ℝ := ∑ l, ((p l).natAbs : ℝ)

theorem l1_nonneg (p : Fin q → ℤ) : 0 ≤ l1 p := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem l1_add_le (p p' : Fin q → ℤ) : l1 (p + p') ≤ l1 p + l1 p' := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [Pi.add_apply]
  exact_mod_cast Int.natAbs_add_le (p l) (p' l)

theorem l1_kRep {S : Fin q → ℕ} (k : GridIdx S) : l1 (kRep k) = (freqL1 k : ℝ) := by
  simp [l1, kRep, freqL1]

theorem l1_zero : l1 (0 : Fin q → ℤ) = 0 := by simp [l1]

theorem gchar_zero {S : Fin q → ℕ} (α : GridIdx S) : gchar (0 : Fin q → ℤ) α = 1 := by
  simp [gchar]

theorem norm_gchar_eq_one {S : Fin q → ℕ} (p : Fin q → ℤ) (α : GridIdx S) : ‖gchar p α‖ = 1 := by
  unfold gchar
  rw [← Complex.ofReal_sum, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem card_ne_zero {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) : (Fintype.card (GridIdx S) : ℂ) ≠ 0 := by
  rw [card_gridIdx]; push_cast
  exact Finset.prod_ne_zero_iff.2 fun l _ => by exact_mod_cast (hS l).ne'

/-! ### 2. Scalar DFT and norms -/

/-- Scalar DFT for the normalized counting measure (same normalization as the frozen `gridDFT`). -/
noncomputable def sDFT {S : Fin q → ℕ} (f : GridIdx S → ℂ) (k : GridIdx S) : ℂ :=
  (Fintype.card (GridIdx S) : ℂ)⁻¹ * ∑ α, f α * gchar (-kRep k) α

/-- `|f|_{ρ,0}` for a scalar grid function. -/
noncomputable def snorm {S : Fin q → ℕ} (ρ : ℝ) (f : GridIdx S → ℂ) : ℝ :=
  ∑ k, Real.exp (ρ * freqL1 k) * ‖sDFT f k‖

/-- `|v|_{ρ,j}` for a vector grid function (the `anorm` of the TC-18b/c interface). -/
noncomputable def anorm {S : Fin q → ℕ} (ρ : ℝ) (j : ℕ) (v : GridIdx S → Pos d) : ℝ :=
  ∑ k, Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ j * ‖gridDFT v k‖

theorem snorm_nonneg {S : Fin q → ℕ} (ρ : ℝ) (f : GridIdx S → ℂ) : 0 ≤ snorm ρ f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem anorm_nonneg {S : Fin q → ℕ} (ρ : ℝ) (j : ℕ) (v : GridIdx S → Pos d) : 0 ≤ anorm ρ j v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (norm_nonneg _)

theorem anorm_mono {S : Fin q → ℕ} (ρ : ℝ) {j j' : ℕ} (h : j ≤ j') (v : GridIdx S → Pos d) :
    anorm ρ j v ≤ anorm ρ j' v := by
  refine Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (norm_nonneg _)
  exact pow_le_pow_right₀ (by have : (0 : ℝ) ≤ freqL1 k := Nat.cast_nonneg _; linarith) h

theorem sDFT_coord {S : Fin q → ℕ} (y : GridIdx S → Pos d) (c : Fin d) (k : GridIdx S) :
    sDFT (fun α => (((y α).ofLp c : ℝ) : ℂ)) k = (gridDFT y k).ofLp c := by
  rw [gridDFT_apply]; rfl

/-- Averages of characters. -/
theorem avg_gchar_mul {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (p : Fin q → ℤ) (k : GridIdx S) :
    (Fintype.card (GridIdx S) : ℂ)⁻¹ * ∑ α : GridIdx S, gchar p α * gchar (-kRep k) α =
      if ∀ l, (S l : ℤ) ∣ p l - kRep k l then 1 else 0 := by
  simp only [← gchar_add]
  rw [sum_gchar hS]
  have he : (∀ l, (S l : ℤ) ∣ (p + -kRep k) l) ↔ ∀ l, (S l : ℤ) ∣ p l - kRep k l := by
    simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ (card_ne_zero hS)
  · exact absurd (he.1 h1) h2
  · exact absurd (he.2 h2) h1
  · rw [mul_zero]

/-- DFT of a combination of characters. -/
theorem sDFT_repr {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (p : ι → Fin q → ℤ) (f : GridIdx S → ℂ) (hf : ∀ α, f α = ∑ i, c i * gchar (p i) α) (k : GridIdx S) :
    sDFT f k = ∑ i, if ∀ l, (S l : ℤ) ∣ p i l - kRep k l then c i else 0 := by
  unfold sDFT
  simp only [hf, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := avg_gchar_mul hS (p i) k
  calc ∑ α, (Fintype.card (GridIdx S) : ℂ)⁻¹ * (c i * gchar (p i) α * gchar (-kRep k) α)
      = c i * ((Fintype.card (GridIdx S) : ℂ)⁻¹ * ∑ α, gchar (p i) α * gchar (-kRep k) α) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = _ := by rw [h]; split_ifs <;> simp

theorem sum_ind_exp_le {S : Fin q → ℕ} (p : Fin q → ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ k : GridIdx S, (if ∀ l, (S l : ℤ) ∣ p l - kRep k l then Real.exp (ρ * freqL1 k) else 0) ≤
      Real.exp (ρ * l1 p) :=
  sum_exp_freqL1_ind_le p p (fun l => by simp) hρ

/-- Norm of a combination of characters (scalar). -/
theorem snorm_le_repr {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (p : ι → Fin q → ℤ) (f : GridIdx S → ℂ) (hf : ∀ α, f α = ∑ i, c i * gchar (p i) α) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : snorm ρ f ≤ ∑ i, ‖c i‖ * Real.exp (ρ * l1 (p i)) := by
  unfold snorm
  simp only [sDFT_repr hS c p f hf]
  calc ∑ k, Real.exp (ρ * freqL1 k) * ‖∑ i, (if ∀ l, (S l : ℤ) ∣ p i l - kRep k l then c i else 0)‖
      ≤ ∑ k, ∑ i, ‖c i‖ * (if ∀ l, (S l : ℤ) ∣ p i l - kRep k l then Real.exp (ρ * freqL1 k) else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs <;> simp [mul_comm]
    _ = ∑ i, ‖c i‖ * ∑ k, (if ∀ l, (S l : ℤ) ∣ p i l - kRep k l then Real.exp (ρ * freqL1 k) else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (sum_ind_exp_le (p i) hρ) (norm_nonneg _)

/-- DFT of a combination of characters (vector). -/
theorem gridDFT_repr {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ι : Type*} [Fintype ι]
    (w : ι → EuclideanSpace ℂ (Fin d)) (p : ι → Fin q → ℤ) (y : GridIdx S → Pos d)
    (hy : ∀ α c, (((y α).ofLp c : ℝ) : ℂ) = ∑ i, (w i).ofLp c * gchar (p i) α) (k : GridIdx S) :
    gridDFT y k = ∑ i, if ∀ l, (S l : ℤ) ∣ p i l - kRep k l then w i else 0 := by
  refine PiLp.ext fun c => ?_
  rw [← sDFT_coord, sDFT_repr hS (fun i => (w i).ofLp c) p _ (fun α => hy α c)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Norm of a combination of characters (vector). -/
theorem anorm0_le_repr {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ι : Type*} [Fintype ι]
    (w : ι → EuclideanSpace ℂ (Fin d)) (p : ι → Fin q → ℤ) (y : GridIdx S → Pos d)
    (hy : ∀ α c, (((y α).ofLp c : ℝ) : ℂ) = ∑ i, (w i).ofLp c * gchar (p i) α) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    anorm ρ 0 y ≤ ∑ i, ‖w i‖ * Real.exp (ρ * l1 (p i)) := by
  unfold anorm
  simp only [gridDFT_repr hS w p y hy, pow_zero, mul_one]
  calc ∑ k, Real.exp (ρ * freqL1 k) * ‖∑ i, (if ∀ l, (S l : ℤ) ∣ p i l - kRep k l then w i else 0)‖
      ≤ ∑ k, ∑ i, ‖w i‖ * (if ∀ l, (S l : ℤ) ∣ p i l - kRep k l then Real.exp (ρ * freqL1 k) else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs <;> simp [mul_comm]
    _ = ∑ i, ‖w i‖ * ∑ k, (if ∀ l, (S l : ℤ) ∣ p i l - kRep k l then Real.exp (ρ * freqL1 k) else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (sum_ind_exp_le (p i) hρ) (norm_nonneg _)

/-- Inversion of the scalar DFT. -/
theorem sDFT_inv {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (f : GridIdx S → ℂ) (α' : GridIdx S) :
    f α' = ∑ k, sDFT f k * gchar (kRep k) α' := by
  simp only [sDFT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ β : GridIdx S, ∑ k : GridIdx S, (Fintype.card (GridIdx S) : ℂ)⁻¹ * (f β * gchar (-kRep k) β) *
      gchar (kRep k) α' =
      (Fintype.card (GridIdx S) : ℂ)⁻¹ * f β * ∑ k : GridIdx S, gchar (kRep k) α' * gchar (-kRep k) β := by
    intro β
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [this, sum_gchar_dual hS]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp
  rw [mul_div_assoc, div_self (card_ne_zero hS), mul_one]

/-! ### 3. Linearity -/

theorem sDFT_add {S : Fin q → ℕ} (f g : GridIdx S → ℂ) (k : GridIdx S) :
    sDFT (fun α => f α + g α) k = sDFT f k + sDFT g k := by
  simp only [sDFT, add_mul, Finset.sum_add_distrib, mul_add]

theorem sDFT_sub {S : Fin q → ℕ} (f g : GridIdx S → ℂ) (k : GridIdx S) :
    sDFT (fun α => f α - g α) k = sDFT f k - sDFT g k := by
  simp only [sDFT, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem snorm_add_le {S : Fin q → ℕ} (ρ : ℝ) (f g : GridIdx S → ℂ) :
    snorm ρ (fun α => f α + g α) ≤ snorm ρ f + snorm ρ g := by
  unfold snorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [sDFT_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le

theorem gDFT_add {S : Fin q → ℕ} (v w : GridIdx S → Pos d) (k : GridIdx S) :
    gridDFT (fun α => v α + w α) k = gridDFT v k + gridDFT w k := by
  refine PiLp.ext fun c => ?_
  simp only [PiLp.add_apply, gridDFT_apply, PiLp.add_apply, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib, mul_add]

theorem gDFT_sub {S : Fin q → ℕ} (v w : GridIdx S → Pos d) (k : GridIdx S) :
    gridDFT (fun α => v α - w α) k = gridDFT v k - gridDFT w k := by
  refine PiLp.ext fun c => ?_
  simp only [PiLp.sub_apply, gridDFT_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem gDFT_smul {S : Fin q → ℕ} (a : ℝ) (v : GridIdx S → Pos d) (k : GridIdx S) :
    gridDFT (fun α => a • v α) k = (a : ℂ) • gridDFT v k := by
  refine PiLp.ext fun c => ?_
  simp only [PiLp.smul_apply, gridDFT_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

theorem gDFT_zero {S : Fin q → ℕ} (k : GridIdx S) : gridDFT (fun _ : GridIdx S => (0 : Pos d)) k = 0 := by
  refine PiLp.ext fun c => ?_
  simp [gridDFT_apply]

theorem gDFT_sum {S : Fin q → ℕ} {ι : Type*} (s : Finset ι) (v : ι → GridIdx S → Pos d) (k : GridIdx S) :
    gridDFT (fun α => ∑ i ∈ s, v i α) k = ∑ i ∈ s, gridDFT (v i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gDFT_zero k
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [gDFT_add (v a) (fun α => ∑ i ∈ s, v i α), ih]

theorem anorm_add_le {S : Fin q → ℕ} (ρ : ℝ) (j : ℕ) (v w : GridIdx S → Pos d) :
    anorm ρ j (fun α => v α + w α) ≤ anorm ρ j v + anorm ρ j w := by
  unfold anorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [gDFT_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg (Real.exp_pos _).le (by positivity))

theorem anorm_sub_le {S : Fin q → ℕ} (ρ : ℝ) (j : ℕ) (v w : GridIdx S → Pos d) :
    anorm ρ j (fun α => v α - w α) ≤ anorm ρ j v + anorm ρ j w := by
  unfold anorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [gDFT_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg (Real.exp_pos _).le (by positivity))

theorem anorm_smul {S : Fin q → ℕ} (ρ : ℝ) (j : ℕ) (a : ℝ) (v : GridIdx S → Pos d) :
    anorm ρ j (fun α => a • v α) = |a| * anorm ρ j v := by
  unfold anorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gDFT_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem anorm_sum_le {S : Fin q → ℕ} (ρ : ℝ) (j : ℕ) {ι : Type*} (s : Finset ι)
    (v : ι → GridIdx S → Pos d) :
    anorm ρ j (fun α => ∑ i ∈ s, v i α) ≤ ∑ i ∈ s, anorm ρ j (v i) := by
  unfold anorm
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [gDFT_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (Real.exp_pos _).le (by positivity))

/-! ### 4. Submultiplicativity -/

theorem l1_kRep_add_le {S : Fin q → ℕ} (k₁ k₂ : GridIdx S) :
    l1 (kRep k₁ + kRep k₂) ≤ (freqL1 k₁ : ℝ) + freqL1 k₂ := by
  rw [← l1_kRep, ← l1_kRep]; exact l1_add_le _ _

theorem exp_l1_le {S : Fin q → ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (k₁ k₂ : GridIdx S) :
    Real.exp (ρ * l1 (kRep k₁ + kRep k₂)) ≤ Real.exp (ρ * freqL1 k₁) * Real.exp (ρ * freqL1 k₂) := by
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (l1_kRep_add_le k₁ k₂) hρ)

/-- Product expansion of two Fourier series. -/
theorem prod_repr {S : Fin q → ℕ} (a b : GridIdx S → ℂ) (α : GridIdx S) :
    (∑ k, a k * gchar (kRep k) α) * (∑ k, b k * gchar (kRep k) α) =
      ∑ kk : GridIdx S × GridIdx S, (a kk.1 * b kk.2) * gchar (kRep kk.1 + kRep kk.2) α := by
  rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [gchar_add]; ring

theorem sum_prod_le {S : Fin q → ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : GridIdx S → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) :
    ∑ kk : GridIdx S × GridIdx S, a kk.1 * b kk.2 * Real.exp (ρ * l1 (kRep kk.1 + kRep kk.2)) ≤
      (∑ k, Real.exp (ρ * freqL1 k) * a k) * (∑ k, Real.exp (ρ * freqL1 k) * b k) := by
  rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => ?_
  have := exp_l1_le hρ k₁ k₂
  have h0 : 0 ≤ a k₁ * b k₂ := mul_nonneg (ha k₁) (hb k₂)
  calc a k₁ * b k₂ * Real.exp (ρ * l1 (kRep k₁ + kRep k₂))
      ≤ a k₁ * b k₂ * (Real.exp (ρ * freqL1 k₁) * Real.exp (ρ * freqL1 k₂)) :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- Submultiplicativity (source l.4629-4630). -/
theorem snorm_mul_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : GridIdx S → ℂ) :
    snorm ρ (fun α => f α * g α) ≤ snorm ρ f * snorm ρ g := by
  have hrep : ∀ α, f α * g α = ∑ kk : GridIdx S × GridIdx S,
      (sDFT f kk.1 * sDFT g kk.2) * gchar (kRep kk.1 + kRep kk.2) α := by
    intro α
    conv_lhs => rw [sDFT_inv hS f α, sDFT_inv hS g α]
    exact prod_repr _ _ α
  refine (snorm_le_repr hS _ _ _ hrep hρ).trans ?_
  simp only [norm_mul]
  exact sum_prod_le hρ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem snorm_one_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    snorm ρ (fun _ : GridIdx S => (1 : ℂ)) ≤ 1 := by
  have h := snorm_le_repr hS (ι := Unit) (fun _ => 1) (fun _ => 0) (fun _ : GridIdx S => (1 : ℂ))
    (fun α => by simp [gchar_zero]) hρ
  simpa [l1_zero] using h

theorem snorm_prod_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) {ι : Type*}
    (T : Finset ι) (f : ι → GridIdx S → ℂ) :
    snorm ρ (fun α => ∏ t ∈ T, f t α) ≤ ∏ t ∈ T, snorm ρ (f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using snorm_one_le hS hρ
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (snorm_mul_le hS hρ (f a) (fun α => ∏ t ∈ T, f t α)).trans
      (mul_le_mul_of_nonneg_left ih (snorm_nonneg _ _))

/-- Telescoping: `|∏ f_t - ∏ g_t| ≤ j M^{j-1} D`. -/
theorem snorm_prod_sub_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) {ι : Type*}
    (T : Finset ι) (f g : ι → GridIdx S → ℂ) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ t ∈ T, snorm ρ (f t) ≤ M) (hg : ∀ t ∈ T, snorm ρ (g t) ≤ M)
    (hfg : ∀ t ∈ T, snorm ρ (fun α => f t α - g t α) ≤ D) :
    snorm ρ (fun α => ∏ t ∈ T, f t α - ∏ t ∈ T, g t α) ≤ T.card * M ^ (T.card - 1) * D := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [snorm, sDFT]
  | insert a T ha ih =>
    have hf' : ∀ t ∈ T, snorm ρ (f t) ≤ M := fun t ht => hf t (Finset.mem_insert_of_mem ht)
    have hg' : ∀ t ∈ T, snorm ρ (g t) ≤ M := fun t ht => hg t (Finset.mem_insert_of_mem ht)
    have hfg' : ∀ t ∈ T, snorm ρ (fun α => f t α - g t α) ≤ D :=
      fun t ht => hfg t (Finset.mem_insert_of_mem ht)
    have ih := ih hf' hg' hfg'
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : (fun α => f a α * ∏ t ∈ T, f t α - g a α * ∏ t ∈ T, g t α) =
        fun α => f a α * (∏ t ∈ T, f t α - ∏ t ∈ T, g t α) + (f a α - g a α) * ∏ t ∈ T, g t α := by
      funext α; ring
    rw [hsplit]
    have h1 := snorm_mul_le hS hρ (f a) (fun α => ∏ t ∈ T, f t α - ∏ t ∈ T, g t α)
    have h2 := snorm_mul_le hS hρ (fun α => f a α - g a α) (fun α => ∏ t ∈ T, g t α)
    have h3 : snorm ρ (fun α => ∏ t ∈ T, g t α) ≤ M ^ T.card :=
      ((snorm_prod_le hS hρ T g).trans (Finset.prod_le_prod₀ (fun _ _ => snorm_nonneg _ _) hg')).trans
        (le_of_eq (Finset.prod_const M))
    have hfa := hf a (Finset.mem_insert_self a T)
    have hfga := hfg a (Finset.mem_insert_self a T)
    have hA : snorm ρ (fun α => f a α * (∏ t ∈ T, f t α - ∏ t ∈ T, g t α)) ≤
        M * (T.card * M ^ (T.card - 1) * D) :=
      h1.trans (mul_le_mul hfa ih (snorm_nonneg _ _) hM)
    have hB : snorm ρ (fun α => (f a α - g a α) * ∏ t ∈ T, g t α) ≤ D * M ^ T.card :=
      h2.trans (mul_le_mul hfga h3 (snorm_nonneg _ _) hD)
    refine (snorm_add_le ρ _ _).trans ((add_le_add hA hB).trans (le_of_eq ?_))
    rcases Nat.eq_zero_or_pos T.card with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by omega⟩
      rw [hn]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-! ### 5. Vectors -/

/-- Complexification of a real vector. -/
noncomputable def cV (v : Pos d) : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun c => ((v.ofLp c : ℝ) : ℂ))

theorem norm_cV (v : Pos d) : ‖cV v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [cV, Complex.norm_real]

theorem snorm_coord_le {S : Fin q → ℕ} (ρ : ℝ) (y : GridIdx S → Pos d) (c : Fin d) :
    snorm ρ (fun α => (((y α).ofLp c : ℝ) : ℂ)) ≤ anorm ρ 0 y := by
  unfold snorm anorm
  refine Finset.sum_le_sum fun k _ => ?_
  rw [sDFT_coord, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (gridDFT y k) c) (Real.exp_pos _).le

/-- Scalar times vector. -/
theorem anorm_smul_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : GridIdx S → ℝ)
    (y : GridIdx S → Pos d) :
    anorm ρ 0 (fun α => f α • y α) ≤ snorm ρ (fun α => (f α : ℂ)) * anorm ρ 0 y := by
  have hrep : ∀ α c, ((((f α • y α : Pos d)).ofLp c : ℝ) : ℂ) = ∑ kk : GridIdx S × GridIdx S,
      (sDFT (fun α => (f α : ℂ)) kk.1 • gridDFT y kk.2).ofLp c * gchar (kRep kk.1 + kRep kk.2) α := by
    intro α c
    have e1 : ((((f α • y α : Pos d)).ofLp c : ℝ) : ℂ) = (f α : ℂ) * (((y α).ofLp c : ℝ) : ℂ) := by
      simp [PiLp.smul_apply]
    rw [e1, sDFT_inv hS (fun α => (f α : ℂ)) α, gridDFT_inv hS y α c, prod_repr]
    refine Finset.sum_congr rfl fun kk _ => ?_
    simp [PiLp.smul_apply]
  refine (anorm0_le_repr hS _ _ _ hrep hρ).trans ?_
  have h := sum_prod_le hρ (fun k => ‖sDFT (fun α => (f α : ℂ)) k‖) (fun k => ‖gridDFT y k‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  simp only [norm_smul]
  refine h.trans (le_of_eq ?_)
  simp [snorm, anorm]

/-- Scalar function times a fixed vector. -/
theorem anorm_smul_const_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : GridIdx S → ℝ) (v : Pos d) :
    anorm ρ 0 (fun α => f α • v) ≤ snorm ρ (fun α => (f α : ℂ)) * ‖v‖ := by
  have hrep : ∀ α c, ((((f α • v : Pos d)).ofLp c : ℝ) : ℂ) = ∑ k : GridIdx S,
      (sDFT (fun α => (f α : ℂ)) k • cV v).ofLp c * gchar (kRep k) α := by
    intro α c
    have e1 : ((((f α • v : Pos d)).ofLp c : ℝ) : ℂ) = (f α : ℂ) * ((v.ofLp c : ℝ) : ℂ) := by
      simp [PiLp.smul_apply]
    rw [e1, sDFT_inv hS (fun α => (f α : ℂ)) α, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, cV]
    ring
  refine (anorm0_le_repr hS _ _ _ hrep hρ).trans ?_
  unfold snorm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, norm_cV, l1_kRep]
  exact le_of_eq (by ring)

theorem norm_eq_norm_cV_sum {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (y : GridIdx S → Pos d) (α : GridIdx S) :
    cV (y α) = ∑ k, gchar (kRep k) α • gridDFT y k := by
  refine PiLp.ext fun c => ?_
  simp only [cV, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [gridDFT_inv hS y α c]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The sup norm is at most the analytic norm. -/
theorem norm_le_anorm {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) (y : GridIdx S → Pos d)
    (α : GridIdx S) : ‖y α‖ ≤ anorm ρ 0 y := by
  rw [← norm_cV, norm_eq_norm_cV_sum hS]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, norm_gchar_eq_one, one_mul, pow_zero, mul_one]
  have : 1 ≤ Real.exp (ρ * freqL1 k) := Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg _))
  nlinarith [norm_nonneg (gridDFT y k)]

/-- The sup norm is at most the analytic norm (scalar). -/
theorem norm_le_snorm {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : GridIdx S → ℂ)
    (α : GridIdx S) : ‖f α‖ ≤ snorm ρ f := by
  rw [sDFT_inv hS f α]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_gchar_eq_one, mul_one]
  have : 1 ≤ Real.exp (ρ * freqL1 k) := Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg _))
  nlinarith [norm_nonneg (sDFT f k)]

/-! ### 6. Pointwise multilinear maps -/

/-- The standard basis vector. -/
noncomputable def eb (c : Fin d) : Pos d := EuclideanSpace.single c (1 : ℝ)

theorem sum_coord_eb (v : Pos d) : v = ∑ c, v.ofLp c • eb c := by
  refine PiLp.ext fun c' => ?_
  simp [eb, Pi.single_apply]

theorem norm_eb (c : Fin d) : ‖eb c‖ = 1 := by simp [eb]

theorem multilinear_expand {j : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d) (Pos d))
    (v : Pos d) : L (fun _ => v) = ∑ σ : Fin j → Fin d, (∏ t, v.ofLp (σ t)) • L (fun t => eb (σ t)) := by
  classical
  conv_lhs => rw [show (fun _ : Fin j => v) = fun _ => ∑ c, v.ofLp c • eb c from funext fun _ => sum_coord_eb v]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact ContinuousMultilinearMap.map_smul_univ L _ _

theorem norm_L_eb_le {j : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d) (Pos d))
    (σ : Fin j → Fin d) : ‖L (fun t => eb (σ t))‖ ≤ ‖L‖ := by
  refine (L.le_opNorm _).trans (le_of_eq ?_)
  simp [norm_eb]

theorem snorm_prod_coord_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) {j : ℕ}
    (u : GridIdx S → Pos d) (σ : Fin j → Fin d) :
    snorm ρ (fun α => ((∏ t, (u α).ofLp (σ t) : ℝ) : ℂ)) ≤ anorm ρ 0 u ^ j := by
  have h := snorm_prod_le hS hρ Finset.univ (fun t α => (((u α).ofLp (σ t) : ℝ) : ℂ))
  simp only [← Complex.ofReal_prod] at h
  refine h.trans ?_
  calc ∏ t : Fin j, snorm ρ (fun α => (((u α).ofLp (σ t) : ℝ) : ℂ)) ≤ ∏ _t : Fin j, anorm ρ 0 u :=
        Finset.prod_le_prod₀ (fun _ _ => snorm_nonneg _ _) fun t _ => snorm_coord_le ρ u (σ t)
    _ = _ := by simp

/-- `|L(u,…,u)|_{ρ,0} ≤ d^j ‖L‖ |u|_{ρ,0}^j`. -/
theorem anorm_multilinear_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d) (Pos d)) (u : GridIdx S → Pos d) :
    anorm ρ 0 (fun α => L (fun _ => u α)) ≤ (d : ℝ) ^ j * ‖L‖ * anorm ρ 0 u ^ j := by
  simp only [multilinear_expand L]
  refine (anorm_sum_le ρ 0 Finset.univ _).trans ?_
  calc ∑ σ : Fin j → Fin d, anorm ρ 0 (fun α => (∏ t, (u α).ofLp (σ t)) • L (fun t => eb (σ t)))
      ≤ ∑ _σ : Fin j → Fin d, anorm ρ 0 u ^ j * ‖L‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        refine (anorm_smul_const_le hS hρ _ _).trans ?_
        exact mul_le_mul (snorm_prod_coord_le hS hρ u σ) (norm_L_eb_le L σ) (norm_nonneg _)
          (pow_nonneg (anorm_nonneg _ _ _) _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

/-- `|L(u,…,u) - L(u',…,u')|_{ρ,0} ≤ d^j ‖L‖ j M^{j-1} |u - u'|_{ρ,0}`. -/
theorem anorm_multilinear_sub_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d) (Pos d)) (u u' : GridIdx S → Pos d)
    {M : ℝ} (hu : anorm ρ 0 u ≤ M) (hu' : anorm ρ 0 u' ≤ M) :
    anorm ρ 0 (fun α => L (fun _ => u α) - L (fun _ => u' α)) ≤
      (d : ℝ) ^ j * ‖L‖ * (j * M ^ (j - 1) * anorm ρ 0 (fun α => u α - u' α)) := by
  have hM : 0 ≤ M := (anorm_nonneg _ _ _).trans hu
  simp only [multilinear_expand L, ← Finset.sum_sub_distrib, ← sub_smul]
  refine (anorm_sum_le ρ 0 Finset.univ _).trans ?_
  calc ∑ σ : Fin j → Fin d, anorm ρ 0 (fun α =>
        ((∏ t, (u α).ofLp (σ t)) - ∏ t, (u' α).ofLp (σ t)) • L (fun t => eb (σ t)))
      ≤ ∑ _σ : Fin j → Fin d, (j * M ^ (j - 1) * anorm ρ 0 (fun α => u α - u' α)) * ‖L‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        refine (anorm_smul_const_le hS hρ _ _).trans ?_
        refine mul_le_mul ?_ (norm_L_eb_le L σ) (norm_nonneg _) (by positivity [anorm_nonneg ρ 0 (fun α => u α - u' α)])
        have h := snorm_prod_sub_le hS hρ Finset.univ (fun t α => (((u α).ofLp (σ t) : ℝ) : ℂ))
          (fun t α => (((u' α).ofLp (σ t) : ℝ) : ℂ)) hM (anorm_nonneg ρ 0 (fun α => u α - u' α))
          (fun t _ => (snorm_coord_le ρ u (σ t)).trans hu) (fun t _ => (snorm_coord_le ρ u' (σ t)).trans hu')
          (fun t _ => by
            have := snorm_coord_le ρ (fun α => u α - u' α) (σ t)
            simpa [PiLp.sub_apply] using this)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        convert h using 2
        funext α
        push_cast; rfl
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

end KineticRiesz.Impl.LaneA.ThClassSubmult
