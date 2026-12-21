module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Gaussian positivity for finite configurations. The proof uses finite
Gram powers and the scalar exponential limit, not Fourier inversion. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Radial
open Filter Topology
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {d : ℕ}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def quad (c : ι → ℝ) (A : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * A i j

theorem quad_add (c : ι → ℝ) (A B : ι → ι → ℝ) :
    quad c (fun i j => A i j + B i j) = quad c A + quad c B := by
  simp only [quad, mul_add, Finset.sum_add_distrib]

theorem quad_smul (c : ι → ℝ) (a : ℝ) (A : ι → ι → ℝ) :
    quad c (fun i j => a * A i j) = a * quad c A := by
  unfold quad
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quad_one (c : ι → ℝ) : quad c (fun _ _ => 1) = (∑ i, c i) ^ 2 := by
  simp only [quad,mul_one,pow_two,Finset.sum_mul_sum]

theorem quad_congr (c : ι → ℝ) {A B : ι → ι → ℝ} (h : ∀ i j, A i j = B i j) :
    quad c A = quad c B := by rw [show A = B from funext fun i => funext (h i)]

theorem quad_limit {α : Type*} {l : Filter α} [NeBot l]
    (c : ι → ℝ) {K : α → ι → ι → ℝ} {A : ι → ι → ℝ}
    (h : ∀ i j, Tendsto (fun u => K u i j) l (𝓝 (A i j)))
    (hp : ∀ᶠ u in l, 0 ≤ quad c (K u)) : 0 ≤ quad c A := by
  have ht : Tendsto (fun u => quad c (K u)) l (𝓝 (quad c A)) := by
    unfold quad
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (h i j).const_mul _
  exact ge_of_tendsto ht hp

theorem dot_real (x y : Space d) : ⟪x,y⟫ = ∑ l, x l * y l := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,mul_comm]

theorem quad_gram (x : ι → Space d) (c : ι → ℝ) {A : ι → ι → ℝ}
    (hA : ∀ w, 0 ≤ quad w A) :
    0 ≤ quad c (fun i j => ⟪x i,x j⟫ * A i j) := by
  have he : quad c (fun i j => ⟪x i,x j⟫ * A i j) =
      ∑ l : Fin d, quad (fun i => c i * x i l) A := by
    unfold quad
    simp only [dot_real, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [he]
  exact Finset.sum_nonneg fun l _ => hA _

theorem quad_binomial (x : ι → Space d) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (c : ι → ℝ) :
    0 ≤ quad c (fun i j => (1 + a * ⟪x i,x j⟫) ^ n) := by
  induction n generalizing c with
  | zero => simp only [pow_zero,quad_one]; exact sq_nonneg _
  | succ n ih =>
    let A := fun i j => (1 + a * ⟪x i,x j⟫) ^ n
    have he : (fun i j => (1 + a * ⟪x i,x j⟫) ^ (n+1)) =
        (fun i j => A i j + a * (⟪x i,x j⟫ * A i j)) := by
      funext i j
      unfold A
      rw [pow_succ]
      ring
    rw [he,quad_add,quad_smul]
    exact add_nonneg (ih c) (mul_nonneg ha (quad_gram x c (A := A) ih))

theorem quad_exp_inner (x : ι → Space d) {a : ℝ} (ha : 0 ≤ a) (c : ι → ℝ) :
    0 ≤ quad c (fun i j => Real.exp (a * ⟪x i,x j⟫)) := by
  refine quad_limit (l := atTop) (K := fun (n : ℕ) i j => (1 + a * ⟪x i,x j⟫ / n)^n)
    c (fun _ _ => Real.tendsto_one_add_div_pow_exp _) (Eventually.of_forall fun n => ?_)
  simp only [mul_div_right_comm a _ (n : ℝ)]
  exact quad_binomial x (div_nonneg ha (Nat.cast_nonneg n)) n c

theorem quad_gaussian (x : ι → Space d) {t : ℝ} (ht : 0 ≤ t) (c : ι → ℝ) :
    0 ≤ quad c (fun i j => Real.exp (-(‖x i - x j‖ ^ 2 * t))) := by
  let w := fun i => c i * Real.exp (-(‖x i‖ ^ 2 * t))
  refine le_trans (quad_exp_inner x (show 0 ≤ 2*t by positivity) w) (le_of_eq ?_)
  unfold quad w
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [norm_sub_sq_real]
  rw [mul_mul_mul_comm (c i) _ (c j),mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end KineticRiesz.Impl.LaneC.Radial
