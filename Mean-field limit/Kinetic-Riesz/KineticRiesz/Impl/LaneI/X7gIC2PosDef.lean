module

public import KineticRiesz.Impl.LaneI.X7gIC2Ident
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false

/-!
# X7g IC.2 step (c): the centred second-moment matrix is positive definite (source l.8940-8943)

For `m = int h > 0`, `centCov h` is positive definite: `x^T (centCov h) x = int (x . (v - mu))^2 h dv`, and the
integrand is positive on a set of positive measure because every hyperplane `{v | x . v = c}` (`x != 0`)
is Lebesgue-null while `{h != 0}` has positive measure.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

open MeasureTheory Matrix

/-- The quadratic form of `centCov h` in the direction `x` is the integral of `(x . (v - mu))^2 h`. -/
theorem quad_centCov {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v) (hint : Integrable h volume)
    (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) (x : Fin d → ℝ) :
    star x ⬝ᵥ (centCov h *ᵥ x) =
      ∫ v : Pos d, (∑ k, x k * (v k - cmean h k)) ^ 2 * h v ∂volume := by
  have hI : ∀ k l : Fin d, Integrable (fun v : Pos d =>
      (x k * x l) * ((v k - cmean h k) * (v l - cmean h l) * h v)) volume :=
    fun k l => (integrable_centred_mul h0 hint hint2 k l _ _).const_mul _
  have e : ∀ v : Pos d, (∑ k, x k * (v k - cmean h k)) ^ 2 * h v =
      ∑ k, ∑ l, (x k * x l) * ((v k - cmean h k) * (v l - cmean h l) * h v) := by
    intro v
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [e]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hI k l))]
  have : ∀ k : Fin d, ∫ v : Pos d, ∑ l, (x k * x l) * ((v k - cmean h k) * (v l - cmean h l) * h v) =
      ∑ l, (x k * x l) * centCov h k l := by
    intro k
    rw [integral_finsetSum _ (fun l _ => hI k l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
    rfl
  simp only [this]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem integrable_quad_centCov {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hint : Integrable h volume) (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume)
    (x : Fin d → ℝ) :
    Integrable (fun v : Pos d => (∑ k, x k * (v k - cmean h k)) ^ 2 * h v) volume := by
  have hI : ∀ k l : Fin d, Integrable (fun v : Pos d =>
      (x k * x l) * ((v k - cmean h k) * (v l - cmean h l) * h v)) volume :=
    fun k l => (integrable_centred_mul h0 hint hint2 k l _ _).const_mul _
  have e : ∀ v : Pos d, (∑ k, x k * (v k - cmean h k)) ^ 2 * h v =
      ∑ k, ∑ l, (x k * x l) * ((v k - cmean h k) * (v l - cmean h l) * h v) := by
    intro v
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [e]
  exact integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hI k l))

/-- A hyperplane `{v | sum_k x_k v_k = c}` with `x != 0` is Lebesgue-null in `Pos d`. -/
theorem measure_hyperplane_null {d : ℕ} (x : Fin d → ℝ) (hx : x ≠ 0) (c : ℝ) :
    volume {v : Pos d | ∑ k, x k * v k = c} = 0 := by
  obtain ⟨k0, hk0⟩ : ∃ k, x k ≠ 0 := by
    by_contra hcon
    exact hx (funext fun k => by simpa using (not_exists.mp hcon k))
  let φ : Pos d →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ k, x k * w k
      map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.mul_sum, mul_left_comm] }
  have hφ : ∀ w : Pos d, φ w = ∑ k, x k * w k := fun w => rfl
  let p : Pos d := (c / x k0) • EuclideanSpace.single k0 (1 : ℝ)
  have hp : φ p = c := by
    rw [hφ]
    simp [p]
    field_simp
  have hker : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have h1 : EuclideanSpace.single k0 (1 : ℝ) ∈ LinearMap.ker φ := by rw [htop]; trivial
    rw [LinearMap.mem_ker, hφ] at h1
    simp [hk0] at h1
  have hset : {v : Pos d | ∑ k, x k * v k = c} =
      (fun v : Pos d => v + (-p)) ⁻¹' (LinearMap.ker φ : Set (Pos d)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add,
      map_neg, hp]
    rw [hφ]
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ hker

/-- Step (c): for positive mass the centred second-moment matrix is positive definite. -/
theorem centCov_posDef {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v) (hint : Integrable h volume)
    (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) (hm : 0 < ∫ v : Pos d, h v) :
    (centCov h).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext k l
    simp [Matrix.conjTranspose_apply, centCov, mul_comm]
  · rw [quad_centCov h0 hint hint2]
    have hnn : (0 : Pos d → ℝ) ≤ fun v => (∑ k, x k * (v k - cmean h k)) ^ 2 * h v :=
      fun v => mul_nonneg (sq_nonneg _) (h0 v)
    rw [integral_pos_iff_support_of_nonneg hnn (integrable_quad_centCov h0 hint hint2 x)]
    have hS : 0 < volume (Function.support h) :=
      (integral_pos_iff_support_of_nonneg (fun v => h0 v) hint).1 hm
    have hZ : volume {v : Pos d | ∑ k, x k * (v k - cmean h k) = 0} = 0 := by
      have : {v : Pos d | ∑ k, x k * (v k - cmean h k) = 0} =
          {v : Pos d | ∑ k, x k * v k = ∑ k, x k * cmean h k} := by
        ext v
        simp only [Set.mem_ofPred_eq, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      rw [this]
      exact measure_hyperplane_null x hx _
    have hsub : Function.support h \ {v : Pos d | ∑ k, x k * (v k - cmean h k) = 0} ⊆
        Function.support (fun v : Pos d => (∑ k, x k * (v k - cmean h k)) ^ 2 * h v) := by
      intro v hv
      simp only [Set.mem_sdiff, Function.mem_support, Set.mem_ofPred_eq] at hv ⊢
      exact mul_ne_zero (pow_ne_zero 2 hv.2) hv.1
    calc (0 : ENNReal) < volume (Function.support h) := hS
      _ = volume (Function.support h \ {v : Pos d | ∑ k, x k * (v k - cmean h k) = 0}) :=
          (measure_sdiff_null hZ).symm
      _ ≤ _ := measure_mono hsub

end KineticRiesz.Impl.LaneI.X7gIC2
