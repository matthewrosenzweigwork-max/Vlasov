module
public import KineticRiesz.Ext.ICSerre.Soft
public import KineticRiesz.Ext.ICSerre.Slope
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.ICSerre
variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem bary_support {J : Type} [Fintype J] [Nonempty J]
    (x : ι → X) (a : ι → ℝ) (p : J → X) (b : J → ℝ)
    (hb : ∀ j, b j = height x a (p j)) {ε t : ℝ} (ht : 0 < t)
    (he : (Fintype.card J : ℝ) ≤ t * (ε / 2))
    (i : ι) (j : J) (hj : b j ≤ a i + inner ℝ (p j) (x i) + ε / 2) (y : X) :
    inner ℝ (p j) (y - x i) - ε ≤ inner ℝ (bary p b t y) (y - x i) := by
  have h₁ : t * (inner ℝ (p j) (y-x i) - a i - ε / 2) ≤ tilt p b t y j := by
    unfold tilt
    rw [inner_sub_right]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  have h₂ : ∑ k, gibbs (tilt p b t y) k * tilt p b t y k ≤
      t * (inner ℝ (bary p b t y) (y-x i) - a i) := by
    calc
      _ ≤ ∑ k, t * (gibbs (tilt p b t y) k * inner ℝ (p k) (y-x i) -
            gibbs (tilt p b t y) k * a i) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_sub,mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (gibbs_pos _ _).le
        unfold tilt
        rw [inner_sub_right,hb]
        exact mul_le_mul_of_nonneg_left (by linarith [le_height x a (p k) i]) ht.le
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,gibbs_sum, one_mul,bary_inner]
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,h₁,h₂,gibbs_approx (tilt p b t y) j]

theorem witness (hn : 0 < n)
    (x : ι → X) (T : ι → X →ₗ[ℝ] X) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (hsum : ∑ i, m i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : X → X, ContDiff ℝ ∞ Ψ ∧ (∀ y, ‖Ψ y‖ ≤ 1) ∧
      (∀ y v, 0 ≤ inner ℝ (fderiv ℝ Ψ y v) v) ∧
      ∀ i, ∃ p q : X,
        (|LinearMap.det (T i)| * m i) ^ (1 / (n : ℝ)) / 2 ≤ ‖T i (p - q)‖ ∧
          ∀ y, inner ℝ p (y - x i) - ε ≤ inner ℝ (Ψ y) (y - x i) ∧
               inner ℝ q (y - x i) - ε ≤ inner ℝ (Ψ y) (y - x i) := by
  classical
  obtain ⟨a,ha⟩ := laguerre_pair hn x T m hm hsum (half_pos hε)
  choose p q hpq using ha
  let P : ι × Bool → X := fun j => if j.2 then q j.1 else p j.1
  let b : ι × Bool → ℝ := fun j => height x a (P j)
  let t := (Fintype.card (ι × Bool) : ℝ) / (ε / 2)
  have ht : 0 < t := div_pos (by exact_mod_cast Fintype.card_pos) (half_pos hε)
  have he : (Fintype.card (ι × Bool) : ℝ) ≤ t * (ε / 2) :=
    (div_mul_cancel₀ _ (half_pos hε).ne').ge
  have hP : ∀ j, ‖P j‖ ≤ 1 := by
    rintro ⟨i,_|_⟩
    · exact (hpq i).2.1
    · exact (hpq i).2.2.2.1
  refine ⟨bary P b t,bary_contDiff _ _ _,bary_norm P b t hP,bary_deriv P b ht,fun i => ?_⟩
  obtain ⟨hsep,_,hp,_,hq⟩ := hpq i
  refine ⟨p i,q i,?_,fun y => ?_⟩
  · linarith [norm_nonneg (T i (p i - q i))]
  exact ⟨bary_support x a P b (fun _ => rfl) ht he i (i,false) hp y,
    bary_support x a P b (fun _ => rfl) ht he i (i,true) hq y⟩

#print axioms witness
end KineticRiesz.Pro.ICSerre
