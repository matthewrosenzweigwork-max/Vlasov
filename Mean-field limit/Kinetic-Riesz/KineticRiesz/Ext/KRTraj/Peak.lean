module
public import KineticRiesz.Ext.KRTraj.Common
public import KineticRiesz.Ext.KRTraj.Corr
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {d n : ℕ} {s lam h B R η c K ℓ A L : ℝ} {τ : Fin n → ℝ} {g : ℝ → Config d (2*n)}
local notation "J" => Fin (2*n)
local notation "P" => Pos d
local notation "Z" => Config d (2*n)
local notation "χ" => lam / (2*n : ℕ)

variable (H : Params d n s lam h B R η c K ℓ A L)
    (G : Free s lam h B R c ℓ τ g)
    {t u : ℝ} {X Y : Config d (2*n)}

open KineticRiesz.Impl.LaneG.Failure

variable {U V : ℝ} {q q' : Param d} {w w' : ℝ → Config d 2}

variable {Q Q' : Fin n → Param d} {W W' : Fin n → ℝ → Config d 2}
  {x x' : ℝ → Config d (2*n)} {D C M : ℝ}
variable (F : Admissible s lam h B R c ℓ U V Q W)
    (F' : Admissible s lam h B R c ℓ U V Q' W')
    (I : Motion s lam h B R c K ℓ A (shift h Q) (reference h Q W) x)
    (I' : Motion s lam h B R c K ℓ A (shift h Q') (reference h Q' W') x')

variable (Jd : Delta h ℓ D Q Q' W W')

include H I I' in
theorem closest :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (x' t j).1‖ ≤ M) ∧
      ∀ E : ℝ, 0 ≤ E → (∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (x' t j).1‖ ≤ E) → M ≤ E := by
  let f : ℝ → J → P := fun t j => (x t j).1 - (x' t j).1
  have hc : ContinuousOn f (Icc (-h) h) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_pi.mpr fun j => ?_
    exact ((hasDerivAt_pi.mp (I.hode t ht) j).continuousAt.fst).sub
      ((hasDerivAt_pi.mp (I'.hode t ht) j).continuousAt.fst)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_le_self H.hh.le)) hc.norm
  exact ⟨‖f t‖,norm_nonneg _,fun u hu j => (norm_le_pi_norm (f u) j).trans (hm hu),
    fun E hE hh => (pi_norm_le_iff_of_nonneg hE).mpr (hh t ht)⟩

variable (hC : 0 ≤ C) (hM : Mixed d s c (2*U) C)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (hM0 : 0 ≤ M)
    (hclose : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (x' t j).1‖ ≤ M)


include H F F' I I' Jd hC hM hl' hM0 hclose in
theorem common_position (ht : t ∈ Icc (-h) h) (j : J) :
    ‖(x t j).1 - (x' t j).1‖ ≤
      amp (budget s lam c C A K D L M U V h) K * (2*h)^2 +
        (3+3*stab s lam c + spd U V c)*(h*D) := by
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨u,hu,hu',he⟩ := common H F F' i ht
  have h1 := (correction H F F' I I' Jd hC hM hl' hM0 hclose i a hu hu').1
  have h2 := fb_bound H F F' Jd i a hu
  have h3 := elapsed_le H F i hu
  have h4 : u^2 ≤ (2*h)^2 := by rw [←sq_abs];gcongr
  have hp := budget_nn H F Jd hC hM0
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h4 (by unfold amp;positivity))
  refine (mover H F F' I I' Jd i (finProdFinEquiv (a,i)) ht hu hu' he).trans ?_
  have heq :
      (x (elapsed h Q i u) (finProdFinEquiv (a,i))).1 -
        (x' (elapsed h Q' i u) (finProdFinEquiv (a,i))).1 =
      dx h Q W x i a u - dx h Q' W' x' i a u + (fb h Q W i a u - fb h Q' W' i a u) := by
    rw [dx,dx];abel
  rw [heq]
  refine le_trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add h5 h2)) _) ?_
  exact le_of_eq (by ring)

