module
public import KineticRiesz.Ext.KRTraj.Speed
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

include H F F' in
theorem common (i : Fin n) (ht : t ∈ Icc (-h) h) :
    ∃ u, Good h Q i u ∧ Good h Q' i u ∧ (u = t-shift h Q i ∨ u = t-shift h Q' i) := by
  have h1 := abs_le.mp (valid_shift H F i)
  have h2 := abs_le.mp (valid_shift H F' i)
  unfold Good elapsed
  rcases le_total 0 t with hp|hp <;> rcases le_total (shift h Q' i) (shift h Q i) with he|he
  · refine ⟨t-shift h Q i, ⟨?_,?_⟩, ⟨?_,?_⟩, Or.inl rfl⟩ <;> linarith [ht.1,ht.2]
  · refine ⟨t-shift h Q' i, ⟨?_,?_⟩, ⟨?_,?_⟩, Or.inr rfl⟩ <;> linarith [ht.1,ht.2]
  · refine ⟨t-shift h Q' i, ⟨?_,?_⟩, ⟨?_,?_⟩, Or.inr rfl⟩ <;> linarith [ht.1,ht.2]
  · refine ⟨t-shift h Q i, ⟨?_,?_⟩, ⟨?_,?_⟩, Or.inl rfl⟩ <;> linarith [ht.1,ht.2]

include H F F' Jd in
theorem fb_bound (i : Fin n) (a : Fin 2) (hu : Good h Q i u) :
    ‖fb h Q W i a u - fb h Q' W' i a u‖ ≤ (3+3*stab s lam c)*(h*D) := by
  have ht := elapsed_le H F i hu
  have hD := Jd.hD
  have h1 := pair_posdiff H.hs H.hlam H.hc H.hl (F.hw i) (F'.hw i) Jd.hD (Jd.hx i) (Jd.hv i) u a
  have h2 := mul_le_mul ht (Jd.hp i) (norm_nonneg _) (by linarith [H.hh])

  have hs : 0 < stab s lam c := by unfold stab;positivity
  have h3 := mul_le_mul_of_nonneg_left (add_le_add F.hlh ht)
    (show 0 ≤ stab s lam c * D by positivity)
  rw [fb,fb,add_sub_add_comm,add_sub_add_comm (origin Q i),←smul_sub]
  refine (norm_add_le _ _).trans (le_trans (add_le_add_left (norm_add_le _ _) _) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  linarith [Jd.hc i]

include H F F' I I' Jd in
theorem mover (i : Fin n) (j : J) (ht : t ∈ Icc (-h) h) (hu : Good h Q i u)
    (hu' : Good h Q' i u) (he : u = t-shift h Q i ∨ u = t-shift h Q' i) :
    ‖(x t j).1 - (x' t j).1‖ ≤
      ‖(x (elapsed h Q i u) j).1 - (x' (elapsed h Q' i u) j).1‖ + spd U V c * (h*D) := by
  have hs : 0 ≤ spd U V c := by unfold spd; linarith [F.hU,F.hV,H.hc]
  have h1 : |elapsed h Q i u - elapsed h Q' i u| ≤ h*D := by
    rw [elapsed,elapsed,add_sub_add_left_eq_sub]
    exact Jd.ht i
  have hm := mul_le_mul_of_nonneg_left h1 hs
  rcases he with he|he
  · have h2 := (pos_move H F' I' hu hu' j).trans hm
    have hz : elapsed h Q i u = t := by rw [elapsed,he,sub_add_cancel]
    rw [hz] at h2 ⊢
    rw [norm_sub_rev] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (x' (elapsed h Q' i u) j).1 _).trans
      (add_le_add_right h2 _)
  · have h2 := (pos_move H F I hu hu' j).trans hm
    have hz : elapsed h Q' i u = t := by rw [elapsed,he,sub_add_cancel]
    rw [hz] at h2 ⊢
    rw [norm_sub_rev] at h2
    rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (x (elapsed h Q i u) j).1 _).trans
      (add_le_add_left h2 _)

