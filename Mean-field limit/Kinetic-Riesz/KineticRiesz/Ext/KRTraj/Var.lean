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

theorem dev_lip {E : ℝ} {r e e' : P} (hs : 0 < s) (hlam : 0 < lam) (hE : 0 ≤ E)
    (hc : 0 < c) (hr : 2*c ≤ ‖r‖) (he : ‖e‖ ≤ c) (he' : ‖e'‖ ≤ c) (hd : ‖e-e'‖ ≤ 2*E) :
    (lam / (2*n : ℕ)) * ‖dev s r e - dev s r e'‖ ≤ Mint s lam 2 (2*n) (2*c) * E := by
  have h0 : c ≤ ‖r+e‖ := by
    have ht := norm_sub_le (r+e) e
    rw [add_sub_cancel_right] at ht
    linarith
  have h1 : c ≤ ‖r+e'‖ := by
    have ht := norm_sub_le (r+e') e'
    rw [add_sub_cancel_right] at ht
    linarith
  have hx := rieszForce_sub_le_min hs.le hc h0 h1
  rw [add_sub_add_left_eq_sub] at hx
  rw [dev,dev,sub_sub_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ lam / (2*n : ℕ))).trans ?_
  unfold Mint
  rw [show 2*c/2 = c by ring]
  have h2 : ‖e-e'‖ ≤ 4 * E := by linarith
  rw [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ lam / (2*n : ℕ) * (s+3) * c ^ (-(s+2)))]

def budget (s lam c C A K D L M U V h : ℝ) :=
  forceCost s lam c C A K * D + L*(M + spd U V c * (h * D))

variable (hC : 0 ≤ C) (hM : Mixed d s c (2*U) C)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (hM0 : 0 ≤ M)
    (hclose : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (x' t j).1‖ ≤ M)

include H F F' I I' Jd hC hM hl' hM0 hclose in
theorem da_lip (i : Fin n) (a : Fin 2) (hu : Good h Q i u) (hu' : Good h Q' i u)
    {E : ℝ} (hE : 0 ≤ E)
    (hx : ∀ k, ‖dx h Q W x i k u - dx h Q' W' x' i k u‖ ≤ E) :
    ‖da s lam h Q W x i a u - da s lam h Q' W' x' i a u‖ ≤
    budget s lam c C A K D L M U V h + Mint s lam 2 (2*n) (2*c*(ℓ+|u|)) * E := by
  have h0 := H.hl
  have hc := H.hc
  have hχ : 0 ≤ lam / (2*n : ℕ) := div_nonneg H.hlam.le (by positivity)
  have hs : 0 ≤ spd U V c := by unfold spd; linarith [F.hU,F.hV]
  have hh := H.hh
  have hD := Jd.hD
  let b := other a
  have hn := other_ne a
  have hm := mixed_piece H F F' I' Jd hC hM hl' i hn hu'
  have hd : ‖dex h Q W x i a b u - dex h Q' W' x' i a b u‖ ≤ 2*E := by
    rw [dex,dex,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hx a,hx b])
  have hl := dev_lip (n := n) H.hs H.hlam hE (by positivity : 0 < c*(ℓ+|u|))
    (show 2*(c*(ℓ+|u|)) ≤ ‖rel W i a b u‖ by rw [←mul_assoc];exact (rel_bounds H F i hn u).1)
    (dx_small H F I i a b hu) (dx_small H F' I' i a b hu') hd
  rw [←mul_assoc 2 c] at hl

  have hx' (k) : ‖(x (elapsed h Q i u) k).1 - (x' (elapsed h Q' i u) k).1‖ ≤
      M + spd U V c * (h*D) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (x' (elapsed h Q i u) k).1 _).trans
      (add_le_add (hclose _ hu k) ((pos_move H F' I' hu hu' k).trans ?_))
    rw [elapsed,elapsed,add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_left (Jd.ht i) hs
  have he := ext_transfer H (I.htube _ hu) (I'.htube _ hu') (by positivity : 0 ≤ M + spd U V c * (h*D))
    hx' (finProdFinEquiv (a,i))
  rw [da,da,←smul_sub,add_sub_add_comm,smul_add]
  refine (norm_add_le _ _).trans ((add_le_add_right he _).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg hχ]
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub _
      (dev s (rel W i a b u) (dex h Q' W' x' i a b u)) _) hχ) _) ?_
  rw [mul_add]
  refine (add_le_add_left (add_le_add hl hm) _).trans ?_
  unfold budget
  exact le_of_eq (by ring)

