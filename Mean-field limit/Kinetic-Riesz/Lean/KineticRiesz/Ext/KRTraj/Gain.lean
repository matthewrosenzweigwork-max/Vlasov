module
public import KineticRiesz.Ext.KRTraj.Peak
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

def gain (s lam c U V C K : ℝ) :=
  2 * (forceCost s lam c C 1 K + (3+3*stab s lam c + 2*spd U V c))

def shear (s lam c U V C K : ℝ) := 4 * amp (gain s lam c U V C K) K

theorem shear_pos (hlam : 0 < lam) (hc : 0 < c) (hU : 0 ≤ U) (hV : 0 < V) (hC : 0 ≤ C) :
    0 < shear s lam c U V C K := by
  unfold shear gain forceCost amp stab spd
  positivity

theorem absorb {p q r st : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hh : 0 < h) (hd : 0 ≤ D)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hst : 0 ≤ st)
    (hsm : L * ((2*h)^2 * Real.exp (K/2)) ≤ 1/4)
    (hbd : p = r*A*D + L*(M + q*(h*D)))
    (hm : M ≤ amp p K * (2*h)^2 + (3+3*st+q)*(h*D)) :
    p ≤ 2*(r+(3+3*st+2*q))*(A+h*L)*D := by
  have h1 := mul_le_mul_of_nonneg_left hm hL
  have h2 := mul_le_mul_of_nonneg_right hsm hp
  unfold amp at h1
  have h3 : 0 ≤ r * (h*L) * D := by positivity
  have h4 : 0 ≤ (3+3*st+2*q)*A*D := by positivity
  linarith only [h1,h2,h3,h4,hbd]
variable (hC : 0 ≤ C) (hM : Mixed d s c (2*U) C)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (hM0 : 0 ≤ M)
    (hclose : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (x' t j).1‖ ≤ M)


include H F F' I I' Jd hC hM hl' in
theorem cut_gain : ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (x' t j).1‖ ≤ M) ∧
    budget s lam c C A K D L M U V h ≤ gain s lam c U V C K * (A+h*L) * D := by
  obtain ⟨M,h0,h1,h2⟩ := closest H I I'
  refine ⟨M,h0,h1,?_⟩
  have hp := budget_nn H F Jd hC h0
  have hq : 0 ≤ spd U V c := by unfold spd; linarith [H.hc,F.hU,F.hV]
  have hst : 0 ≤ stab s lam c := by unfold stab; positivity
  have hr : 0 ≤ forceCost s lam c C 1 K := by
    have := H.hlam
    unfold forceCost amp
    positivity
  refine absorb (M := M) H.hA H.hL H.hh Jd.hD hp hq hr hst H.sml ?_ ?_
  · unfold budget forceCost amp
    ring
  · have := H.hh
    have := Jd.hD
    exact h2 _ (by unfold amp; positivity)
      (fun t ht j => common_position H F F' I I' Jd hC hM hl' h0 h1 ht j)

theorem amp_scale {p r : ℝ} (hh : 0 < h) (hp : 0 ≤ p)
    (hb : p ≤ r * (A+h*L) * D) (hu : |u| ≤ 2*h) :
    amp p K * u^2 ≤ h * (4*amp r K * (h*A + h^2*L) * D) ∧
    amp p K * |u| ≤ 4*amp r K * (h*A + h^2*L) * D := by
  have h1 : amp p K ≤ amp (r * (A+h*L) * D) K := by unfold amp;gcongr
  have h2 : 0 ≤ amp p K := by unfold amp;positivity
  have h3 : u^2 ≤ (2*h)^2 := by rw [←sq_abs];gcongr
  constructor
  · refine (mul_le_mul_of_nonneg_left h3 h2).trans
      ((mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq ?_)
    unfold amp
    ring
  · refine (mul_le_mul_of_nonneg_left (show |u| ≤ 4*h by linarith) h2).trans
      ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_)
    unfold amp
    ring

