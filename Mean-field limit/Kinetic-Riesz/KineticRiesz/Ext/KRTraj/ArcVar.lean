module
public import KineticRiesz.Ext.KRTraj.Arc
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {d N : ℕ} {s lam h c ℓ D t : ℝ} {k : PairParam d} {w : ℝ → Config d 2}
local notation "P" => Pos d


variable {x x' v v' : ℝ → Pos d} {V V' : Pos d}

def stab (s lam c : ℝ) := 4*Real.exp (2*pairCoef s lam c/s)
def err (s lam c : ℝ) := (pairCoef s lam c * stab s lam c)/s

theorem err_pos (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) :
    0 < err s lam c := by have := coef_pos hs hlam hc; unfold err stab; positivity

theorem arc_var (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) (hl : 0 < ℓ) (hD : 0 ≤ D)
    (H : Arc s lam c ℓ x v V) (H' : Arc s lam c ℓ x' v' V')
    (hX : ‖x 0 - x' 0‖ ≤ ℓ*D) (hV : ‖v 0 - v' 0‖ ≤ D) (ht : 0 ≤ t) :
    ‖x t - x' t‖ ≤ stab s lam c * D * (ℓ+t) :=
  variation hs (coef_pos hs hlam hc).le hl hD ht
    (z := x-x') (v := v-v') (a := fun u => accPair s lam ℓ (x u) - accPair s lam ℓ (x' u))
    (fun u _ => (H.hx u).sub (H'.hx u)) hX (fun u _ => (H.hv u).sub (H'.hv u)) hV
    (H.ha.sub H'.ha).continuousOn (fun u hu => pair_diff hs hlam hc hl hu.1 (H.hr u hu.1) (H'.hr u hu.1))

theorem arc_vel (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) (hl : 0 < ℓ) (hD : 0 ≤ D)
    (H : Arc s lam c ℓ x v V) (H' : Arc s lam c ℓ x' v' V')
    (hX : ‖x 0 - x' 0‖ ≤ ℓ*D) (hV : ‖v 0 - v' 0‖ ≤ D) (ht : 0 ≤ t) :
    ‖v t - v' t - (V - V')‖ ≤ err s lam c * D * (ℓ/(ℓ+t))^s := by
  have hp := coef_pos hs hlam hc
  have hp' : 0 < stab s lam c := by unfold stab; positivity
  unfold err
  rw [div_mul_eq_mul_div]
  refine vel_tail hs (by positivity) hl ht (v := v-v')
    (a := fun u => accPair s lam ℓ (x u) - accPair s lam ℓ (x' u))
    (fun u _ => (H.hv u).sub (H'.hv u)) (H.ha.sub H'.ha).continuousOn ?_ (H.hV.sub H'.hV)
  intro u hu
  refine (pair_diff hs hlam hc hl hu (H.hr u hu) (H'.hr u hu)).trans
    ((mul_le_mul_of_nonneg_left (arc_var hs hlam hc hl hD H H' hX hV hu) (by positivity)).trans_eq ?_)
  rw [show (ℓ+u)^(-s-1) = (ℓ+u)^(-(s+2)) * (ℓ+u) by
    rw [← Real.rpow_add_one (by positivity : ℓ+u ≠ 0)]; ring_nf]
  ring

theorem arc_poserr (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) (hl : 0 < ℓ) (hD : 0 ≤ D)
    (H : Arc s lam c ℓ x v V) (H' : Arc s lam c ℓ x' v' V')
    (hX : ‖x 0 - x' 0‖ ≤ ℓ*D) (hV : ‖v 0 - v' 0‖ ≤ D) (ht : 0 ≤ t)
    (hh : 0 < h) (hlh : ℓ ≤ h) (ht' : t ≤ 2*h) :
    ‖x t - x' t - t • (V - V')‖ ≤ (1 + 3*err s lam c) * D * h * loss s h ℓ := by
  have h1 := err_pos hs hlam hc
  refine (pos_tail (V := V-V') hs (by positivity : 0 ≤ err s lam c * D) hl hh hlh ht ht'
    (z := x-x') (v := v-v') (fun u _ => (H.hx u).sub (H'.hx u))
    (fun u hu => arc_vel hs hlam hc hl hD H H' hX hV hu)).trans ?_
  rw [Pi.sub_apply]
  linarith only [hX, mul_le_mul_of_nonneg_right (loss_bounds hs hl hh hlh).1 hD]

#print axioms arc_var
#print axioms arc_vel
#print axioms arc_poserr
