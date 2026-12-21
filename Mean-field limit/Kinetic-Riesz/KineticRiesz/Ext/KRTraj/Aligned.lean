module
public import KineticRiesz.Ext.KRTraj.Shear
public import KineticRiesz.Ext.KRTraj.Ends
public import KineticRiesz.Ext.KRTraj.Accel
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
variable (hC : 0 ≤ C) (hM : Mixed d s c (2*U) C)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹)

variable {o : Bool}

include H F F' I I' Jd hC hM hl' in
theorem asym_both (i : Fin n) (a : Fin 2) (hu : Good h Q i u) (hu' : Good h Q' i u)
    (hr : Ray h o u) (hloss : loss s h ℓ ≤ 1 / 2) :
    ‖ex h Q x i a o u - ex h Q' x' i a o u‖ ≤
        h * (shear s lam c U V C K * (h*A + h^2*L) * D) + coeff s lam c * D * h * loss s h ℓ ∧
    ‖ev h Q x i a o u - ev h Q' x' i a o u‖ ≤
        shear s lam c U V C K * (h*A + h^2*L) * D + err s lam c * D * loss s h ℓ := by
  have h1 := aligned H F F' I I' Jd hC hM hl' i a hu hu'
  have h2 := asym_diff H F F' Jd i a hr (elapsed_le H F i hu) hloss
  rw [ex_split (W := W),ex_split (Q := Q') (W := W'),add_sub_add_comm,
    ev_split (W := W),ev_split (Q := Q') (W := W'),add_sub_add_comm (dv h Q W x i a u)]
  exact ⟨(norm_add_le _ _).trans (add_le_add h1.1 h2.1),
    (norm_add_le _ _).trans (add_le_add h1.2 h2.2)⟩

def modulus (s lam c U V C K : ℝ) :=
  shear s lam c U V C K + coeff s lam c +
    2 * (coeff s lam c * U + 4*amp 1 K + accelCoef s lam c + 1)

theorem modulus_pos (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c)
    (hU : 0 ≤ U) (hV : 0 < V) (hC : 0 ≤ C) :
    0 < modulus s lam c U V C K := by
  have h1 := shear_pos (K := K) (s := s) hlam hc hU hV hC
  have h2 := err_pos hs hlam hc
  unfold modulus coeff amp accelCoef
  positivity

