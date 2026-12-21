module
public import KineticRiesz.Ext.KRTraj.Aligned
public import KineticRiesz.Ext.KRTraj.Move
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

def moveCoeff (s lam c U K : ℝ) := coeff s lam c*U + 4*amp 1 K + accelCoef s lam c + 1

include H F in
theorem error_totals :
    res s lam c U A K h ℓ ≤ moveCoeff s lam c U K * (loss s h ℓ + h*A + h^2*L) ∧
    accelCoef s lam c * loss s h ℓ + h*A ≤ moveCoeff s lam c U K * (loss s h ℓ + h*A + h^2*L) := by
  have ha := H.hA
  have hh := H.hh
  have hL := H.hL
  have hU := F.hU
  have hp := err_pos H.hs H.hlam H.hc
  have h1 : 0 ≤ coeff s lam c*U := by unfold coeff; positivity
  have h2 : 0 ≤ 4*amp 1 K := by unfold amp; positivity
  have h3 : 0 ≤ accelCoef s lam c := by
    have := H.hlam
    have := H.hc
    unfold accelCoef
    positivity
  have hl := (loss_bounds H.hs H.hl hh F.hlh).2.1
  let E := loss s h ℓ + h*A + h^2*L
  have hE : 0 ≤ E := by unfold E; positivity
  have hE1 : loss s h ℓ ≤ E := by
    unfold E
    linarith [show 0 ≤ h*A by positivity,show 0 ≤ h^2*L by positivity]
  have hE2 : h*A ≤ E := by unfold E;linarith [show 0 ≤ h^2*L by positivity]
  constructor
  · have he : 4*amp A K*h = 4*amp 1 K*(h*A) := by unfold amp;ring
    rw [res,he]
    refine (add_le_add (mul_le_mul_of_nonneg_left hE1 h1)
      (mul_le_mul_of_nonneg_left hE2 h2)).trans ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold moveCoeff;linarith) hE
  · refine (add_le_add (mul_le_mul_of_nonneg_left hE1 h3) hE2).trans ?_
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by unfold moveCoeff;linarith) hE

include H F Jd in
theorem total_bound (hC : 0 ≤ C) :
    shear s lam c U V C K * (h*A + h^2*L) * D + coeff s lam c * D * loss s h ℓ +
      2 * (moveCoeff s lam c U K * (loss s h ℓ + h*A + h^2*L) * D) ≤
    modulus s lam c U V C K * (loss s h ℓ + h*A + h^2*L) * D := by
  have hd := Jd.hD
  have hh := H.hh
  have hA := H.hA
  have hL := H.hL
  have h1 := shear_pos (K := K) (s := s) H.hlam H.hc F.hU F.hV hC
  have h2 := err_pos H.hs H.hlam H.hc
  have h3 : 0 ≤ coeff s lam c := by unfold coeff; positivity
  have hl := (loss_bounds H.hs H.hl hh F.hlh).2.1
  have h4 : 0 ≤ shear s lam c U V C K * loss s h ℓ * D := by positivity
  have h5 : 0 ≤ coeff s lam c * (h*A+h^2*L) * D := by positivity
  unfold modulus moveCoeff
  linarith only [h4,h5]

theorem transfer {x y u v : P} {a b : ℝ}
    (h1 : ‖x-u‖ ≤ a) (h2 : ‖y-v‖ ≤ a) (h3 : ‖u-v‖ ≤ b) :
    ‖x-y‖ ≤ b+2*a := by
  rw [norm_sub_rev] at h2
  linarith [norm_sub_le_norm_sub_add_norm_sub x u y,norm_sub_le_norm_sub_add_norm_sub u v y]

