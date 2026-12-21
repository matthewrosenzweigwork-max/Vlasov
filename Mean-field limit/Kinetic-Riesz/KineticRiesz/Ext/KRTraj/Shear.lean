module
public import KineticRiesz.Ext.KRTraj.Gain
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

include H F F' I I' Jd hC hM hl' in
theorem aligned (i : Fin n) (a : Fin 2) (hu : Good h Q i u) (hu' : Good h Q' i u) :
    ‖dx h Q W x i a u - dx h Q' W' x' i a u‖ ≤
        h * (shear s lam c U V C K * (h*A + h^2*L) * D) ∧
    ‖dv h Q W x i a u - dv h Q' W' x' i a u‖ ≤
        shear s lam c U V C K * (h*A + h^2*L) * D := by
  obtain ⟨M,h0,h1,h2⟩ := cut_gain H F F' I I' Jd hC hM hl'
  have hd := correction H F F' I I' Jd hC hM hl' h0 h1 i a hu hu'
  have hp := amp_scale (K := K) H.hh (budget_nn H F Jd hC h0) h2 (elapsed_le H F i hu)
  exact ⟨hd.1.trans hp.1,hd.2.trans hp.2⟩


#print axioms aligned

