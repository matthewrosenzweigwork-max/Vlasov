module
public import KineticRiesz.Ext.KRTraj.Pair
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

variable {N : ℕ} {D : ℝ}

theorem pair_posdiff (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) (hl : 0 < ℓ)
    (hw : Pair s lam c ℓ U N q w) (hw' : Pair s lam c ℓ U N q' w')
    (hD : 0 ≤ D) (hX : ‖(w 0 0).1 - (w' 0 0).1‖ ≤ ℓ*D)
    (hV : ‖(w 0 0).2 - (w' 0 0).2‖ ≤ D) (t : ℝ) (i : Fin 2) :
    ‖(w t i).1 - (w' t i).1‖ ≤ stab s lam c * D * (ℓ+|t|) := by
  rw [(hw.hasym t i).1,(hw'.hasym t i).1,←smul_sub,norm_smul,Real.norm_eq_abs,abs_pm,one_mul]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    have b := arc_var (x := fun u => (w u 0).1) (x' := fun u => (w' u 0).1) (v := fun u => (w u 0).2) (v' := fun u => (w' u 0).2) hs hlam hc hl hD hw.ap hw'.ap hX hV ht
    exact b
  · have hbt : ‖-(w (-0) 0).2 - -(w' (-0) 0).2‖ ≤ D := by
      rw [neg_zero,neg_sub_neg,norm_sub_rev]; exact hV
    simpa [abs_of_nonpos ht] using
      arc_var (x := fun u => (w (-u) 0).1) (x' := fun u => (w' (-u) 0).1) (v := fun u => -(w (-u) 0).2) (v' := fun u => -(w' (-u) 0).2) hs hlam hc hl hD hw.am hw'.am (by rw [neg_zero]; exact hX) hbt (neg_nonneg.mpr ht)

