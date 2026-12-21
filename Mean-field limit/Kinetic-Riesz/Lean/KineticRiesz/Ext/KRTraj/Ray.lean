module
public import KineticRiesz.Ext.KRTraj.Rates
public import KineticRiesz.Ext.KRTraj.Endpoint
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

def Ray (h : ℝ) (o : Bool) (u : ℝ) := if o then h/2 ≤ u else u ≤ -(h/2)
variable {o : Bool}

theorem Ray.lower (hu : Ray h o u) : h/2 ≤ |u| := by
  unfold Ray at hu
  split at hu <;> linarith [le_abs_self u,neg_le_abs u]

theorem Ray.side (hu : Ray h o u) (hh : 0 < h) : decide (0 ≤ u) = o := by
  cases o <;> simp [Ray] at hu ⊢ <;> linarith

include H F in
theorem ray_end (ht : |t| = h) (i : Fin n) :
    Ray h (decide (0 ≤ t)) (t-shift h Q i) := by
  have h1 := abs_le.mp (valid_shift H F i)
  have hh := H.hh
  by_cases hp : 0 ≤ t
  · rw [abs_of_nonneg hp] at ht
    simp only [hp,decide_true,Ray,ite_true]
    linarith
  · rw [abs_of_nonpos (le_of_not_ge hp)] at ht
    simp [hp,Ray]
    linarith

def ex (h : ℝ) (Q : Fin n → Param d) (x : ℝ → Z) (i : Fin n) (a : Fin 2) (o : Bool) (u : ℝ) :=
  (x (elapsed h Q i u) (finProdFinEquiv (a,i))).1 -
    (origin Q i + u • velocity (Q i) a o)

def ev (h : ℝ) (Q : Fin n → Param d) (x : ℝ → Z) (i : Fin n) (a : Fin 2) (o : Bool) (u : ℝ) :=
  (x (elapsed h Q i u) (finProdFinEquiv (a,i))).2 - velocity (Q i) a o

theorem vel_sp (a : Fin 2) : velocity q a o = q.1.2 + pm a • sp q o := rfl

theorem ex_split (i : Fin n) (a : Fin 2) :
    ex h Q x i a o u =
      dx h Q W x i a u + ((W i u a).1 - u • pm a • sp (Q i) o) := by
  rw [ex,dx,fb,vel_sp,smul_add,boost]
  abel

theorem ev_split (i : Fin n) (a : Fin 2) :
    ev h Q x i a o u =
      dv h Q W x i a u + ((W i u a).2 - pm a • sp (Q i) o) := by
  rw [ev,dv,vel_sp,boost]
  abel

include H F in
theorem ex_orig (i : Fin n) (a : Fin 2) (ht : |t| = h) :
    ex h Q x i a (decide (0 ≤ t)) (t-shift h Q i) =
    (x t (finProdFinEquiv (a,i))).1 - broken h (Q i) a t := by
  have he := (ray_end H F ht i).side H.hh
  simp only [sub_nonneg] at he
  rw [ex,elapsed,sub_add_cancel,←he]
  rfl

theorem ev_orig (i : Fin n) (a : Fin 2) (t : ℝ) :
    ev h Q x i a (decide (0 ≤ t)) (t-shift h Q i) =
    (x t (finProdFinEquiv (a,i))).2 - velocity (Q i) a (decide (0 ≤ t)) := by
  rw [ev,elapsed,sub_add_cancel]

