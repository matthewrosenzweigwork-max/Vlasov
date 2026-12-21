module
public import KineticRiesz.Ext.KRTraj.Ray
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

variable {o : Bool}

def accelCoef (s lam c : ℝ) := 2 * lam * c ^ (-(s+1))

theorem accel_inner {r E : ℝ} (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) (hl : 0 < ℓ)
    (hh : 0 < h) (hr : h/2 ≤ r) (hE : (ℓ/r)^s ≤ E) :
    lam * ℓ^s * (c*r)^(-(s+1)) ≤ accelCoef s lam c * E / h := by
  have hr' : 0 < r := by linarith
  have heq : lam * ℓ^s * (c*r)^(-(s+1)) =
      lam * c ^ (-(s+1)) * (ℓ/r)^s / r := by
    rw [Real.mul_rpow hc.le hr'.le,Real.div_rpow hl.le hr'.le,Real.rpow_neg hr'.le,
      Real.rpow_add_one hr'.ne']
    field_simp
  rw [heq,div_le_div_iff₀ hr' hh, accelCoef]
  have h1 := mul_le_mul hE (show h ≤ 2*r by linarith) hh.le (le_trans (by positivity) hE)
  linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam * c ^ (-(s+1)))]

include H F I in
theorem accel_ray (a : Fin 2) (i : Fin n) (hu : Good h Q i u) (hr : Ray h o u)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (hloss : loss s h ℓ ≤ 1/2) :
    ‖(odeField s lam (x (elapsed h Q i u)) (finProdFinEquiv (a,i))).2‖ ≤
      accelCoef s lam c * loss s h ℓ / h + A := by
  have h0 := I.htube _ hu
  have hh := H.hh
  have hl := H.hl
  have hc := H.hc
  have hs := H.hs
  have h1 := velocity_small hs hl hh F.hlh (show h * loss s h ℓ ≤ |u| by
    linarith [hr.lower,mul_le_mul_of_nonneg_left hloss hh.le])

  have hn : finProdFinEquiv (a,i) ≠ finProdFinEquiv (other a,i) :=
    fun e => other_ne a (congrArg Prod.fst (finProdFinEquiv.injective e))
  have hsep := h0.hsep _ _ hn (by rw [grpOf_apply,grpOf_apply])
  rw [grpOf_apply,el_sub] at hsep
  have hp : 0 < c * (ℓ+|u|) := by positivity
  have hz := norm_pos_iff.mp (hp.trans_le hsep)
  have hχ : 0 ≤ lam / (2*n : ℕ) := div_nonneg H.hlam.le (by positivity)
  rw [accel,smul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (ext_bound H h0 _))
  rw [norm_smul,Real.norm_of_nonneg hχ,p2_norm_rieszForce_eq s hz]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (z := -(s+1)) hp hsep (by linarith)) hχ).trans ?_
  rw [div_eq_mul_inv,←hl']
  exact accel_inner hs H.hlam hc hl hh (by linarith [hr.lower]) h1

