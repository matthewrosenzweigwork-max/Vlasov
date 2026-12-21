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

include H F F' Jd in
theorem asym_diff (i : Fin n) (a : Fin 2) (hr : Ray h o u)
    (hu : |u| ≤ 2*h) (hloss : loss s h ℓ ≤ 1/2) :
    ‖((W i u a).1 - u • pm a • sp (Q i) o) - ((W' i u a).1 - u • pm a • sp (Q' i) o)‖ ≤
        coeff s lam c * D * h * loss s h ℓ ∧
    ‖((W i u a).2 - pm a • sp (Q i) o) - ((W' i u a).2 - pm a • sp (Q' i) o)‖ ≤
        err s lam c * D * loss s h ℓ := by
  have hh := H.hh
  have he := velocity_small H.hs H.hl hh F.hlh (show h * loss s h ℓ ≤ |u| by
    linarith [hr.lower,mul_le_mul_of_nonneg_left hloss hh.le])
  have hσ := mul_le_mul_of_nonneg_left he (mul_nonneg (err_pos H.hs H.hlam H.hc).le Jd.hD)
  rw [((F.hw i).hasym u a).1,((F'.hw i).hasym u a).1,
      ((F.hw i).hasym u a).2,((F'.hw i).hasym u a).2,
      smul_comm u (pm a),smul_comm u (pm a)]
  simp only [←smul_sub,norm_smul,Real.norm_eq_abs,abs_pm,one_mul]
  rcases le_total 0 u with hp|hp
  · have ht := arc_poserr (x := fun u => (W i u 0).1) (x' := fun u => (W' i u 0).1)
      (v := fun u => (W i u 0).2) (v' := fun u => (W' i u 0).2)
      H.hs H.hlam H.hc H.hl Jd.hD (F.hw i).ap (F'.hw i).ap (Jd.hx i) (Jd.hv i) hp hh F.hlh
      ((le_abs_self u).trans hu)
    have hv := arc_vel H.hs H.hlam H.hc H.hl Jd.hD
      (F.hw i).ap (F'.hw i).ap (Jd.hx i) (Jd.hv i) hp
    have ho := hr.side hh
    simp only [hp,decide_true] at ho
    subst o
    rw [abs_of_nonneg hp] at hσ
    constructor
    · rw [sub_sub_sub_comm,←smul_sub]
      exact ht
    · rw [sub_sub_sub_comm]
      exact hv.trans hσ
  · have hv' : ‖-(W i (-0) 0).2 - -(W' i (-0) 0).2‖ ≤ D := by
      rw [neg_zero,neg_sub_neg,norm_sub_rev]
      exact Jd.hv i
    have ht := arc_poserr (x := fun u => (W i (-u) 0).1) (x' := fun u => (W' i (-u) 0).1)
      (v := fun u => -(W i (-u) 0).2) (v' := fun u => -(W' i (-u) 0).2)
      H.hs H.hlam H.hc H.hl Jd.hD (F.hw i).am (F'.hw i).am (by rw [neg_zero];exact Jd.hx i)
      hv' (neg_nonneg.mpr hp) hh F.hlh ((neg_le_abs u).trans hu)
    have hv := arc_vel H.hs H.hlam H.hc H.hl Jd.hD (F.hw i).am (F'.hw i).am
      (by rw [neg_zero];exact Jd.hx i) hv' (neg_nonneg.mpr hp)

    have ho := hr.side hh
    have hn : ¬0 ≤ u := by
      have hl := hr.lower
      rw [abs_of_nonpos hp] at hl
      linarith
    simp only [hn,decide_false] at ho
    subst o
    rw [abs_of_nonpos hp] at hσ
    constructor
    · rw [sub_sub_sub_comm,←smul_sub]
      rw [neg_neg,neg_sub_neg,neg_smul,←smul_neg,neg_sub] at ht
      exact ht
    · rw [sub_sub_sub_comm]
      rw [neg_neg,neg_sub_neg,neg_sub_neg,norm_sub_rev] at hv
      refine le_trans (le_of_eq ?_) (hv.trans hσ)
      congr 1
      abel

