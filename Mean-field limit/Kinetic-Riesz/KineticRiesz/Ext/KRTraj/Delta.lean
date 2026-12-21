module
public import KineticRiesz.Ext.KRTraj.Free
public import KineticRiesz.Ext.KRTraj.Mixed
public import KineticRiesz.Ext.KRTraj.Posdiff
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

structure Delta (h ℓ D : ℝ) (Q Q' : Fin n → Param d) (W W' : Fin n → ℝ → Config d 2) : Prop where
  hD : 0 ≤ D
  hx : ∀ i, ‖(W i 0 0).1 - (W' i 0 0).1‖ ≤ ℓ*D
  hv : ∀ i, ‖(W i 0 0).2 - (W' i 0 0).2‖ ≤ D
  hc : ∀ i, ‖origin Q i - origin Q' i‖ ≤ h*D
  hp : ∀ i, ‖boost Q i - boost Q' i‖ ≤ D
  ht : ∀ i, |shift h Q i - shift h Q' i| ≤ h*D

def elapsed (h : ℝ) (Q : Fin n → Param d) (i : Fin n) (u : ℝ) := u + shift h Q i

def Good (h : ℝ) (Q : Fin n → Param d) (i : Fin n) (u : ℝ) :=
  elapsed h Q i u ∈ Icc (-h) h

def fb (h : ℝ) (Q : Fin n → Param d) (W : Fin n → ℝ → Config d 2)
    (i : Fin n) (a : Fin 2) (u : ℝ) : P :=
  origin Q i + u • boost Q i + (W i u a).1

def dx (h : ℝ) (Q : Fin n → Param d) (W : Fin n → ℝ → Config d 2)
    (x : ℝ → Z) (i : Fin n) (a : Fin 2) (u : ℝ) : P :=
  (x (elapsed h Q i u) (finProdFinEquiv (a,i))).1 - fb h Q W i a u

def dv (h : ℝ) (Q : Fin n → Param d) (W : Fin n → ℝ → Config d 2)
    (x : ℝ → Z) (i : Fin n) (a : Fin 2) (u : ℝ) : P :=
  (x (elapsed h Q i u) (finProdFinEquiv (a,i))).2 - (boost Q i + (W i u a).2)

def amp (A K : ℝ) := 2*A*Real.exp (K/2)

theorem el_sub (i : Fin n) : elapsed h Q i u - shift h Q i = u := add_sub_cancel_right _ _

include I in
theorem dx_le (i : Fin n) (a : Fin 2) (hu : Good h Q i u) :
    ‖dx h Q W x i a u‖ ≤ amp A K * u^2 := by
  have hv := I.hx _ hu (finProdFinEquiv (a,i))
  rw [ref_fst,grpOf_apply,el_sub] at hv
  exact hv

include I in
theorem dv_le (i : Fin n) (a : Fin 2) (hu : Good h Q i u) :
    ‖dv h Q W x i a u‖ ≤ amp A K * |u| := by
  have hv := I.hv _ hu (finProdFinEquiv (a,i))
  rw [ref_snd,grpOf_apply,el_sub] at hv
  exact hv

include H F in
theorem elapsed_le (i : Fin n) (hu : Good h Q i u) : |u| ≤ 2*h := by
  have ht := shift_le (valid_shift H F) hu (finProdFinEquiv (0,i))
  rwa [grpOf_apply,el_sub] at ht

include H F I in
theorem dx_small (i : Fin n) (a b : Fin 2) (hu : Good h Q i u) :
    ‖dx h Q W x i a u - dx h Q W x i b u‖ ≤ c*(ℓ+|u|) := by
  have h1 := H.hA
  have hu' := elapsed_le H F i hu
  have hb : amp A K * |u| ≤ c/2 := by
    refine le_trans ?_ H.smC
    rw [amp,mul_right_comm]
    gcongr
  have h2 := mul_le_mul_of_nonneg_right hb (abs_nonneg u)
  rw [mul_assoc, ← sq, sq_abs] at h2
  exact (norm_sub_le _ _).trans (by linarith [dx_le I i a hu,dx_le I i b hu,mul_pos H.hc H.hl])

theorem W_le (hw : Pair s lam c ℓ U (2*n) q w) (a : Fin 2) (u : ℝ) :
    ‖(w u a).1‖ ≤ U * (ℓ+|u|) := by
  rw [(hw.hasym u a).1,norm_smul,Real.norm_eq_abs,abs_pm,one_mul]
  let f (t : ℝ) := (w t 0).1
  let f' (t : ℝ) := (w t 0).2
  have hd (t : ℝ) : HasDerivAt f (f' t) t := (pair_hasDerivAt hw.horb 0 1 (by decide) t).1
  have hm : ‖f u - f 0‖ ≤ U*|u| := by
    rcases le_total 0 u with ht|ht
    · rw [abs_of_nonneg ht]
      simpa using norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := u) (f' := f')
        (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hw.hv t) u ⟨ht, le_rfl⟩
    · rw [abs_of_nonpos ht,norm_sub_rev]
      simpa using norm_image_sub_le_of_norm_deriv_le_segment' (a := u) (b := 0) (f' := f')
        (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hw.hv t) 0 ⟨ht, le_rfl⟩
  change ‖f u‖ ≤ _
  have hf : ‖f 0‖ ≤ ℓ*U := hw.hu
  linarith [norm_le_norm_sub_add (f u) (f 0)]

