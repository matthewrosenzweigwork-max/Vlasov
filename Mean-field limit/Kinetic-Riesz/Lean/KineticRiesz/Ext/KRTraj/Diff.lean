module
public import KineticRiesz.Ext.KRTraj.Delta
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

def rel (W : Fin n → ℝ → Config d 2) (i : Fin n) (a b : Fin 2) (u : ℝ) :=
    (W i u a).1 - (W i u b).1

def dex (h : ℝ) (Q : Fin n → Param d) (W : Fin n → ℝ → Config d 2) (x : ℝ → Z)
    (i : Fin n) (a b : Fin 2) (u : ℝ) := dx h Q W x i a u - dx h Q W x i b u

def dev (s : ℝ) (y e : P) := rieszForce s (y+e) - rieszForce s y

include H F in
theorem rel_bounds (i : Fin n) {a b : Fin 2} (hn : a ≠ b) (u : ℝ) :
    2*c*(ℓ+|u|) ≤ ‖rel W i a b u‖ ∧ ‖rel W i a b u‖ ≤ 2*U*(ℓ+|u|) := by
  constructor
  · have hm := (F.hw i).hr u
    have hl : ‖(W i u 0).1 - -(W i u 0).1‖ = 2 * ‖(W i u 0).1‖ := by
      rw [sub_neg_eq_add,← two_smul ℝ,norm_smul]
      norm_num
    rw [rel, ((F.hw i).hasym u a).1, ((F.hw i).hasym u b).1]
    rcases fin_two_cases a with rfl|rfl <;> rcases fin_two_cases b with rfl|rfl
    · exact (hn rfl).elim
    · simp only [pm, ite_eq_left, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),one_smul,neg_one_smul]
      linarith
    · simp only [pm, ite_eq_left, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),one_smul,neg_one_smul]
      rw [norm_sub_rev]
      linarith
    · exact (hn rfl).elim
  · exact (norm_sub_le _ _).trans (by linarith [W_le (F.hw i) a u,W_le (F.hw i) b u])

include H F F' Jd in
theorem rel_diff (i : Fin n) (a b : Fin 2) (u : ℝ) :
    ‖rel W i a b u - rel W' i a b u‖ ≤ 2*stab s lam c*D*(ℓ+|u|) := by
  have hm := pair_posdiff H.hs H.hlam H.hc H.hl (F.hw i) (F'.hw i) Jd.hD (Jd.hx i) (Jd.hv i) u
  rw [rel,rel,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith [hm a,hm b])

theorem ratio_small {r : ℝ} (hs : 0 < s) (hl : 0 < ℓ) (hr : r = ℓ+|u|) :
    ℓ^s * r^(-(s+3))*r*u^2 ≤ 1 := by
  have hp : 0 < r := by rw [hr]; positivity
  have hsq : u^2 ≤ r^2 := by
    rw [← sq_abs u,hr]
    gcongr; linarith
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_
  have h1 : r^(-(s+3))*r*r^2 = r^(-s) := by
    rw [← Real.rpow_add_one hp.ne',←Real.rpow_two r,←Real.rpow_add hp];ring_nf
  rw [mul_assoc, mul_assoc, ←mul_assoc (r^(-(s+3))), h1,Real.rpow_neg hp.le,←div_eq_mul_inv,←Real.div_rpow hl.le hp.le]
  exact Real.rpow_le_one (by positivity) ((div_le_one hp).mpr (by rw [hr];linarith [abs_nonneg u])) hs.le

theorem mixed_numeric (hs : 0 < s) (hl : 0 < ℓ) (hlam : 0 < lam) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (u : ℝ) :
    (lam / (2*n : ℕ)) * (C * (ℓ+|u|)^(-(s+3)) * (2*stab s lam c*D*(ℓ+|u|)) *
       (2 * amp A K * u^2)) ≤ 4*lam*C*stab s lam c*amp A K*D := by
  have h1 := ratio_small (u := u) hs hl rfl
  have hm := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 4*lam*C*stab s lam c*amp A K*D by unfold amp stab; positivity)
  rw [hl',mul_one] at hm
  refine le_trans (le_of_eq ?_) hm
  rw [div_eq_mul_inv];ring

def forceCost (s lam c C A K : ℝ) := 4*lam*C*stab s lam c*amp A K

include H F F' I' Jd in
theorem mixed_piece (hC : 0 ≤ C) (hM : Mixed d s c (2*U) C)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (i : Fin n) {a b : Fin 2} (hn : a ≠ b)
    (hu' : Good h Q' i u) :
    (lam / (2*n : ℕ)) *
      ‖dev s (rel W i a b u) (dex h Q' W' x' i a b u) -
       dev s (rel W' i a b u) (dex h Q' W' x' i a b u)‖ ≤ forceCost s lam c C A K * D := by
  have hl := H.hl
  have hχ : 0 ≤ lam / (2*n : ℕ) := div_nonneg H.hlam.le (by positivity)
  have hδ : 0 ≤ D := Jd.hD
  have hst : 0 < stab s lam c := by unfold stab; positivity
  obtain ⟨hx,hxr⟩ := rel_bounds H F i hn u
  obtain ⟨hy,hyr⟩ := rel_bounds H F' i hn u
  have hm := hM.rescale (by positivity : 0 < ℓ + |u|) hx hy hxr hyr (dx_small H F' I' i a b hu')
  refine (mul_le_mul_of_nonneg_left hm hχ).trans (le_trans ?_
    (mixed_numeric (c := c) (K := K) H.hs hl H.hlam hC H.hA Jd.hD hl' u))
  have he : ‖dex h Q' W' x' i a b u‖ ≤ 2 * amp A K * u ^ 2 :=
    (norm_sub_le _ _).trans (by linarith [dx_le I' i a hu',dx_le I' i b hu'])
  apply mul_le_mul_of_nonneg_left _ hχ
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rel_diff H F F' Jd i a b u) (by positivity)) he
    (norm_nonneg _) (by positivity)

