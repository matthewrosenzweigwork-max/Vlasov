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

include H in
theorem near_vel (hlh : ℓ ≤ h) (hU : 0 ≤ U) (hw : Pair s lam c ℓ U (2*n) q w)
    (i : Fin 2) (ht : h * loss s h ℓ ≤ |t|) :
    ‖(w t i).2 - pm i • sp q (decide (0 ≤ t))‖ ≤ err s lam c * U * loss s h ℓ := by
  rw [(hw.hasym t i).2,←smul_sub,norm_smul,Real.norm_eq_abs,abs_pm,one_mul]
  have hb := velocity_small H.hs H.hl H.hh hlh ht
  have he := mul_le_mul_of_nonneg_left hb (mul_nonneg (err_pos H.hs H.hlam H.hc).le hU)
  refine le_trans ?_ he
  by_cases h0 : 0 ≤ t
  · have hh' := arc_vel H.hs H.hlam H.hc H.hl hU hw.ap (zero_arc (d := d))
      (by simpa using hw.hu) (by simpa using hw.hv 0) h0
    simpa [h0,abs_of_nonneg h0] using hh'
  · have h0' := le_of_not_ge h0
    have hh' := arc_vel H.hs H.hlam H.hc H.hl hU hw.am (zero_arc (d := d))
      (by simpa using hw.hu) (by simpa using hw.hv 0) (neg_nonneg.mpr h0')
    simp only [sub_zero,neg_neg,neg_sub_neg,norm_sub_rev (sp q false)] at hh'
    simpa [h0,abs_of_nonpos h0'] using hh'

def res (s lam c U A K h ℓ : ℝ) :=
  coeff s lam c * U * loss s h ℓ + 4 * amp A K * h

include H F I

theorem abs_pos (a : Fin 2) (i : Fin n) (ht : t ∈ Icc (-h) h) :
    ‖(x t (finProdFinEquiv (a,i))).1 - broken h (Q i) a t‖ ≤ h * res s lam c U A K h ℓ := by
  have hu := shift_le (valid_shift H F) ht (finProdFinEquiv (a,i))
  rw [grpOf_apply] at hu
  have hm := near_pos H F.hlh F.hU (F.hw i) a hu
  simp only [sub_nonneg] at hm
  let j := finProdFinEquiv (a,i)
  have h₀ := I.hx t ht j
  have hz : ‖(reference h Q W t j).1 - broken h (Q i) a t‖ ≤ coeff s lam c * U * h * loss s h ℓ := by
    rw [ref_fst]
    refine le_trans (Eq.le ?_) hm
    congr 1
    simp only [broken,velocity,shift,pm,sp,smul_add]
    abel
  refine (norm_sub_le_norm_sub_add_norm_sub _ (reference h Q W t j).1 _).trans ?_
  refine (add_le_add h₀ hz).trans ?_
  dsimp only [j]
  rw [grpOf_apply]
  have hsq : (t - shift h Q i)^2 ≤ (2*h)^2 := by rw [←sq_abs]; gcongr
  have h1 := H.hA
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hsq
    (by positivity : 0 ≤ 2*A*Real.exp (K/2))) _) ?_
  unfold res amp; exact le_of_eq (by ring)

theorem abs_vel (a : Fin 2) (i : Fin n) (ht : |t| = h)
    (hloss : loss s h ℓ ≤ 1/2) :
    ‖(x t (finProdFinEquiv (a,i))).2 - velocity (Q i) a (decide (0 ≤ t))‖ ≤
      res s lam c U A K h ℓ := by
  have ht' := abs_le.mp ht.le
  have hu := shift_le (valid_shift H F) ht' (finProdFinEquiv (a,i))
  rw [grpOf_apply] at hu
  have h1 := abs_le.mp (valid_shift H F i)
  have hh := H.hh
  have h2 : h * loss s h ℓ ≤ |t-shift h Q i| := by
    rcases le_total 0 t with hg|hg
    · rw [abs_of_nonneg hg] at ht
      linarith [le_abs_self (t-shift h Q i),mul_le_mul_of_nonneg_left hloss hh.le]
    · rw [abs_of_nonpos hg] at ht
      linarith [neg_le_abs (t-shift h Q i),mul_le_mul_of_nonneg_left hloss hh.le]
  have he : (0 ≤ t-shift h Q i) ↔ 0 ≤ t := by
    rcases le_total 0 t with hg|hg
    · rw [abs_of_nonneg hg] at ht
      exact iff_of_true (by linarith) hg
    · rw [abs_of_nonpos hg] at ht
      exact iff_of_false (by linarith) (by linarith)
  have hm := near_vel H F.hlh F.hU (F.hw i) a h2
  simp only [he] at hm
  have ho := I.hv _ ht' (finProdFinEquiv (a,i))
  rw [grpOf_apply,ref_snd] at ho
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((Q i).1.2 + (W i (t-shift h Q i) a).2) _).trans ?_
  rw [velocity,add_sub_add_left_eq_sub]
  have ha := H.hA
  have hp := err_pos H.hs H.hlam H.hc
  have hU := F.hU
  have hL := (loss_bounds H.hs H.hl hh F.hlh).2.1
  refine (add_le_add ho hm).trans ?_
  unfold res coeff amp
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*A*Real.exp (K/2)),
    mul_nonneg (by positivity : 0 ≤ 1 + 2*err s lam c) (by positivity : 0 ≤ U * loss s h ℓ),
    show 0 ≤ A*Real.exp (K/2)*h by positivity]

#print axioms abs_pos
#print axioms abs_vel

