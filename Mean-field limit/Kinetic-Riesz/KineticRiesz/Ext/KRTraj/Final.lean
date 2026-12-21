module
public import KineticRiesz.Ext.KRTraj.Sum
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

include H F I in
theorem to_end (i : Fin n) (a : Fin 2) (ht : |t| = h) (hu : Good h Q i u)
    (hr : Ray h (decide (0 ≤ t)) u)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (hloss : loss s h ℓ ≤ 1/2)
    (hD : 0 ≤ D) (hd : |t-shift h Q i-u| ≤ h*D) :
    ‖((x t (finProdFinEquiv (a,i))).1 - broken h (Q i) a t) -
          ex h Q x i a (decide (0 ≤ t)) u‖ ≤
        h * (moveCoeff s lam c U K * (loss s h ℓ + h*A + h^2*L) * D) ∧
    ‖((x t (finProdFinEquiv (a,i))).2 - velocity (Q i) a (decide (0 ≤ t))) -
          ev h Q x i a (decide (0 ≤ t)) u‖ ≤
        moveCoeff s lam c U K * (loss s h ℓ + h*A + h^2*L) * D := by
  have hu' : Good h Q i (t-shift h Q i) := by
    rw [Good,elapsed,sub_add_cancel]
    exact abs_le.mp ht.le
  rw [←ex_orig H F i a ht,←ev_orig i a t]
  obtain ⟨h1,h2⟩ := moving H F I i a hu' hu (ray_end H F ht i) hr hl' hloss hd
  obtain ⟨h3,h4⟩ := error_totals H F
  exact ⟨h1.trans ((mul_le_mul_of_nonneg_right h3 (mul_nonneg H.hh.le hD)).trans_eq (by ring)),
    h2.trans (mul_le_mul_of_nonneg_right h4 hD)⟩

variable (hC : 0 ≤ C) (hM : Mixed d s c (2*U) C)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹)
include H F F' I I' Jd hC hM hl' in
theorem endpoint_lip (a : Fin 2) (i : Fin n) (ht : |t| = h)
    (hloss : loss s h ℓ ≤ 1/2) :
    ‖((x t (finProdFinEquiv (a,i))).1 - broken h (Q i) a t) -
      ((x' t (finProdFinEquiv (a,i))).1 - broken h (Q' i) a t)‖ ≤
      h * (modulus s lam c U V C K * (loss s h ℓ + h*A + h^2*L) * D) ∧
    ‖((x t (finProdFinEquiv (a,i))).2 - velocity (Q i) a (decide (0 ≤ t))) -
      ((x' t (finProdFinEquiv (a,i))).2 - velocity (Q' i) a (decide (0 ≤ t)))‖ ≤
      modulus s lam c U V C K * (loss s h ℓ + h*A + h^2*L) * D := by
  obtain ⟨u,hu,hu',he⟩ := common H F F' i (abs_le.mp ht.le)
  have hd : 0 ≤ h*D := mul_nonneg H.hh.le Jd.hD
  have hr : Ray h (decide (0 ≤ t)) u := by
    rcases he with e|e <;> rw [e]
    · exact ray_end H F ht i
    · exact ray_end H F' ht i
  have h1 : |t-shift h Q i-u| ≤ h*D := by
    rcases he with e|e
    · simpa [e] using hd
    · rw [e,sub_sub_sub_cancel_left,abs_sub_comm]
      exact Jd.ht i
  have h2 : |t-shift h Q' i-u| ≤ h*D := by
    rcases he with e|e
    · rw [e,sub_sub_sub_cancel_left]
      exact Jd.ht i
    · simpa [e] using hd
  have h3 := to_end H F I i a ht hu hr hl' hloss Jd.hD h1
  have h4 := to_end H F' I' i a ht hu' hr hl' hloss Jd.hD h2
  have h5 := asym_both H F F' I I' Jd hC hM hl' i a hu hu' hr hloss
  have h6 := total_bound H F Jd hC
  constructor
  · exact (transfer h3.1 h4.1 h5.1).trans (by
      linarith only [mul_le_mul_of_nonneg_left h6 H.hh.le])
  · refine (transfer h3.2 h4.2 h5.2).trans (le_trans ?_ h6)
    have hd' := Jd.hD
    have hp := err_pos H.hs H.hlam H.hc
    have hl := (loss_bounds H.hs H.hl H.hh F.hlh).2.1
    unfold coeff
    linarith only [show 0 ≤ (1 + 2*err s lam c) * D * loss s h ℓ by positivity]

#check endpoint_lip
#print axioms endpoint_lip

