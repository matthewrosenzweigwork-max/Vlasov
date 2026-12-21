module

public import KineticRiesz.Pro.ThMainIID
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

theorem gRad_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gRad s) (-(x ^ (-s-1))) x := by
  by_cases h : s = 0
  · subst s
    have h : gRad 0 = -Real.log := by ext; simp [gRad]
    rw [h, neg_zero, zero_sub, Real.rpow_neg hx.le, Real.rpow_one]
    exact (Real.hasDerivAt_log hx.ne').neg
  have he : gRad s = fun y => y^(-s)/s := by ext; simp [gRad,h]
  rw [he]
  convert ((Real.hasDerivAt_rpow_const (p := -s) (Or.inl hx.ne')).div_const s) using 1
  field_simp

theorem potTr_le (hs : 0 ≤ s) (hr : 0 < r) (hrL : r ≤ L)
    {x y : Pos d} (hx : ‖x‖ ≤ L) (hy : y ≠ 0) :
    gRad s (min (max ‖x‖ r) L) - rieszPotential s y ≤
      r ^ (-s-1) * ‖x-y‖ := by
  rw [min_eq_left (max_le hx hrL), rieszPotential_eq_gRad]
  let a := max ‖x‖ r
  have ha : r ≤ a := le_max_right _ _
  rcases le_or_gt ‖y‖ a with h|h
  · exact (sub_nonpos.2 (gRad_anti hs (norm_pos_iff.mpr hy) h)).trans (by positivity)
  have hd (t : ℝ) (ht : t ∈ Ici r) :
      HasDerivWithinAt (gRad s) (-(t ^ (-s-1))) (Ici r) t :=
    (gRad_deriv (hr.trans_le ht)).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Ici r) : ‖-(t ^ (-s-1))‖ ≤ r ^ (-s-1) := by
    rw [norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg (hr.le.trans ht) _)]
    exact Real.rpow_le_rpow_of_nonpos hr ht (by linarith)
  have hp := (convex_Ici r).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show ‖y‖ ∈ Ici r from ha.trans h.le) (show a ∈ Ici r from ha)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h.le)] at hp
  refine (le_abs_self _).trans (hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hd := norm_sub_norm_le y x
  rw [norm_sub_rev] at hd
  linarith [show ‖x‖ ≤ a from le_max_left _ _]

def trEnergy (s r L : ℝ) (X : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(X i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ pairs N, potTr s r L (X p.1, X p.2)

def sep (X Y : Config d N) : ℝ := (N : ℝ)⁻¹ * ∑ i, ‖X i - Y i‖
def vel (X Y : Config d N) : ℝ := (N : ℝ)⁻¹ * ∑ i, ‖(X i).2 - (Y i).2‖ ^ 2

theorem vel_error (v w : Pos d) :
    ‖v-w‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖w‖ ^ 2 + 2 * ‖w‖ * ‖v-w‖ := by
  have h := norm_add_le (v-w) w
  rw [sub_add_cancel] at h
  have hh := norm_sub_norm_le (v-w) (-w)
  rw [norm_neg, sub_neg_eq_add, sub_add_cancel] at hh
  have hs := sq_nonneg (‖v-w‖ - ‖w‖)
  have hp := norm_sub_norm_le w (w-v)
  rw [sub_sub_cancel, norm_sub_rev w v] at hp
  have hh' := sq_le_sq' (by linarith : -‖v‖ ≤ ‖v-w‖ - ‖w‖)
    (by linarith : ‖v-w‖ - ‖w‖ ≤ ‖v‖)
  linarith


theorem vel_energy (hs : 0 ≤ s) (hr : 0 < r) (hrL : r ≤ L) (hR : 0 ≤ R)
    (hRL : 2 * R ≤ L) (hN : 0 < N) {X Y : Config d N}
    (hx : ∀ i, ‖X i‖ ≤ R) (hy : NoCollision Y) :
    vel Y X ≤ 2 * (particleEnergy s Y - trEnergy s r L X) +
      (2*R + 4*r^(-s-1)) * sep Y X := by
  let B := r ^ (-s-1)
  have hb : 0 ≤ B := by unfold B; positivity
  let D := fun i => ‖Y i - X i‖
  have hkin :
      (∑ i, ‖(Y i).2 - (X i).2‖ ^ 2) ≤
      (∑ i, ‖(Y i).2‖ ^ 2) - (∑ i, ‖(X i).2‖ ^ 2) + 2 * R * ∑ i, D i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (vel_error _ _).trans
      (add_le_add le_rfl (mul_le_mul (by gcongr; exact (norm_snd_le _).trans (hx i))
        (norm_snd_le (Y i - X i)) (by positivity) (by positivity)))
  have hpot :
      (∑ p ∈ pairs N, potTr s r L (X p.1, X p.2)) -
        (∑ p ∈ pairs N, rieszPotential s ((Y p.1).1 - (Y p.2).1)) ≤
      B * (2 * (N:ℝ) * (∑ i, D i)) := by
    rw [← Finset.sum_sub_distrib]
    have haux : (∑ p ∈ pairs N, (D p.1 + D p.2)) ≤ 2 * (N:ℝ) * (∑ i, D i) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (pairs N))
        (fun p _ _ => show 0 ≤ D p.1 + D p.2 from add_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
      simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      exact le_of_eq (by ring)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left haux hb)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => (potTr_le hs hr hrL
      ((norm_sub_le _ _).trans (le_trans (add_le_add ((norm_fst_le _).trans (hx p.1))
        ((norm_fst_le _).trans (hx p.2))) (by linarith)))
      (sub_ne_zero.mpr (hy p.1 p.2 (Finset.mem_filter.mp hp).2.ne))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hb
    rw [show (X p.1).1 - (X p.2).1 - ((Y p.1).1 - (Y p.2).1) =
      (Y p.2 - X p.2).1 - (Y p.1 - X p.1).1 by simp; abel]
    rw [norm_sub_rev]
    exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le _) (norm_fst_le _))
  have hn : 0 < (N : ℝ) := by positivity
  unfold vel particleEnergy trEnergy sep
  unfold B D pairs at hpot
  unfold D at hkin
  unfold pairs
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hkin hn.le, hpot]

#print axioms vel_energy

