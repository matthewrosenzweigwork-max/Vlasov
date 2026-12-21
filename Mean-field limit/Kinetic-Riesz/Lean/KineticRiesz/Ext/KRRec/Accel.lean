module
public import KineticRiesz.Ext.KRRec.Force
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}


@[expose] def LocalBounds (s ℓ c S : ℝ) (τ : Fin n → ℝ) (t : ℝ) (X : Config d (2*n)) : Prop :=
  NoCollision X ∧ (∀ j, extSum s X j ≤ S) ∧ ∀ j k, k ≠ j → grpOf k = grpOf j →
    c * (ℓ + |t-τ (grpOf j)|) ≤ ‖(X j).1 - (X k).1‖

@[expose] def weight (ℓ : ℝ) (τ : Fin n → ℝ) (t : ℝ) (X : Config d (2*n)) :
    Config d (2*n) := fun j => ((rad ℓ (τ (grpOf j)) t)⁻¹ • (X j).1, (X j).2)

lemma pos_le {t : ℝ} {τ : Fin n → ℝ} (hℓ : 0 < ℓ)
    {X Y : Config d (2*n)} (h : ‖weight ℓ τ t X - weight ℓ τ t Y‖ ≤ 4*δ) (j : Fin (2*n)) :
    ‖(X j).1 - (Y j).1‖ ≤ 4*δ * rad ℓ (τ (grpOf j)) t := by
  have hw := (norm_fst_le _).trans
    ((norm_le_pi_norm (weight ℓ τ t X - weight ℓ τ t Y) j).trans h)
  have hr := rad_pos hℓ (τ (grpOf j)) t
  simp only [weight, Pi.sub_apply, Prod.fst_sub, ← smul_sub, norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div] at hw
  exact (div_le_iff₀ hr).mp hw

@[expose] def external (s lam h S : ℝ) (N : ℕ) := 48 * (s+3) * (lam / N) * h * S
@[expose] def total (s lam c : ℝ) := 8 + coeff s lam c

lemma external_nonneg (hs : 0 ≤ s) (hlam : 0 ≤ lam) (hh : 0 < h) (hS : 0 ≤ S) :
    0 ≤ external s lam h S N := by unfold external; positivity

lemma accel (hs : 0 ≤ s) (hlam : 0 ≤ lam) (hc : 0 < c) (hp : 0 < δ)
    (hh : 0 < h) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (hsmall : ((2*n:ℕ):ℝ)⁻¹ ≤ ℓ ^ s)
    {τ : Fin n → ℝ} (hτ : ∀ i, |τ i| ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h)
    {X Y : Config d (2*n)} (hx : LocalBounds s ℓ c S τ t X)
    (hy : LocalBounds s ℓ c S τ t Y) (hxy : ‖weight ℓ τ t X - weight ℓ τ t Y‖ ≤ 4*δ)
    (j : Fin (2*n)) :
    ‖(odeField s lam X j).2 - (odeField s lam Y j).2‖ ≤
      δ*coeff s lam c*(rad ℓ (τ (grpOf j)) t)⁻¹ + δ*external s lam h S (2*n) := by
  let r := rad ℓ (τ (grpOf j)) t
  have hr : 0 < r := rad_pos hℓ _ _
  have hd (i : Fin (2*n)) : ‖(X i).1 - (Y i).1‖ ≤ 12*h*δ := by
    have hri : rad ℓ (τ (grpOf i)) t ≤ 3*h := by
      linarith [rad_le hℓ (τ (grpOf i)) t, abs_sub t (τ (grpOf i)), hτ (grpOf i),
        show |t| ≤ h from abs_le.mpr ht]
    exact (pos_le hℓ hxy i).trans ((mul_le_mul_of_nonneg_left hri (by positivity)).trans_eq
      (by ring))
  have he := ext_le hs hh hp hx.1 hy.1 hd j (hx.2.1 j) (hy.2.1 j)
  have hi := intForce_sub_le hs X Y j (mul_pos hc hr) (show 0 ≤ 4*δ*r by positivity)
    (fun k hk hg => (mul_le_mul_of_nonneg_left (rad_le hℓ _ _) hc.le).trans (hx.2.2 j k hk hg))
    (fun k hk hg => (mul_le_mul_of_nonneg_left (rad_le hℓ _ _) hc.le).trans (hy.2.2 j k hk hg))
    (by
      intro k hk hg
      rw [sub_sub_sub_comm,two_mul]
      have hk' := pos_le hℓ hxy k
      rw [hg] at hk'
      exact (norm_sub_le _ _).trans (add_le_add (pos_le hℓ hxy j) hk'))
  rw [odeField_snd,odeField_snd,← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg hlam (Nat.cast_nonneg _)), add_sub_add_comm]
  have hmul : 0 ≤ lam / ((2*n:ℕ):ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hi he)) hmul).trans ?_
  rw [mul_add]
  norm_num only [Nat.cast_ofNat]
  apply add_le_add
  · exact int_le hs hlam hc hp hr
      (hsmall.trans (Real.rpow_le_rpow hℓ.le (ell_le_rad hℓ _ _) hs))
  · unfold external
    exact le_of_eq (by ring)

end KineticRiesz.Pro.Round.Recovery
