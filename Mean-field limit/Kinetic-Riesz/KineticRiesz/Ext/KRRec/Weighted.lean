module
public import KineticRiesz.Ext.KRRec.Accel
public import KineticRiesz.Ext.KRRec.Sample
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}


@[expose] def wD (s lam ℓ : ℝ) (τ : Fin n → ℝ) (t : ℝ) (X : Config d (2*n))
    (j : Fin (2*n)) : Phase d :=
    let r := rad ℓ (τ (grpOf j)) t
    ((r⁻¹) • ((X j).2 - (radial ℓ (τ (grpOf j)) t) • (weight ℓ τ t X j).1),
      (odeField s lam X j).2)

lemma weight_deriv (hℓ : 0 < ℓ) {X : ℝ → Config d (2*n)}
    (τ : Fin n → ℝ) {t : ℝ} {R : Set ℝ} (hx : HasDerivWithinAt X (odeField s lam (X t)) R t)
    (j : Fin (2*n)) :
    HasDerivWithinAt (fun u => weight ℓ τ u (X u) j) (wD s lam ℓ τ t (X t) j) R t := by
  have hr := rad_pos hℓ (τ (grpOf j)) t
  have hj := hasDerivWithinAt_pi.mp hx j
  have hx' : HasDerivWithinAt (fun u => (X u j).1) (odeField s lam (X t) j).1 R t := hj.fst
  have hv' : HasDerivWithinAt (fun u => (X u j).2) (odeField s lam (X t) j).2 R t := hj.snd
  rw [odeField_fst] at hx'
  have h := ((rad_deriv hℓ (τ (grpOf j)) t).inv hr.ne').hasDerivWithinAt.smul hx'
  convert h.prodMk hv' using 1 <;> try rfl
  simp only [wD,weight,smul_sub,smul_smul]
  congr 1
  simp only [sub_eq_add_neg,← neg_smul]
  congr 1
  congr 1
  field_simp

lemma wD_le (hs : 0 ≤ s) (hlam : 0 ≤ lam) (hc : 0 < c) (hp : 0 < δ) (hS : 0 ≤ S)
    (hh : 0 < h) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (hsmall : ((2*n:ℕ):ℝ)⁻¹ ≤ ℓ ^ s)
    {τ : Fin n → ℝ} (hτ : ∀ i, |τ i| ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h)
    {X Y : Config d (2*n)} (hx : LocalBounds s ℓ c S τ t X)
    (hy : LocalBounds s ℓ c S τ t Y) (hxy : ‖weight ℓ τ t X - weight ℓ τ t Y‖ ≤ 4*δ)
    (j : Fin (2*n)) :
    ‖wD s lam ℓ τ t X j - wD s lam ℓ τ t Y j‖ ≤
      δ * rate ℓ (τ (grpOf j)) (external s lam h S (2*n)) (total s lam c) t := by

  have hw := (norm_le_pi_norm (weight ℓ τ t X - weight ℓ τ t Y) j).trans hxy
  have hp' := (norm_fst_le _).trans hw
  have hv : ‖(X j).2 - (Y j).2‖ ≤ 4*δ := (norm_snd_le _).trans hw
  have hr := inv_pos.mpr (rad_pos hℓ (τ (grpOf j)) t)
  have he := external_nonneg (N:=2*n) hs hlam hh hS
  have ht' := coeff_nonneg hs hlam hc
  have h8 : 8 + coeff s lam c ≥ 8 := by linarith
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub,wD,rate,total]
  apply max_le
  · rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      sub_sub_sub_comm,← smul_sub]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add hv (show _ ≤ 4*δ from ?_))) hr.le).trans ?_
    · rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul (radial_le hℓ _ _) hp' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [show 4*δ+4*δ = 8*δ by ring]
      calc _ = δ * (8 * (rad ℓ (τ (grpOf j)) t)⁻¹) := by ring
           _ ≤ _ := by gcongr <;> linarith
  · refine (accel hs hlam hc hp hh hℓ hℓh hsmall hτ ht hx hy hxy j).trans ?_
    rw [← mul_assoc, mul_add]
    apply add_le_add
    · gcongr <;> linarith
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le (by linarith)) he

end KineticRiesz.Pro.Round.Recovery

