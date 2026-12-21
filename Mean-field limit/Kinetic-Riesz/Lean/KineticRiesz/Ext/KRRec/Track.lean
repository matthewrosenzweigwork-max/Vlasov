module
public import KineticRiesz.Ext.KRRec.Weighted
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

variable {K : ℕ} {τ : Fin n → ℝ} {X Y : ℝ → Config d (2*n)}
structure System (s lam ℓ h c S : ℝ) (n K : ℕ) : Prop where
  hs : 0 ≤ s
  hlam : 0 ≤ lam
  hc : 0 < c
  hS : 0 ≤ S
  hh : 0 < h
  h1 : h ≤ 1
  hℓ : 0 < ℓ
  hℓh : ℓ ≤ h
  hsmall : ((2*n:ℕ):ℝ)⁻¹ ≤ ℓ ^ s
  hU : h * external s lam h S (2*n) ≤ 1
  hk : total s lam c * (2 * Real.log (1 + 4*h/ℓ) + 2) < K

structure Track (s lam ℓ h c S : ℝ) (τ : Fin n → ℝ) (X : ℝ → Config d (2*n)) : Prop where
  hτ : ∀ i, |τ i| ≤ h
  bounds : ∀ t ∈ Icc (-h) h, LocalBounds s ℓ c S τ t (X t)
  ode : ∀ t ∈ Icc (-h) h, HasDerivWithinAt X (odeField s lam (X t)) (Icc (-h) h) t

@[expose] def path (ℓ : ℝ) (τ : Fin n → ℝ) (X : ℝ → Config d (2*n)) (t : ℝ) :=
  weight ℓ τ t (X t)

@[expose] def stamp (s lam ℓ h c S : ℝ) (τ : Fin n → ℝ) (j : Fin (2*n)) :=
  clock h ℓ (τ (grpOf j)) (external s lam h S (2*n)) (total s lam c)
  
@[expose] def marks (s lam ℓ h c S δ : ℝ) (τ : Fin n → ℝ) (X : ℝ → Config d (2*n)) (K : ℕ) :=
  encode (-h) h δ (stamp s lam ℓ h c S τ) (path ℓ τ X) K


lemma Track.cont (hx : Track s lam ℓ h c S τ X) (hℓ : 0 < ℓ) :
    ContinuousOn (path ℓ τ X) (Icc (-h) h) :=
  fun t ht => by
    have h : HasDerivWithinAt (path ℓ τ X) (wD s lam ℓ τ t (X t)) (Icc (-h) h) t :=
      hasDerivWithinAt_pi.mpr (weight_deriv hℓ τ (hx.ode t ht))
    exact h.continuousWithinAt

theorem track_bound (hd : 0 < d) (hp : 0 < δ) (sys : System s lam ℓ h c S n K)
    (hx : Track s lam ℓ h c S τ X) (hy : Track s lam ℓ h c S τ Y)
    (ha : ‖path ℓ τ X (-h) - path ℓ τ Y (-h)‖ ≤ δ)
    (hm : marks s lam ℓ h c S δ τ X K = marks s lam ℓ h c S δ τ Y K) :
    ∀ t ∈ Icc (-h) h, ‖path ℓ τ X t - path ℓ τ Y t‖ < 4 * δ := by
  have he := external_nonneg (N:=2*n) sys.hs sys.hlam sys.hh sys.hS
  have hc : 0 < total s lam c := by
    unfold total; linarith [coeff_nonneg sys.hs sys.hlam sys.hc]
  refine decode hd hp ((hx.cont sys.hℓ).sub (hy.cont sys.hℓ)) ha
    (stamp s lam ℓ h c S τ) (fun i => rate ℓ (τ (grpOf i)) (external s lam h S (2*n))
      (total s lam c))
    (fun _ => (clock_mono sys.hℓ he hc).strictMonoOn _)
    (fun _ => clock_zero) (fun i =>
      (clock_end sys.hℓ sys.hh (hx.hτ (grpOf i)) hc sys.hU).trans_lt sys.hk)
    (fun _ => clock_deriv sys.hℓ _ _ _ _)
    (fun i t => wD s lam ℓ τ t (X t) i - wD s lam ℓ τ t (Y t) i) ?_ ?_ hm
  · intro i t ht
    have ha := Ico_subset_Icc_self ht
    exact ((weight_deriv sys.hℓ τ (hx.ode t ha) i).sub
      (weight_deriv sys.hℓ τ (hy.ode t ha) i)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · intro i t ht hdif
    have ha := Ico_subset_Icc_self ht
    exact wD_le sys.hs sys.hlam sys.hc hp sys.hS sys.hh sys.hℓ sys.hℓh sys.hsmall
      hx.hτ ha (hx.bounds t ha) (hy.bounds t ha) hdif i

@[expose] def frozen (τ : Fin n → ℝ) (X : ℝ → Config d (2*n)) : Config d (2*n) :=
  fun j => X (τ (grpOf j)) j

theorem recover (hd : 0 < d) (hp : 0 < δ) (sys : System s lam ℓ h c S n K)
    (hx : Track s lam ℓ h c S τ X) (hy : Track s lam ℓ h c S τ Y)
    (ha : ‖X (-h) - Y (-h)‖ ≤ δ * ℓ)
    (hm : marks s lam ℓ h c S δ τ X K = marks s lam ℓ h c S δ τ Y K) :
    ‖frozen τ X - frozen τ Y‖ ≤ 4 * δ := by
  have h0 : ‖path ℓ τ X (-h) - path ℓ τ Y (-h)‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg hp.le).mpr fun j => ?_
    have hv := (norm_le_pi_norm _ j).trans ha
    have hr := rad_pos sys.hℓ (τ (grpOf j)) (-h)
    rw [Prod.norm_def]
    apply max_le
    · simp only [path,weight,Pi.sub_apply,Prod.fst_sub,← smul_sub,norm_smul,
        Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div]
      exact (div_le_iff₀ hr).mpr (((norm_fst_le _).trans hv).trans
        (mul_le_mul_of_nonneg_left (ell_le_rad sys.hℓ _ _) hp.le))
    · exact ((norm_snd_le _).trans hv).trans (mul_le_of_le_one_right hp.le
        (sys.hℓh.trans sys.h1))
  have h := track_bound hd hp sys hx hy h0 hm
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4*δ)).mpr fun j => ?_
  have hb := (h (τ (grpOf j)) (abs_le.mp (hx.hτ _))).le
  rw [Prod.norm_def]
  refine max_le ((pos_le sys.hℓ hb j).trans ?_) ((norm_snd_le ((path ℓ τ X (τ (grpOf j)) - path ℓ τ Y (τ (grpOf j))) j)).trans
    ((norm_le_pi_norm (path ℓ τ X (τ (grpOf j)) - path ℓ τ Y (τ (grpOf j))) j).trans hb))
  exact mul_le_of_le_one_right (by positivity) ((rad_le sys.hℓ _ _).trans
    (by simpa using sys.hℓh.trans sys.h1))

end KineticRiesz.Pro.Round.Recovery


