module
public import KineticRiesz.Ext.KRTraj.Motion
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


structure Motion (s lam h B R c K ℓ A : ℝ) (τ : Fin n → ℝ)
    (g x : ℝ → Config d (2*n)) : Prop where
  htube : ∀ t ∈ Icc (-h) h, Tube h B R c ℓ τ t (x t)
  hode : ∀ t ∈ Icc (-h) h, HasDerivAt x (odeField s lam (x t)) t
  hsol : IsCFSolutionIcc (odeField s lam) (-h) h (x 0) x
  hstart : ∀ j : Fin (2*n), x (τ (grpOf j)) j = g (τ (grpOf j)) j
  hx : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ 2*A*Real.exp (K/2)*(t-τ (grpOf j))^2
  hv : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).2 - (g t j).2‖ ≤ 2*A*Real.exp (K/2)*|t-τ (grpOf j)|

include H G in
theorem exists_motion :
    ∃ x : ℝ → Z, Motion s lam h B R c K ℓ A τ g x := by
  obtain ⟨W,hW,hF⟩ := curve_exists H G
  let σ : J → ℝ := τ ∘ grpOf
  let vx := vc H.hh.le K ℓ σ W
  let px := xc H.hh.le K ℓ σ W
  let x : ℝ → Z := fun t j => ((g t j).1 + px j t, (g t j).2 + vx j t)
  have hx (t) (j : J) : ‖(x t j).1 - (g t j).1‖ ≤ 2*A * scale K ℓ (t-τ (grpOf j)) := by
    change ‖(g t j).1 + px j t - (g t j).1‖ ≤ _
    rw [add_sub_cancel_left]
    exact (xc_bound H.hh.le H.hK H.hl σ W j t).trans
      (mul_le_mul_of_nonneg_right hW (scale_nonneg _ _ _))
  have htube : ∀ t ∈ Icc (-h) h, Tube h B R c ℓ τ t (x t) := fun t ht => inTube H G ht (hx t)
  have hode : ∀ t ∈ Icc (-h) h, HasDerivAt x (odeField s lam (x t)) t := by
    intro t ht
    refine hasDerivAt_pi.mpr fun j => ?_
    have hig := hasDerivAt_pi.mp (G.hg t) j
    have hp := der_prim (σ j) (vc_cont H.hh.le K H.hl σ W j) t
    have hv := der_prim (σ j) (acc_cont H.hh.le K H.hl σ W j) t
    have hix : HasDerivAt (fun u => (g u j).1) (g t j).2 t := hig.fst
    have hiv : HasDerivAt (fun u => (g u j).2) (intField s lam (g t) j).2 t := hig.snd
    have hz := HasDerivAt.prodMk (hix.add hp) (hiv.add hv)
    apply hz.congr_deriv
    refine Prod.ext ?_ ?_
    · rw [odeField_fst]
    · have e : acc H.hh.le K ℓ σ W j t =
          (odeField s lam (x t) j).2 - (intField s lam (g t) j).2 := hF j t ht
      dsimp only
      rw [e,add_sub_cancel]

  refine ⟨x, htube, hode, ⟨rfl, fun t ht => cf H (htube t ht), fun t ht =>
    (hode t ht).hasDerivWithinAt⟩, ?_, ?_, ?_⟩
  · intro j
    change ((g (σ j) j).1 + px j (σ j), (g (σ j) j).2 + vx j (σ j)) = g (σ j) j
    simp [px,vx,xc,vc]
  · intro t _ j
    refine (hx t j).trans ?_
    unfold scale
    rw [mul_comm ((t - τ (grpOf j)) ^ 2), mul_assoc (2*A) (Real.exp (K/2))]
    have ha := H.hA
    gcongr
    exact barrierPhi_le H.hK H.hl _
  · intro t _ j
    change ‖(g t j).2 + vx j t - (g t j).2‖ ≤ _
    rw [add_sub_cancel_left]
    refine (vc_bound H.hh.le H.hK H.hl σ W j t).trans ?_
    rw [mul_comm |t-σ j|, mul_assoc (2*A) (Real.exp (K/2))]
    have ha := H.hA
    change _ ≤ 2*A*(Real.exp (K/2)*|t-σ j|)
    gcongr
    exact barrierPhi_le H.hK H.hl _

def shifted (C Q : Fin n → P) (w : Fin n → ℝ → Config d 2) (τ : Fin n → ℝ) (t : ℝ) (j : J) :
    Phase d := grpConfig C Q w (t-τ (grpOf j)) j

theorem shifted_der {C Q : Fin n → P} {w : Fin n → ℝ → Config d 2}
    (hw : ∀ i, IsGroupOrbit s (lam / (2*n : ℕ)) (w i)) (t : ℝ) :
    HasDerivAt (shifted C Q w τ) (intField s lam (shifted C Q w τ t)) t := by
  refine hasDerivAt_pi.mpr fun j => ?_
  have h := (hasDerivAt_pi.mp (grpConfig_hasDerivAt (C := C) («P» := Q) hw (t-τ (grpOf j))) j).scomp t
    ((hasDerivAt_id' t).sub_const (τ (grpOf j)))
  apply h.congr_deriv
  simp only [smul_eq_mul,mul_one,one_smul, intField, intForce, shifted]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2.2]

