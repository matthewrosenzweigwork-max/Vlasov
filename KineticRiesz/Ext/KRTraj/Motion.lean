module
public import KineticRiesz.Ext.KRTraj.Ext
public import KineticRiesz.Impl.LaneG.FailFlowCut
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


open KineticRiesz.Impl.LaneG.FailEnt

include H in
theorem inner_bound (hX : Tube h B R c ℓ τ t X) (hY : Tube h B R c ℓ τ t Y)
    (j : J) {D : ℝ} (hD : 0 ≤ D) (hx : ∀ k : J, grpOf k = grpOf j → ‖(X k).1 - (Y k).1‖ ≤ D) :
    ‖(lam / (2*n : ℕ)) • (intForce s X j - intForce s Y j)‖ ≤
      Mint s lam 2 (2*n) (2*c*(ℓ + |t-τ (grpOf j)|)) * D := by
  have hc := H.hc
  have hl := H.hl
  let r := c*(ℓ + |t-τ (grpOf j)|)
  have hr : 0 < r := by unfold r; positivity
  have hi := intForce_sub_le H.hs.le X Y j hr hD
    (fun k hk => hX.hsep j k hk.symm) (fun k hk => hY.hsep j k hk.symm)
    (fun k _ hg => by
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (by linarith [hx k hg, hx j rfl]))
  have hu : 0 ≤ lam / (2*n : ℕ) := div_nonneg H.hlam.le (by positivity)
  rw [norm_smul, Real.norm_of_nonneg hu]
  refine (mul_le_mul_of_nonneg_left hi hu).trans_eq ?_
  unfold Mint
  rw [show 2*c*(ℓ + |t-τ (grpOf j)|) / 2 = r by dsimp [r]; ring]
  ring

include H G in
theorem field_contraction (ht : t ∈ Icc (-h) h)
    (hX : Tube h B R c ℓ τ t X) (hY : Tube h B R c ℓ τ t Y)
    {D : ℝ} (hD : 0 ≤ D) (hv : ∀ k, ‖(X k).1 - (Y k).1‖ ≤ D * scale K ℓ (t-τ (grpOf k)))
    (j : J) :
    ‖(odeField s lam X j).2 - (odeField s lam Y j).2‖ ≤ wgt K ℓ (t-τ (grpOf j)) * (D/2) := by
  have hi := inner_bound H hX hY j (mul_nonneg hD (scale_nonneg K ℓ (t-τ (grpOf j))))
    (fun k hk => by rw [← hk]; exact hv k)
  have he := ext_diff H hX hY (D := D * ((2*h)^2 * Real.exp (K/2))) (by positivity)
    (fun k => (hv k).trans (mul_le_mul_of_nonneg_left (scale_le H.hK H.hl (shift_le G.ht ht k)) hD)) j
  rw [odeField_snd, odeField_snd, ← smul_sub, add_sub_add_comm, smul_add]
  refine (norm_add_le _ _).trans ((add_le_add hi he).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (weight_int H (t-τ (grpOf j))) hD,
    mul_le_mul_of_nonneg_right H.sml hD]

def plus (X : Z) (x : J → P) : Z := fun j => ((X j).1 + x j, (X j).2)

def rhs (s lam : ℝ) (g : ℝ → Z) (t : ℝ) (x : J → P) (j : J) : P :=
  (odeField s lam (plus (g t) x) j).2 - (intField s lam (g t) j).2

include H G in
theorem plus_tube (ht : t ∈ Icc (-h) h) {x : J → P}
    (hx : ∀ j, ‖x j‖ ≤ 2*A * scale K ℓ (t-τ (grpOf j))) :
    Tube h B R c ℓ τ t (plus (g t) x) := inTube H G ht (by simpa [plus])

include H G in
theorem ref_tube (ht : t ∈ Icc (-h) h) :
    Tube h B R c ℓ τ t (g t) := inTube H G ht (fun j => by
      rw [sub_self, norm_zero]; exact mul_nonneg (by linarith [H.hA]) (scale_nonneg _ _ _))

include H G in
theorem curve_exists :
    ∃ Y : Curve h J P, ‖Y‖ ≤ 2*A ∧ ∀ j, ∀ t ∈ Icc (-h) h,
      acc H.hh.le K ℓ (τ ∘ grpOf) Y j t = rhs s lam g t (fun k => xc H.hh.le K ℓ (τ ∘ grpOf) Y k t) j := by
  apply solve H.hh.le H.hK H.hl (by linarith [H.hA]) (rhs s lam g)
  · intro x hx hb j
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun t => (G.hg t).continuousAt
    have hp : Continuous (fun t => plus (g t) (x t)) := by unfold plus; fun_prop
    have ho := (contDiffOn_odeField_top (d := d) (N := 2*n) s lam (n := 1)).continuousOn.comp
      hp.continuousOn (fun t ht => cf H (plus_tube H G ht (hb t ht)))
    have hi := (contDiffOn_intField (d := d) (m := 2) (n := n) s lam (k := 1)).continuousOn.comp
      hg.continuousOn (fun t ht => noCollision_intNoColl (cf H (ref_tube H G ht)))
    exact ((continuous_apply j).comp_continuousOn ho).snd.sub ((continuous_apply j).comp_continuousOn hi).snd
  · intro t ht j
    have hp : plus (g t) 0 = g t := by funext k; simp [plus]
    rw [rhs, hp, odeField_snd, smul_add]
    simpa [intField] using ext_bound H (ref_tube H G ht) j
  · intro t ht x y hx hy D hD hd j
    rw [rhs,rhs,sub_sub_sub_cancel_right]
    exact field_contraction H G ht (plus_tube H G ht hx) (plus_tube H G ht hy) hD
      (fun k => by simpa [plus] using hd k) j

