module
public import KineticRiesz.Ext.KRTraj.Accel
public import KineticRiesz.Ext.KRTraj.Speed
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

variable {o : Bool}

include I in
theorem ev_der (i : Fin n) (a : Fin 2) (hu : Good h Q i u) (o : Bool) :
    HasDerivAt (ex h Q x i a o) (ev h Q x i a o u) u ∧
    HasDerivAt (ev h Q x i a o)
      (odeField s lam (x (elapsed h Q i u)) (finProdFinEquiv (a,i))).2 u := by
  let j := finProdFinEquiv (a,i)
  have hd : HasDerivAt (fun t => x (elapsed h Q i t) j)
      (odeField s lam (x (elapsed h Q i u)) j) u := by
    have hh : HasDerivAt (elapsed h Q i) 1 u := (hasDerivAt_id' u).add_const (shift h Q i)
    exact ((hasDerivAt_pi.mp (I.hode _ hu) j).scomp u hh).congr_deriv (one_smul ℝ _)
  have h1 := (ContinuousLinearMap.fst ℝ P P).hasFDerivAt.comp_hasDerivAt u hd
  have h2 := (ContinuousLinearMap.snd ℝ P P).hasFDerivAt.comp_hasDerivAt u hd
  have h3 : HasDerivAt (fun t : ℝ => origin Q i + t • velocity (Q i) a o)
      (velocity (Q i) a o) u := by
    simpa using (((hasDerivAt_id' u).smul_const (velocity (Q i) a o)).const_add (origin Q i))
  exact ⟨(h1.sub h3).congr_deriv
    (congrArg (· - velocity (Q i) a o) (odeField_fst s lam _ j)), h2.sub_const _⟩

include H F I in
theorem ev_bound (i : Fin n) (a : Fin 2) (hu : Good h Q i u) (hr : Ray h o u)
    (hloss : loss s h ℓ ≤ 1 / 2) :
    ‖ev h Q x i a o u‖ ≤ res s lam c U A K h ℓ := by
  have hh := H.hh
  have hv := near_vel H F.hlh F.hU (F.hw i) a (show h * loss s h ℓ ≤ |u| by
    linarith [hr.lower,mul_le_mul_of_nonneg_left hloss hh.le])

  rw [hr.side hh] at hv
  rw [ev_split (W := W)]
  refine (norm_add_le _ _).trans ((add_le_add (dv_le I i a hu) hv).trans ?_)
  have hA := H.hA
  have hU := F.hU
  have hp := err_pos H.hs H.hlam H.hc
  have hL := (loss_bounds H.hs H.hl hh F.hlh).2.1
  have ha : 0 ≤ amp A K := by unfold amp;positivity
  unfold res coeff
  linarith only [mul_le_mul_of_nonneg_left (elapsed_le H F i hu) ha,
     show 0 ≤ amp A K * h by positivity, show 0 ≤ (1 + 2*err s lam c)*U*loss s h ℓ by positivity]

theorem ray_segment (i : Fin n) (hu : Good h Q i u) (ht : Good h Q i t)
    (hr : Ray h o u) (hr' : Ray h o t) {r : ℝ} (hseg : r ∈ uIcc u t) :
    Good h Q i r ∧ Ray h o r := by
  unfold Ray at hr hr' ⊢
  simp only [Good,elapsed,mem_Icc] at hu ht ⊢
  rcases mem_uIcc.mp hseg with h1|h1 <;> split_ifs at hr hr' ⊢ <;>
    exact ⟨⟨by linarith [h1.1,h1.2],by linarith [h1.1,h1.2]⟩, by linarith [h1.1,h1.2]⟩

include H F I in
theorem moving (i : Fin n) (a : Fin 2) (hu : Good h Q i u) (ht : Good h Q i t)
    (hr : Ray h o u) (hr' : Ray h o t)
    (hl' : ℓ^s = ((2*n : ℕ) : ℝ)⁻¹) (hloss : loss s h ℓ ≤ 1 / 2) (hd : |u-t| ≤ h*D) :
    ‖ex h Q x i a o u - ex h Q x i a o t‖ ≤ res s lam c U A K h ℓ * (h*D) ∧
    ‖ev h Q x i a o u - ev h Q x i a o t‖ ≤ (accelCoef s lam c * loss s h ℓ + h*A) * D := by
  have hm := fun r (hr0 : r ∈ uIcc u t) => ray_segment i hu ht hr hr' hr0
  have ha := H.hA
  have hh := H.hh
  have hlam := H.hlam
  have hc := H.hc
  have hU := F.hU
  have hp := err_pos H.hs H.hlam hc
  have hL := (loss_bounds H.hs H.hl hh F.hlh).2.1
  constructor
  · refine (segment (f' := ev h Q x i a o) (fun r h1 => (ev_der I i a (hm _ h1).1 o).1)
      (fun r h1 => ev_bound H F I i a (hm _ h1).1 (hm _ h1).2 hloss)).trans ?_
    exact mul_le_mul_of_nonneg_left hd (by unfold res coeff amp; positivity)
  · refine (segment (f' := fun r =>
        (odeField s lam (x (elapsed h Q i r)) (finProdFinEquiv (a,i))).2)
      (fun r h1 => (ev_der I i a (hm _ h1).1 o).2)
      (fun r h1 => accel_ray H F I a i (hm _ h1).1 (hm _ h1).2 hl' hloss)).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by unfold accelCoef; positivity)).trans_eq ?_
    field_simp
    <;> ring

