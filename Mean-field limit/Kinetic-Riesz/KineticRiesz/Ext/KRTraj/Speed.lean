module
public import KineticRiesz.Ext.KRTraj.Rates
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

def spd (U V c : ℝ) := U + V + c

include F in
theorem boost_le (i : Fin n) : ‖boost Q i‖ ≤ V := by
  have h0 := F.hv i 0 true
  have h1 := F.hv i 1 true
  have ha := norm_add_le (velocity (Q i) 0 true) (velocity (Q i) 1 true)
  have he : velocity (Q i) 0 true + velocity (Q i) 1 true = (2 : ℝ) • boost Q i := by
    simp [velocity,boost,two_smul]
    <;> abel
  rw [he, norm_smul] at ha
  norm_num only [Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at ha
  linarith

include H F I in
theorem speed_bound (ht : t ∈ Icc (-h) h) (j : J) :
    ‖(x t j).2‖ ≤ spd U V c := by
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  let u := t-shift h Q i
  have hu := shift_le (valid_shift H F) ht (finProdFinEquiv (a,i))
  rw [grpOf_apply] at hu
  have h0 := I.hv _ ht (finProdFinEquiv (a,i))
  rw [ref_snd,grpOf_apply] at h0
  have hA := H.hA
  have h1 : ‖(W i u a).2‖ ≤ U := by
    rw [((F.hw i).hasym u a).2,norm_smul,Real.norm_eq_abs,abs_pm,one_mul]
    exact (F.hw i).hv u
  have h2 : 2*A*Real.exp (K/2)*|u| ≤ c/2 := by
    rw [mul_right_comm]
    refine le_trans ?_ H.smC
    gcongr
  refine (norm_le_norm_sub_add _ ((Q i).1.2 + (W i u a).2)).trans ?_
  have h3 : ‖(Q i).1.2‖ ≤ V := boost_le F i
  unfold spd
  linarith [H.hc,norm_add_le (Q i).1.2 (W i u a).2]

theorem segment {f f' : ℝ → P} {s t C : ℝ}
    (hd : ∀ r ∈ uIcc s t, HasDerivAt f (f' r) r)
    (hb : ∀ r ∈ uIcc s t, ‖f' r‖ ≤ C) :
    ‖f s - f t‖ ≤ C * |s-t| := by
  rcases le_total t s with he|he
  · rw [uIcc_comm,uIcc_of_le he] at hd hb
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact norm_image_sub_le_of_norm_deriv_le_segment' (a := t) (b := s) (f' := f')
      (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => hb u (Ico_subset_Icc_self hu)) s ⟨he,le_rfl⟩
  · rw [uIcc_of_le he] at hd hb
    rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact norm_image_sub_le_of_norm_deriv_le_segment' (a := s) (b := t) (f' := f')
      (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => hb u (Ico_subset_Icc_self hu)) t ⟨he,le_rfl⟩

include H F I in
theorem pos_move (ht : t ∈ Icc (-h) h) (hu : u ∈ Icc (-h) h) (j : J) :
    ‖(x t j).1 - (x u j).1‖ ≤ spd U V c * |t-u| := by
  have hr : uIcc t u ⊆ Icc (-h) h := uIcc_subset_Icc ht hu
  refine segment (s := t) (t := u) (f := fun t => (x t j).1) (f' := fun t => (x t j).2)
    (fun r h1 => ?_) (fun r h1 => speed_bound H F I (hr h1) j)
  rw [←odeField_fst s lam]
  exact (ContinuousLinearMap.fst ℝ P P).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_pi.mp (I.hode _ (hr h1)) j)

