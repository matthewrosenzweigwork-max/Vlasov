module
public import KineticRiesz.Ext.KRTraj.Radius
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


open KineticRiesz.Impl.LaneG.FailEnt

theorem mixed_core {G : P → P} (hG : Differentiable ℝ G) (R : ℝ)
    {D : ℝ≥0} (hD : LipschitzOnWith D (fderiv ℝ G) (closedBall 0 (R+c)))
    {x y u : P} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hu : ‖u‖ ≤ c) :
    ‖(G (x+u)-G x) - (G (y+u)-G y)‖ ≤ ↑D * ‖x-y‖ * ‖u‖ := by
  let F (p : P) := G (x+p) - G (y+p)
  have hb (p : P) (hp : p ∈ closedBall 0 c) :
      HasFDerivAt F (fderiv ℝ G (x+p) - fderiv ℝ G (y+p)) p :=
    ((hG (x+p)).hasFDerivAt.comp p ((hasFDerivAt_id p).const_add x)).sub
      ((hG (y+p)).hasFDerivAt.comp p ((hasFDerivAt_id p).const_add y))
  have hd (p : P) (hp : p ∈ closedBall 0 c) : ‖fderiv ℝ F p‖ ≤ ↑D * ‖x-y‖ := by
    rw [(hb p hp).fderiv]
    rw [mem_closedBall, dist_zero_right] at hp
    have ha (z : P) (hz : ‖z‖ ≤ R) : z+p ∈ closedBall 0 (R+c) :=
      mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add hz hp))
    simpa using hD.norm_sub_le (ha x hx) (ha y hy)
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (fun p hp => (hb p hp).differentiableAt)
    hd (convex_closedBall _ _) (mem_closedBall_self (norm_nonneg u |>.trans hu))
    (mem_closedBall_zero_iff.mpr hu)
  rw [sub_sub_sub_comm]
  simpa [F] using hm

def Mixed (d : ℕ) (s c R D : ℝ) : Prop :=
  ∀ x y u : Pos d, 2*c ≤ ‖x‖ → 2*c ≤ ‖y‖ → ‖x‖ ≤ R → ‖y‖ ≤ R → ‖u‖ ≤ c →
    ‖(rieszForce s (x+u)-rieszForce s x) - (rieszForce s (y+u)-rieszForce s y)‖ ≤
      D * ‖x-y‖ * ‖u‖

theorem mixed_exists (d : ℕ) (s c R : ℝ) (hc : 0 < c) : ∃ D, 0 ≤ D ∧ Mixed d s c R D := by
  let S : Set (Pos d) := closedBall 0 (R+c) ∩ {p | c ≤ ‖p‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hS' : S ⊆ {0}ᶜ := fun x hx => norm_pos_iff.mp (hc.trans_le hx.2)
  obtain ⟨G,hG,_,T,_,hST,_,he⟩ := exists_cutField isOpen_compl_singleton
    (KineticRiesz.Impl.LaneG.Failure.contDiffOn_rieszForce s) hS hS'
  have hG2 : ContDiff ℝ 2 G := (hG.1 0).of_le (by norm_cast)
  obtain ⟨D,hD⟩ := (hG2.fderiv_right (m := 1) (by norm_num)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_closedBall (0 : Pos d) (R+c)) (isCompact_closedBall _ _)
  refine ⟨D,D.coe_nonneg,?_⟩
  intro x y u hx hy hxr hyr hu
  have hm (z : Pos d) (hz : 2*c ≤ ‖z‖) (hzr : ‖z‖ ≤ R) : z ∈ T ∧ z+u ∈ T := by
    constructor <;> apply hST
    · exact ⟨mem_closedBall_zero_iff.mpr (by linarith),by change c ≤ ‖z‖; linarith⟩
    · refine ⟨mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add hzr hu)),?_⟩
      change c ≤ ‖z+u‖
      have := norm_sub_le (z+u) u
      rw [add_sub_cancel_right] at this
      linarith
  rw [← he (hm x hx hxr).1,← he (hm x hx hxr).2,← he (hm y hy hyr).1,← he (hm y hy hyr).2]
  exact mixed_core (hG2.differentiable (by norm_num)) _ hD hxr hyr hu

theorem negpow (s : ℝ) {r : ℝ} (hr : 0 < r) (x : P) :
    rieszForce s (r • x) = r^(-(s+1)) • rieszForce s x := by
  simp only [rieszForce,norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg x),smul_smul]
  rw [mul_inv]
  congr 1
  have h : r^(-(s+2)) * r = r^(-(s+1)) := by rw [← Real.rpow_add_one hr.ne']; ring_nf
  rw [← Real.rpow_neg hr.le,←h]
  ring

theorem Mixed.rescale {D r : ℝ} (M : Mixed d s c R D) (hr : 0 < r)
    {x y u : P} (hx : 2*c*r ≤ ‖x‖) (hy : 2*c*r ≤ ‖y‖)
    (hxr : ‖x‖ ≤ R*r) (hyr : ‖y‖ ≤ R*r) (hu : ‖u‖ ≤ c*r) :
    ‖(rieszForce s (x+u)-rieszForce s x) - (rieszForce s (y+u)-rieszForce s y)‖ ≤
      D * r^(-(s+3)) * ‖x-y‖ * ‖u‖ := by
  have hn (z : P) : ‖r⁻¹ • z‖ = r⁻¹ * ‖z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hm := M (r⁻¹ • x) (r⁻¹ • y) (r⁻¹ • u)
    (by rw [hn, le_inv_mul_iff₀ hr,mul_comm]; exact hx)
    (by rw [hn, le_inv_mul_iff₀ hr,mul_comm]; exact hy)
    (by rw [hn, inv_mul_le_iff₀ hr,mul_comm]; exact hxr)
    (by rw [hn, inv_mul_le_iff₀ hr,mul_comm]; exact hyr)
    (by rw [hn, inv_mul_le_iff₀ hr,mul_comm]; exact hu)
  rw [← smul_add,← smul_add,← smul_sub r⁻¹ x y,hn,hn] at hm
  have he (z : P) : rieszForce s z = r^(-(s+1)) • rieszForce s (r⁻¹ • z) := by
    rw [←negpow s hr,smul_inv_smul₀ hr.ne']
  rw [he (x+u), he (y+u), he x, he y, ←smul_sub,←smul_sub,←smul_sub,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  rw [show r^(-(s+3)) = r^(-(s+1))*r⁻¹*r⁻¹ by
    rw [← Real.rpow_neg_one r,←Real.rpow_add hr,←Real.rpow_add hr];ring_nf]
  ring

