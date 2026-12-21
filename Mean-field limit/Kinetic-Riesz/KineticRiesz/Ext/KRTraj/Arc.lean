module
public import KineticRiesz.Ext.KRTraj.Gron
public import KineticRiesz.Ext.KRTraj.Tail
public import KineticRiesz.Ext.KRTraj.Ext
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {d N : ℕ} {s lam h c ℓ D t : ℝ} {k : PairParam d} {w : ℝ → Config d 2}
local notation "P" => Pos d


def accPair (s lam ℓ : ℝ) (x : P) := ((2:ℝ)^(-s-1)*lam*ℓ^s) • rieszForce s x

def pairCoef (s lam c : ℝ) := (2:ℝ)^(-s-1)*lam*(s+3)*c^(-(s+2))

theorem coef_pos (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) :
    0 < pairCoef s lam c := by unfold pairCoef; positivity

theorem fsub (hs : 0 < s) {x y : P} {r : ℝ} (hr : 0 < r)
    (hx : x = 0 ∨ r ≤ ‖x‖) (hy : y = 0 ∨ r ≤ ‖y‖) :
    ‖rieszForce s x - rieszForce s y‖ ≤ (s+3)*‖x-y‖*r^(-(s+2)) := by
  have hv (z : P) (hz : z = 0 ∨ r ≤ ‖z‖) :
      ‖rieszForce s z‖ ≤ (s+3)*‖z‖*r^(-(s+2)) := by
    rcases hz with rfl|hz
    · simp [rieszForce]
    have hz0 := hr.trans_le hz
    rw [rieszForce,norm_smul,Real.norm_of_nonneg (by positivity),
      ← Real.rpow_neg hz0.le, mul_comm]
    exact mul_le_mul (le_mul_of_one_le_left hz0.le (by linarith : 1 ≤ s+3))
      (Real.rpow_le_rpow_of_nonpos hr hz (by linarith)) (by positivity) (by positivity)
  rcases hx with rfl|hx
  · simpa [rieszForce] using hv y hy
  rcases hy with rfl|hy
  · simpa [rieszForce] using hv x (.inr hx)
  exact rieszForce_sub_le_min hs.le hr hx hy

theorem pair_diff (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) (hl : 0 < ℓ)
    {x y : P} (ht : 0 ≤ t)
    (hx : x = 0 ∨ c*(ℓ+t) ≤ ‖x‖) (hy : y = 0 ∨ c*(ℓ+t) ≤ ‖y‖) :
    ‖accPair s lam ℓ x - accPair s lam ℓ y‖ ≤ pairCoef s lam c * ℓ^s * (ℓ+t)^(-(s+2)) * ‖x-y‖ := by
  rw [accPair,accPair,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (fsub hs (by positivity : 0 < c*(ℓ+t)) hx hy) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hc.le (by positivity : 0 ≤ ℓ+t), pairCoef]
  ring

structure Arc (s lam c ℓ : ℝ) (x v : ℝ → P) (V : P) : Prop where
  hx : ∀ t, HasDerivAt x (v t) t
  hv : ∀ t, HasDerivAt v (accPair s lam ℓ (x t)) t
  ha : Continuous (fun t => accPair s lam ℓ (x t))
  hr : ∀ t, 0 ≤ t → x t = 0 ∨ c*(ℓ+t) ≤ ‖x t‖
  hV : Tendsto v atTop (𝓝 V)

theorem zero_arc : Arc s lam c ℓ (fun _ => 0) (fun _ => 0) (0 : P) := by
  constructor
  · exact fun t => hasDerivAt_const t 0
  · intro t; simpa [accPair,rieszForce] using (hasDerivAt_const t (0 : P))
  · exact continuous_const
  · exact fun _ _ => .inl rfl
  · exact tendsto_const_nhds

theorem arc_pos (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) (hl : 0 < ℓ)
    (hl' : ℓ^s = (N : ℝ)⁻¹) (hN : 0 < N) (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) (hr : ∀ t, c*(ℓ+|t|) ≤ ‖(w t 0).1‖) :
    Arc s lam c ℓ (fun t => (w t 0).1) (fun t => (w t 0).2) (k.1 • pairNPlus s k) ∧
    Arc s lam c ℓ (fun t => (w (-t) 0).1) (fun t => -(w (-t) 0).2) (-(k.1 • pairNMinus s k)) := by
  have hx := fun t => (pair_hasDerivAt hw.1 0 1 (by decide) t).1
  have hv (t) : HasDerivAt (fun t => (w t 0).2) (accPair s lam ℓ (w t 0).1) t := by
    rw [accPair,hl',← div_eq_mul_inv,rieszForce,smul_smul]
    exact pair_y_ddot hw t
  have hy : Continuous (fun t => (w t 0).1) := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have ha : Continuous (fun t => accPair s lam ℓ (w t 0).1) := by
    unfold accPair rieszForce
    have hz (t) : 0 < ‖(w t 0).1‖ := norm_pos_iff.mpr (pair_y_ne hw t)
    exact (continuous_const (y := (2:ℝ)^(-s-1)*lam*ℓ^s)).smul (((hy.norm.rpow_const (p := s+2) (fun t => Or.inl (hz t).ne')).inv₀
      (fun t => (Real.rpow_pos_of_pos (hz t) _).ne')).smul hy)
  obtain ⟨hp,hm⟩ := pairOrbit_tendsto_vel_pos hs hlam hN hk hw
  exact ⟨⟨hx,hv,ha,fun t ht => .inr (by simpa [abs_of_nonneg ht] using hr t),hp⟩,
    ⟨fun t => ((hx (-t)).scomp t (hasDerivAt_id' t).neg).congr_deriv (by simp),
    fun t => ((hv (-t)).scomp t (hasDerivAt_id' t).neg).neg.congr_deriv (by simp),
    ha.comp continuous_neg, fun t ht => .inr (by simpa [abs_of_nonneg ht] using hr (-t)),
    (hm.comp tendsto_neg_atTop_atBot).neg⟩⟩

