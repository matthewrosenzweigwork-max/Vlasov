module
public import KineticRiesz.Ext.KRTraj.Exist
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


theorem choose_K (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) :
    ∃ K, 0 ≤ K ∧ ∀ n : ℕ, ∀ ℓ > 0, ℓ ^ s = ((2*n:ℕ):ℝ)⁻¹ →
      ∀ t : ℝ, 2 * Mint s lam 2 (2*n) (2*c*(ℓ + |t|)) * t^2 ≤
      1 / 4 + K * t ^ 2 * ℓ ^ 2 / (ℓ ^ 2 + t ^ 2) ^ 2 := by
  let C := 8 * (s + 3) * lam * c ^ (-(s + 2))
  obtain ⟨K,hK,hb⟩ := barrier_ineq_pos hs (C' := C) (by unfold C; positivity)
  refine ⟨K,hK,fun n ℓ hl he t => ?_⟩
  refine le_trans (le_of_eq ?_) (hb ℓ hl t)
  unfold Mint C
  rw [show 2*c*(ℓ+|t|) / 2 = c*(ℓ+|t|) by ring, Real.mul_rpow hc.le (by positivity), he]
  push_cast
  ring

