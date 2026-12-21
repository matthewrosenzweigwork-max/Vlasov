module

public import KineticRiesz.Pro.ThMainTrunc
public import KineticRiesz.Impl.LaneA.LemEstSelf
public import KineticRiesz.Pro.ClassLaw
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.LemEstSelf
open KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneA.ThClassWithinGrid
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassSubmult
variable {β η lam A A' A'' θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

def oscAngle {S : Fin q → ℕ} (α : GridIdx S) :=
  ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖

theorem sum_shift_own {S : Fin q → ℕ} (hS : ∀ l, 0 < S l)
    (g : GridIdx S → ℝ) (γ : GridIdx S) (h : g γ = 0) :
    ∑ α, g α = ∑ β ∈ nzIdx S, g (γ + β) := by
  have : ∀ l, NeZero (S l) := fun l => ⟨(hS l).ne'⟩
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ γ), h, zero_add]
  symm
  refine Finset.sum_nbij' (fun β => γ + β) (fun α => α - γ) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_nzIdx_iff] at hβ
    exact Finset.mem_erase.mpr ⟨fun h => hβ (by simpa using h), Finset.mem_univ _⟩
  · intro α hα
    rw [mem_nzIdx_iff]
    exact fun h => (Finset.mem_erase.mp hα).1 (sub_eq_zero.mp h)
  · intro β _; simp
  · intro α _; simp
  · intro β _; rfl

def gridCoeff (q : ℕ) (s c : ℝ) :=
  (c ^ (-s) / s) * (2 * Real.pi)^(-s) * (2*q*3^(q-1))

theorem own_sum (hq0 : 0 < q) (hs : 0 < s) {c : ℝ} (hc : 0 < c)
    {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {M : ℕ} (hM : ∀ l, S l ≤ M)
    {X : GridIdx S → Pos d} (γ : GridIdx S)
    (hl : ∀ α : GridIdx S, c * oscAngle α ≤ ‖X γ - X (γ + α)‖) :
    ∑ α, rieszPotential s (X γ - X α) ≤
      gridCoeff q s c * (1+Real.log M) * (M:ℝ)^(s + max ((q:ℝ)-s) 0) := by
  let g := fun α => rieszPotential s (X γ - X α)
  have h0 : g γ = 0 := by
    simp [g,rieszPotential,hs.ne',Real.zero_rpow (neg_ne_zero.mpr hs.ne')]
  have hM0 : (0:ℝ) < M := by
    have := (hS ⟨0,hq0⟩).trans_le (hM _)
    exact_mod_cast this
  rw [sum_shift_own hS g γ h0]
  let C := c^(-s) / s * (2 * Real.pi)^(-s) * (M:ℝ)^s
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (α) (hα : α ∈ nzIdx S) :
      g (γ + α) ≤ C * ((supAbs (repVec α) : ℕ) : ℝ)^(-s) := by
    obtain ⟨hp,hq⟩ := r_rpow_le hq0 hs.le hM hS hα
    unfold g rieszPotential C
    rw [if_neg hs.ne']
    refine (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (mul_pos hc hp) (hl α) (by linarith)) hs.le).trans ?_
    rw [Real.mul_rpow hc.le hp.le]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq
      (Real.rpow_nonneg hc.le _)) hs.le).trans_eq ?_
    ring
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (grid_sum_le hq0 hM s) hC).trans_eq ?_
  rw [Real.rpow_add hM0]
  unfold C gridCoeff
  ring

#print axioms own_sum

