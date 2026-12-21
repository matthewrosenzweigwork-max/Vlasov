module

public import KineticRiesz.Pro.ClassSurvivalClose

/-! The scale gap and the scalar cutoff in the representative argument. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClass
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem stop_scale (d q : ℕ) (s : ℝ) (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ B₀ * (((d-q:ℕ):ℝ)/2 + orbitExcess d q s - 1/2) < 1 ∧
        1 < B₀ * (((d-q:ℕ):ℝ) - (((d-q:ℕ):ℝ)/2 + orbitExcess d q s)) := by
  have hp' : (2:ℝ) ≤ (d-q:ℕ) := by exact_mod_cast hp
  have h : 0 < ((d-q:ℕ):ℝ)/2 - 1/4 := by linarith
  refine ⟨_,inv_pos.mpr h,?_,?_⟩
  · rw [inv_mul_lt_iff₀ h]
    linarith
  · rw [lt_inv_mul_iff₀ h]
    linarith

theorem stop_cutoff : ∃ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
    (∀ r : ℝ, r ≤ 1/2 → χ r = 0) ∧ (∀ r : ℝ, 1 ≤ r → χ r = 1) := by
  refine ⟨fun r => Real.smoothTransition (2*r-1),?_,fun r hr => ?_,fun r hr => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => 2*r-1) by fun_prop)
  · exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact Real.smoothTransition.one_of_one_le (by linarith)

#print axioms stop_scale
#print axioms stop_cutoff

end KineticRiesz.Pro.Class
