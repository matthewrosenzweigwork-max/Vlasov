module

public import KineticRiesz.Pro.ClassExitRates
public import KineticRiesz.Pro.ClassFamilies
public import KineticRiesz.Pro.ClassSurvivalData

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass

variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- Choose the integration exponent after the exponential moment
constants are fixed, while the score and correction thresholds are
chosen before those constants. -/
theorem survival_budget {T l ξ ξf B H₀ : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (hlξ : 3*l < ξ) (hlf : 3*l < ξf) (hB : 0 ≤ B)
    (a : Fin 3 → ℝ) (ha : ∀ j, 0 < a j) :
    ∃ H K : ℝ, H₀ ≤ H ∧ 0 < H ∧ 0 < K ∧
    ∀ c C : ℝ, 0 < c →
    ∃ γ : ℝ, 0 < γ ∧ 3*l + γ ≤ ξ ∧ 3*l + γ ≤ ξf ∧
      1 + 3*l + B + γ ≤ H/2 ∧ 3*l + B + γ ≤ K*l/2 ∧
      ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) ∧ H ≤ n ∧ 1 ≤ l*Real.log n/2 ∧
        l*Real.log n ≤ Real.log n ^ 2 ∧
        (∀ j, 2 * (n:ℝ)^(-a j) ≤ 1) ∧
        ((C + 3*(γ * Real.log n)/c)*T + 1/c) * Real.exp ((2/c)*T) < l * Real.log n := by
  have hξ : 0 < ξ := by linarith
  let H := max H₀ (2*(1+B+ξ))
  let K := 2*(B+ξ)/l
  have hk : K*l = 2*(B+ξ) := div_mul_cancel₀ _ hl.ne'
  have hh : 2*(1+B+ξ) ≤ H := le_max_right _ _
  refine ⟨H,K,le_max_left _ _,by linarith,by unfold K; positivity,?_⟩
  intro c C hc
  obtain ⟨γ,hγ,hγ',hγξ,h⟩ := choose_exit_rate (C := C) hT hc hl hlξ (sub_pos.mpr hlf)
  refine ⟨γ,hγ,hγξ,by linarith,by linarith,by linarith,?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, ∀ j, 2 * (n:ℝ)^(-a j) ≤ 1 := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨N,hN⟩ := KineticRiesz.Impl.LemMom.eventually_rpow_neg_le _ 2 1 (ha j) zero_lt_one
    exact (eventually_ge_atTop N).mono hN
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,hev,hlog.eventually (eventually_ge_atTop (max l (2/l))),
    hn.eventually (eventually_gt_atTop (max 1 H))] with n h1 h2 h3 h4
  obtain ⟨h3,h3'⟩ := max_le_iff.mp h3
  obtain ⟨h4,h4'⟩ := max_lt_iff.mp h4
  refine ⟨h4,h4'.le,?_,?_,h2,h1⟩
  · linarith [(div_le_iff₀ hl).mp h3']
  · nlinarith

end KineticRiesz.Pro.Class
