module
public import KineticRiesz.Pro.ClassOmitFar
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem far_cost {G M H B e : ℝ} (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
    G*(2*(H*Real.log n))^2 ≤ (n:ℝ)^(1+B*(e+1)) ∧
    2*(G*M)*(2*H)^2 * (Real.log n)^2 ≤ L * (1+Real.log n)^L ∧
    2*(G*M)*(2*H)^2 * (Real.log n)^2 ≤ (n:ℝ)^((1:ℝ)/2) := by
  let L := 2 + G*(2*H)^2 + 2*(G*M)*(2*H)^2
  have hL : 0 < L := by unfold L; positivity
  have hL' : 2 ≤ L := by
    unfold L; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨L,hL,?_⟩
  filter_upwards [log_power_budget (r := 0) (t := 1/2) hL hL (by norm_num),
    eventually_ge_atTop 1] with n hn hn'
  rw [Real.rpow_zero,mul_one] at hn
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hl := Real.log_natCast_nonneg n
  have hx : (Real.log n)^2 ≤ (1+Real.log n)^L := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+Real.log n) hL')
    rw [Real.rpow_two]
    gcongr; linarith
  have hw : 2*(G*M)*(2*H)^2 * (Real.log n)^2 ≤ L * (1+Real.log n)^L :=
    mul_le_mul (le_add_of_nonneg_left (by positivity)) hx (by positivity) hL.le
  refine ⟨?_,hw,hw.trans hn⟩
  rw [← mul_assoc (2:ℝ),mul_pow,← mul_assoc]
  have ha : G*(2*H)^2 ≤ L :=
    le_trans (le_add_of_nonneg_left zero_le_two) (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul ha hx (sq_nonneg _) hL.le).trans (hn.trans
    (Real.rpow_le_rpow_of_exponent_le hn0 (by linarith [mul_nonneg hB (by positivity : 0 ≤ e+1)])))

#print axioms far_cost
end KineticRiesz.Pro.Class
