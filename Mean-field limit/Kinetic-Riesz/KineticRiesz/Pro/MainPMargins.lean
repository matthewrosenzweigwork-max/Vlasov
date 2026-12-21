module
public import KineticRiesz.Pro.MainPBound
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
variable {d : ℕ} {e a c c₁ c₂ κ p γ : ℝ}

def posMargins (d : ℕ) (e a κ p γ c : ℝ) : Prop :=
  p⁻¹-c*(rho d e+a) ≤ -γ ∧
  -c*(rho d e-alpha d e+0.99) ≤ -γ ∧
  1-c*(rho d e-1+2*a)-posM d*rho d e ≤ -γ ∧
  1-c*(rho d e-1+4*a)-etaStar d ≤ -γ ∧
  -c*(rho d e-1+2*a) ≤ -γ ∧
  -c*(rho d e-1-max (alpha d e-1.99) 0) ≤ -γ ∧
  1/2-c*rho d e ≤ -γ ∧
  1-c*rho d e-3/2*zExpK d e κ c ≤ -γ

theorem posMargins34 {xs ε e₂ c₀ : ℝ}
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hκ : κ ≤ 0.00001) (hp : 1/p ≤ theta d e + 0.00001)
    (hc : c ∈ Ioc c₁ c₂) : posMargins d e a κ p 0.0001 c := by
  rcases hrow with ⟨_,_,_,_,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl,rfl⟩
  all_goals try exact absurd hc.2 (not_le.mpr hc.1)
  all_goals
    obtain ⟨hl,hr⟩ := hc
    have hk := mul_le_mul_of_nonneg_right hκ (show 0 ≤ c by linarith)
    rw [one_div] at hp
    norm_num [posMargins, posM, zExpK, beta, etaStar, rho, theta, alpha, max_def] at hp ⊢
    refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
    rw [min_def]
    split <;> linarith

#print axioms posMargins34
end KineticRiesz.Pro.MainC
