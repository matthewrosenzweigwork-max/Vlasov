module
public import KineticRiesz.Pro.MainCParams
public import KineticRiesz.Frozen.LaneC.Sec2.EtaStar
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
noncomputable def posRate (d : ℕ) (e h M p N r : ℝ) : ℝ :=
  let α := alpha d e
  N * (r ^ d * (r ^ (-α) * (h * N ^ (-(1-p⁻¹)) + 1/N * r ^ (-α+0.99)) +
    r ^ (-(α+1)) * (h^2 * (M ^ rho d e + (h^2 * N ^ (-etaStar d) + 1/N)) +
      1/N * r ^ (-(max (α-1.99) 0)))))

noncomputable def posM (d : ℕ) : ℝ := if d=3 then 0.598 else 0.3754

structure PosPowers (d : ℕ) (e a c₁ c₂ κ p γ : ℝ) : Prop where
  hα : 0.99 ≤ alpha d e
  hγ : 0 < γ
  hdecay : ∀ N : ℕ, 2 ≤ N → ∀ r ∈ Ioc (0:ℝ) (1/2), (N:ℝ)^(-c₂) ≤ r → r < (N:ℝ)^(-c₁) →
    ∀ h ∈ Ioc (0:ℝ) (r^a),
      posRate d e h ((N:ℝ)^(-posM d)) p N r ≤ 8 * (N:ℝ)^(-γ) ∧
      Real.sqrt N * r ^ rho d e + Acal d e N r * (bb d e κ N r)^(3/2:ℝ) ≤ 3 * (N:ℝ)^(-γ)
end KineticRiesz.Pro.MainC
