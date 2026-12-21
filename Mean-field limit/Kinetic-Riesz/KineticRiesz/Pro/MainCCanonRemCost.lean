module
public import KineticRiesz.Pro.MainCParams
set_option autoImplicit false
@[expose] public section
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents

structure ProjectionConstants where
  triple : ℝ
  force : ℝ
  score : ℝ
  moment : ℝ
  weak : ℝ
  pair : ℝ
  mean : ℝ
  diag : ℝ

noncomputable def projectionCost (d N : ℕ) (p e δ r b h C : ℝ) (Cp : ℝ → ℝ)
    (L : ProjectionConstants) : ℝ≥0∞ :=
  ENNReal.ofReal (L.triple * (N:ℝ) ^ (3/p-2)) *
    (4 * (ENNReal.ofReal (Cp p * r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
      h ^ (1 / p) * b ^ (-(max (2 - 5 / (2 * p)) 0))) * ENNReal.ofReal L.force ^ (1/p))) +
  (ENNReal.ofReal (32*(N:ℝ)^(2/p-1)) *
    (2 * (ENNReal.ofReal (L.score*r^(rho d e)*h) * ENNReal.ofReal L.moment^(1/p))) +
   2 * ENNReal.ofReal (L.weak * (4 * (|C| * r^xStar e * Real.sqrt h))) +
   (ENNReal.ofReal (32*(N:ℝ)^(2/p-1)) * (2 * ENNReal.ofReal (L.pair*r^(rho d e)*h^2)) +
     ENNReal.ofReal (Real.sqrt N * (L.mean*r^(rho d e)*h^2)))) +
  2 * ENNReal.ofReal (L.diag*r^δ)

end KineticRiesz.Pro.MainC
