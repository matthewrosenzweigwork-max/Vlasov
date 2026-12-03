import Mathlib

/-!
# The absorbed cube `L^q` data (interface for step 5c; the corresponding source passage)

`CubeAbsorbedData` records, for the time integrand `g` of the cube `L^q` identity at retained
level `k`, the bound read off from the cost list the corresponding source passage (with `M_j = ‖P_j H_j‖_q` at time `u`):

* ordinary diagonal cost `C k M_k` (the corresponding source passage: `q b² / ν ≤ 1`);
* retained flux from the outside particles `C k (q/ν) κ² M_{k+1}² / M_k` (the corresponding source passage);
* retained--outside local scalar `C k ε₁ M_{k+1}`, `ε₁ = κ |d| τ a⁻³` (the corresponding source passage; level `k+1`);
* retained clip compensator `C k ε₂ M_k`, `ε₂ = |d| b τ a⁻³` (the corresponding source passage; level `k`);
* two-outside local scalar `N δ₁ M_{k+2}`, `δ₁ = C κ |d| τ J` (the corresponding source passage; level `k+2`);
* one-outside diffusion `N δ₂ M_{k+1}`, `δ₂ = C ν d² τ² a^{-3-3/q} J` (the corresponding source passage; level `k+1`).

The whole right side carries the `L^q` convention `q M_k^{q-1}` of `LqAbsorbedData`.
-/

namespace TerminalFieldCoulomb.Cube

/-- **Absorbed cube `L^q` data at level `k`** (the corresponding source passage). Parameters: `k` retained rank, `N`
particle number, `q` the exponent, `ν` velocity diffusion, `κ = a^{1-3/q}`, `C` the fixed
constant of the ordinary, flux and retained-scalar costs, `ε₁ ε₂` the per-retained-label
coefficients of the retained--outside local scalar (level `k+1`) and the clip compensator
(level `k`), `δ₁ δ₂` the per-particle coefficients of the two-outside local scalar (level `k+2`)
and the one-outside diffusion (level `k+1`) (constants absorbed in `δ₁, δ₂`), `gu` the value of
the time integrand at the current time, and `Mk Mk1 Mk2 = M_k, M_{k+1}, M_{k+2}` there. -/
def CubeAbsorbedData (k N : ℕ) (q ν κ C ε₁ ε₂ δ₁ δ₂ gu Mk Mk1 Mk2 : ℝ) : Prop :=
  gu ≤ q * Mk ^ (q - 1) *
    (C * k * Mk + C * k * (q / ν) * κ ^ 2 * Mk1 ^ 2 / Mk + C * k * ε₁ * Mk1 + C * k * ε₂ * Mk +
      N * δ₁ * Mk2 + N * δ₂ * Mk1)

end TerminalFieldCoulomb.Cube
