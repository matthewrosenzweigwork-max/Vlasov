module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exponent parameters for the proof of Theorem 1.2 (thm:main, l.233)

Single shared definition layer for lanes C and D (ruling R-D1; owner: lane D).
Source: `Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex`.

All definitions are LITERAL transcriptions (no characterized objects, no default branches on the
source domain). Lane D v1 defs were audited by lane G (DEFINITION_VERDICT PASS, 19/19); this v2 file
corrects docstring locators only. The lane C v2 literal defs `IsTableRow`, `IsParamsRow`, `lam`, `bb`,
`Acal` are re-expressed here through `alpha`, `rho`, `xStar`, `beta`, `interp`; each is definitionally
equal to lane C's v2 text (checked by `Iff.rfl` / `rfl` in a gate probe).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Exponents

/-- `α = d/2 + e` (l.1137, after the increase of the exponent; `α = 1 + s`). -/
@[expose] noncomputable def alpha (d : ℕ) (e : ℝ) : ℝ := (d : ℝ) / 2 + e
/-- `x_* = 1/2 - e` (l.1139). -/
@[expose] noncomputable def xStar (e : ℝ) : ℝ := 1 / 2 - e
/-- `ρ = d - α` (l.1139). -/
@[expose] noncomputable def rho (d : ℕ) (e : ℝ) : ℝ := (d : ℝ) - alpha d e
/-- `η = ρ/d` (l.1140). Only used with `d ≥ 2`. -/
@[expose] noncomputable def eta (d : ℕ) (e : ℝ) : ℝ := rho d e / (d : ℝ)
/-- `θ = α/d` (l.1140). Only used with `d ≥ 2`. -/
@[expose] noncomputable def theta (d : ℕ) (e : ℝ) : ℝ := alpha d e / (d : ℝ)
/-- `β = 1 + 2e` (eq:floor, l.1231-1234; `β` at l.1233). -/
@[expose] noncomputable def beta (e : ℝ) : ℝ := 1 + 2 * e
/-- `c_b = (3β/2 + α - 1)⁻¹` (l.8431). -/
@[expose] noncomputable def cb (d : ℕ) (e : ℝ) : ℝ := (3 / 2 * beta e + alpha d e - 1)⁻¹
/-- `z(c) = min{βc, (2/3)(1-(α-1)c)}` (l.8430-8431), the exponent of `b⁻¹` at `κ = 0`. -/
@[expose] noncomputable def zExp (d : ℕ) (e c : ℝ) : ℝ :=
  min (beta e * c) (2 / 3 * (1 - (alpha d e - 1) * c))

/-- eq:bpowers (l.8438). -/
@[expose] noncomputable def bPowers (d : ℕ) (e a c : ℝ) : Fin 2 → ℝ :=
  ![-1 / 2 + zExp d e c - (xStar e + a / 2) * c,
    3 * theta d e - 2 + (theta d e - 1 - a * theta d e) * c
      + (2 - 5 * theta d e / 2) * zExp d e c]

/-- eq:basepowers (l.8453); the case split `d = 3` / `d ≠ 3` is the source's. -/
@[expose] noncomputable def basePower (d : ℕ) (e a c : ℝ) : ℝ :=
  if d = 3 then 2 * theta d e - 3 / 2 + c * (1 - xStar e - 3 * a / 2)
  else 3 * theta d e - 2 + c * (theta d e - (1 + theta d e) * a)

/-- `u, v, w` (l.8508). -/
@[expose] noncomputable def uExp (d : ℕ) (e c : ℝ) : ℝ := 1 - rho d e * c
@[expose] noncomputable def vExp (d : ℕ) (e a c : ℝ) : ℝ := (rho d e - 1 + 2 * a) * c
@[expose] noncomputable def wExp (d : ℕ) (e a q c : ℝ) : ℝ := 1 / 2 - vExp d e a c + e * q

/-- eq:commonpowers (l.8514-8517). -/
@[expose] noncomputable def commonPowers (d : ℕ) (e a etaStar q m0 c : ℝ) : Fin 7 → ℝ :=
  ![-q, q - m0, -1 - q + alpha d e * m0, alpha d e * q - 1,
    -((d : ℝ) - 1) + (((d : ℝ) - 1) * alpha d e - rho d e) * m0 - ((d : ℝ) - 2) * q,
    1 - vExp d e a c - rho d e * m0, 1 - etaStar - vExp d e a c - 2 * q]

/-- eq:midpowers (l.8539-8542). -/
@[expose] noncomputable def midPowers (d : ℕ) (e a q c : ℝ) : Fin 4 → ℝ :=
  ![a * c - q, 2 * theta d e - 1 - (rho d e + a) * c, 1 / 2 - (rho d e + 2 * a) * c,
    theta d e - (rho d e + a) * c + 2 * eta d e * ((1 - a) * c - 1 / 2 - (1 - e) * q)]

/-- eq:gradpowers (l.8554-8557). -/
@[expose] noncomputable def gradPowers (d : ℕ) (e a q m0 c : ℝ) : Fin 6 → ℝ :=
  ![wExp d e a q c - 1 + ((d : ℝ) - 1 + a) * c / 2, wExp d e a q c - 1 / 2,
    wExp d e a q c + ((1 - a) * c - 1 - q) / 2,
    wExp d e a q c - 1 / 2 - 3 * q / 2 + (1 - xStar e) * m0,
    wExp d e a q c - c - e * q, wExp d e a q c - 1 / 2 - (1 - e) * q]

/-- eq:clippowers (l.8560-8561). -/
@[expose] noncomputable def clipPowers (d : ℕ) (e a q c : ℝ) : Fin 3 → ℝ :=
  ![uExp d e c + wExp d e a q c - 1 / 2 - (2 - e) * q, uExp d e c - 2 * q,
    uExp d e c - vExp d e a c - q]

/-- eq:finepowers (l.8564-8565). -/
@[expose] noncomputable def finePowers (d : ℕ) (e a c : ℝ) : Fin 5 → ℝ :=
  ![theta d e - (rho d e + a) * c, 1 - (rho d e + 2 * a) * c, 1 / 2 - rho d e * c,
    1 - (2 * rho d e - 1 + 2 * a) * c, 1 - (rho d e + 3 * beta e / 2) * c]

/-- Affine interpolation of eq:params (l.1834-1835) between `(c₀, y₀)` and `(c₁, y₁)`. -/
@[expose] noncomputable def interp (c₀ c₁ y₀ y₁ c : ℝ) : ℝ :=
  y₀ + (c - c₀) / (c₁ - c₀) * (y₁ - y₀)

/-- The `d = 2` list for the two-body flow and the projections (l.8465-8467). -/
@[expose] noncomputable def twoBodyPowersD2 (e a c₀ c : ℝ) : Fin 5 → ℝ :=
  ![0.46 * (alpha 2 e + 1) - 2 * a - 1 / c₀, 0.46 * alpha 2 e - a - (alpha 2 e - 1),
    (1 - rho 2 e) - 0.46 * rho 2 e, 0.46 * alpha 2 e - rho 2 e - a,
    -1 / 2 + (0.46 * alpha 2 e - rho 2 e - a) * c + max ((1 - a) * c) (zExp 2 e c)]

/-- Literal form of eq:range (l.241-246); `s ≥ 0` (l.240) and `d ≥ 2` (l.234) are separate premises
of thm:main. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)

/-! ### Former lane C v2 literal defs (moved here under R-D1) -/

/-- eq:table (l.1186-1195), literal, as a relation. Free inputs: `e₂` (the `e` of the `d = 2` row,
l.1196), `xs` (the `x_*` of the `d ≥ 5` rows, l.1197), `ε` (l.1198). Output `(e, a, c₀, c₁, c₂)`.
Dimensions `d < 2` have no row (the relation is `False`). Definitionally equal to lane C v2
`KineticRiesz.LaneC.Sec2.IsTableRow`. -/
@[expose] def IsTableRow (d : ℕ) (e₂ xs ε : ℝ) (e a c₀ c₁ c₂ : ℝ) : Prop :=
  (d = 2 ∧ e = e₂ ∧ a = 2 * xStar e₂ - ε ∧ c₀ = 1 / rho d e₂ + ε ∧ c₁ = c₀ ∧ c₂ = c₀) ∨
  (d = 3 ∧ e = 0.402 ∧ a = 0.19598 ∧ c₀ = 0.38 ∧ c₁ = 0.703 ∧ c₂ = 0.915) ∨
  (d = 4 ∧ e = 0.455 ∧ a = 0.08998 ∧ c₀ = 0.338 ∧ c₁ = 0.58 ∧ c₂ = 0.65) ∨
  (d = 5 ∧ e = 1 / 2 - xs ∧ a = xs ∧ c₀ = 1 / 3 ∧ c₁ = 1 / 2 ∧ c₂ = 1 / 2) ∨
  (6 ≤ d ∧ e = 1 / 2 - xs ∧ a = xs ∧ c₀ = 1 / rho d (1 / 2 - xs) + ε ∧ c₁ = c₀ ∧ c₂ = c₀)

/-- eq:params (l.1837-1844), literal: `(q, m₀)` at scale exponent `c` in the second range (affine
interpolation between the `c = c₀` and `c = c₁` columns), and `m₀` in the third range.
Definitionally equal to lane C v2 `KineticRiesz.LaneC.Sec2.IsParamsRow`. -/
@[expose] def IsParamsRow (d : ℕ) (xs c₀ c₁ c : ℝ) (q m₀ : ℝ) : Prop :=
  (c₀ ≤ c ∧ c ≤ c₁ ∧
    ((d = 3 ∧ q = interp c₀ c₁ 0.441 0.178 c ∧ m₀ = interp c₀ c₁ 0.742 0.598 c) ∨
     (d = 4 ∧ q = interp c₀ c₁ 0.24 0.05265 c ∧ m₀ = interp c₀ c₁ 0.489 0.3754 c) ∨
     (d = 5 ∧ q = interp c₀ c₁ (1 / 4 + xs / 3) (0.6 * xs) c ∧
        m₀ = interp c₀ c₁ (1 / 3) (1 / 4) c))) ∨
  (c₁ < c ∧ ((d = 3 ∧ m₀ = 0.598) ∨ (d = 4 ∧ m₀ = 0.3754)))

/-- `λ = N⁻¹ r^{1-α-κ}` (eq:floor, l.1232). -/
@[expose] noncomputable def lam (d : ℕ) (e κ : ℝ) (N r : ℝ) : ℝ := N⁻¹ * r ^ (1 - alpha d e - κ)
/-- `b = max{r^β, λ^{2/3}}` (eq:floor, l.1233). -/
@[expose] noncomputable def bb (d : ℕ) (e κ : ℝ) (N r : ℝ) : ℝ :=
  max (r ^ beta e) (lam d e κ N r ^ (2 / 3 : ℝ))
/-- `𝒜 = N r^ρ` (eq:floor, l.1232). -/
@[expose] noncomputable def Acal (d : ℕ) (e : ℝ) (N r : ℝ) : ℝ := N * r ^ rho d e

/-! ### New in v2 (pending audit): exponent of `b⁻¹` with `κ` (lane C PERTURBED_FORMS) -/

/-- `z_κ(c) = min{βc, (2/3)(1-(α-1+κ)c)}`: `b⁻¹ ≤ N^{z_κ(c)}` with `λ` of l.1232. At `κ = 0` this is
`zExp` (theorem `zExpK_zero`). -/
@[expose] noncomputable def zExpK (d : ℕ) (e κ c : ℝ) : ℝ :=
  min (beta e * c) (2 / 3 * (1 - (alpha d e - 1 + κ) * c))

theorem zExpK_zero (d : ℕ) (e c : ℝ) : zExpK d e 0 c = zExp d e c := by
  simp [zExpK, zExp]

end KineticRiesz.Exponents
