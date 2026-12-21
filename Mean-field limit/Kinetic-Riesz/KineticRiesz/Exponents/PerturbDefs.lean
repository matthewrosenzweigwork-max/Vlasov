module

public import KineticRiesz.Exponents.Defs

/-!
# Perturbed exponent forms for app:A#perturb (v2, PENDING AUDIT by lane G)

Literal transcriptions of lane C's PERTURBED_FORMS.md (P1-P29, lane G corrected locators), carried
verbatim from `Workers/D/DECLARATIONS.lean.txt` §V2.4. Separate module so that `Defs.lean`
(hash recorded by the coordinator) is unchanged.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Exponents

/-! ## v2: node `app:A#perturb` (SF-1) and the separate lem:fieldder openness node.
Perturbed exponent forms, transcribed from lane C's PERTURBED_FORMS.md (P1-P29), with lane G's corrected
locators. Each form is "exponent of N < 0" (or "> 0" where stated), for every c in its range. -/

/-- P1, eq:score3 (l.1669-1671): `3t_p-2-c((d-1)t_p+1-α+a t_p)+(2-5t_p/2)_+ z_κ(c)`. -/
@[expose] noncomputable def scorePowP (d : ℕ) (e a tp κ c : ℝ) : ℝ :=
  3 * tp - 2 - c * (((d : ℝ) - 1) * tp + 1 - alpha d e + a * tp)
    + max (2 - 5 * tp / 2) 0 * zExpK d e κ c
/-- P2, eq:coarse3 (l.1674), `d ≠ 3`. -/
@[expose] noncomputable def coarsePowP (d : ℕ) (e a tp c : ℝ) : ℝ :=
  3 * tp - 2 - c * (((d : ℝ) - 1) * tp - alpha d e + a * (1 + tp))
/-- P3, the d = 3 inverse-speed part (l.1680-1690): P1 without the `b`-factor. -/
@[expose] noncomputable def invSpeedPowP (d : ℕ) (e a tp c : ℝ) : ℝ :=
  3 * tp - 2 - c * (((d : ℝ) - 1) * tp + 1 - alpha d e + a * tp)
/-- P4, eq:mixed3 (l.1692), `d = 3`. -/
@[expose] noncomputable def mixedPowP (e a tp c : ℝ) : ℝ :=
  2 * tp - 3 / 2 + c * (1 - xStar e - 3 * a / 2)
/-- P5, eq:removeproj (l.1786-1788). -/
@[expose] noncomputable def removeprojPowsP (d : ℕ) (e a tp c : ℝ) : Fin 2 → ℝ :=
  ![2 * tp - 1 - (rho d e + a) * c, 1 / 2 - (rho d e + 2 * a) * c]
/-- P6, eq:mid score error (l.2871-2876). -/
@[expose] noncomputable def midScorePowP (d : ℕ) (e a tp q c : ℝ) : ℝ :=
  tp - (rho d e + a) * c + 2 * (1 - tp) * ((1 - a) * c - 1 / 2 - (1 - e) * q)
/-- P11 (l.1897-1910), P12 (l.1906), P13 (l.2302), P14 (l.1944). -/
@[expose] noncomputable def shiftPowsP (d : ℕ) (e δ q m0 : ℝ) : Fin 4 → ℝ :=
  ![-1 + δ - q + alpha d e * m0,
    -((d : ℝ) - 1) * (1 - δ) + (((d : ℝ) - 1) * alpha d e - rho d e) * m0 - ((d : ℝ) - 2) * q,
    -1 + δ + alpha d e * q, δ / 3 - 2 * q]
/-- P21, d = 2 fluctuation (l.1595-1609). -/
@[expose] noncomputable def twoBodyLastP (e a κ c : ℝ) : ℝ :=
  -1 / 2 + (0.46 * alpha 2 e - rho 2 e - a) * c + max ((1 - a) * c) (zExpK 2 e κ c)
/-- P22, eq:allmom (l.2943-2948), N-exponent of `N^{-1/2} b^{-1} r^{x_*} √h r^{-2ξ₀}`. -/
@[expose] noncomputable def allmomPowP (d : ℕ) (e a κ ξ₀ c : ℝ) : ℝ :=
  -1 / 2 + zExpK d e κ c - (xStar e + a / 2 - 2 * ξ₀) * c
/-- P26 (a), P26 (b) in the sufficient form `u-2q+2ξ₀c` (γ_mid ≥ 0 dropped), P27 (l.2971-2976, l.3042). -/
@[expose] noncomputable def clipPowsP (d : ℕ) (e a ξ₀ q c : ℝ) : Fin 3 → ℝ :=
  ![uExp d e c + wExp d e a q c - 1 / 2 - (2 - e) * q + ξ₀ * c, uExp d e c - 2 * q + 2 * ξ₀ * c,
    uExp d e c - vExp d e a c - q + ξ₀ * c]
/-- P28 (l.2962-2967): the eq:Tbound exponents (l.2497; finepowers (2)-(5), `r^{x_*}/√h`, and `𝒜λ` from
eq:floorsmall l.1255), each plus `ξ₀ c`. With finepowers (2) ≤ 0 this gives `2ξ₀c₂ < 2γ_T`. -/
@[expose] noncomputable def tboundPowsP (d : ℕ) (e a κ ξ₀ c : ℝ) : Fin 6 → ℝ :=
  ![1 - (rho d e + 2 * a) * c + ξ₀ * c, 1 / 2 - rho d e * c + ξ₀ * c,
    (1 - (2 * rho d e - 1 + 2 * a) * c) / 2 + ξ₀ * c, 1 - (rho d e + 3 * beta e / 2) * c + ξ₀ * c,
    -(xStar e - a / 2) * c + ξ₀ * c, -(2 * xStar e - κ) * c + ξ₀ * c]

end KineticRiesz.Exponents
