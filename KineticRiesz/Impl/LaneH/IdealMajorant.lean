module

public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol
public import KineticRiesz.Frozen.LaneH.GZero
public import KineticRiesz.Frozen.LaneH.ParamLaw
public import KineticRiesz.Frozen.LaneH.RestrictDensity
public import KineticRiesz.Frozen.LaneH.RestrictRadius
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# IdealMajorant: internal carrier of G4b (eq:ideal, l.7724-7766) for the lem:gavg chain (owner H, reviewer C), v1

This is an INTERNAL named Prop structure. It records the output of the eq:ideal comparison so that G5-G10 can be
proved against one fixed shape (`lem_gavg_v3_of_ideal`). It is discharged INSIDE the proof of `lem_gavg_v3` (from
frozen `lem_local` + rem:stability at G4b/G4c). It is never a premise of any frozen or anchor declaration, and
`lem_gavg_v3_of_ideal` never reaches the provider.

The fields are exactly what the source asserts at l.7724-7734 and l.7764-7766, for fixed `η, A`:
* `sol`: the unique smooth solution on `[-h,h]` from `g⁰` (l.7724-7725), measurable in the centers (l.7765-7766);
* `comp`: the components. `sol = (1/L) Σ_j comp_j` and each `comp_j(t)` is a probability density (normalized
  components, l.7727, summation l.7764-7765);
* closeness (l.7726-7731): in the variables `x/ℓ, t/ℓ` (so `t = uℓ`, `|u| ≤ A`) the normalized component
  `ℓ^d comp_j(uℓ)(ℓy, v)` is within `ε_L` in sup norm of the density `G u (y - c_j/ℓ - u p_j, v - p_j)` of
  `(c_j/ℓ + u p_j + Y(u), p_j + U(u))`;
* support (l.7732): the support lies in the `ε_L`-neighbourhood of the indicated support;
* uniformity (l.7733-7734): `ε_L → 0` depends only on `η, A` (not on the centers), and the bounds hold
  `π`-a.e. (on the center event).
The majorant at l.7796-7800 (`g_j ≤ 1_K (g_j^id + ε_L ℓ^{-d} 1{|S_u x - c_j| ≤ Cℓ})`) and the supports in `K_η`
are DERIVED from these fields inside `lem_gavg_v3_of_ideal`, together with the reflection for the positive branch.
They are not carried as fields.

Implementation copy (author H). Its declaration text is identical to the accepted interface d124f213. Only this doc
block differs. `IsProbabilityMeasure π` is deliberately NOT a field. It is proved separately (G12,
`gavg_isProbabilityMeasure`, eventually in `L`, for `C₀ = gavgC₀ d positiveKind c`), and the anchor states it as its own
conjunct.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH

/-- G4b output (eq:ideal) for fixed packet `G`, radial pair `c, p` of the given kind, exponent `D` and the
count constant `C₀ η` of the parameter law. Internal: discharged inside the lem:gavg proof, never a premise. -/
structure IdealMajorant {d : ℕ} (s : ℝ) (G : ℝ → Phase d → ℝ) (positiveKind : Bool) (c p : Pos d → ℝ)
    (D : ℝ) (C₀ : ℝ → ℝ) : Prop where
  out : ∀ η : ℝ, 0 < η → η < 1 → ∀ A : ℝ, 0 < A →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
      let h : ℝ := A * ℓ
      let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
        (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
        (2 * restrictRadius positiveKind η + 1)
      ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
      ∃ comp : (Fin L → Pos d × Pos d) → Fin L → ℝ → Phase d → ℝ,
        (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
        Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
          sol q.1 q.2.1 q.2.2) ∧
        (∀ᵐ ϖ ∂π, ∀ t ∈ Icc (-h) h, ∀ z, sol ϖ t z = (1 / (L : ℝ)) * ∑ j, comp ϖ j t z) ∧
        (∀ᵐ ϖ ∂π, ∀ j, ∀ t ∈ Icc (-h) h, IsProbDensity (comp ϖ j t)) ∧
        (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d),
          |ℓ ^ d * comp ϖ j (u * ℓ) (ℓ • y, v) - G u (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)|
            ≤ ε L) ∧
        (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d), comp ϖ j (u * ℓ) (ℓ • y, v) ≠ 0 →
          ∃ w ∈ tsupport (G u), ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ ε L)

end KineticRiesz.Impl.LaneH
