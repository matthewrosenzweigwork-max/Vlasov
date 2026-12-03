import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsConcrete
import TerminalFieldCoulomb.Hierarchy.LqABridge
import TerminalFieldCoulomb.Hierarchy.FluxForm

/-!
# The weighted `L^q` time identity for a general marked level equation (A65; the corresponding source passage)

## Design plan (what the existing abstract machinery supports)

The registered chain for the weighted `L^q` identity splits into a **generic** part and an
concrete part. The only place where "the mark `w` is a backward solution" enters is the weak
level equation `hweak` (`cmp_marked_eq`, `energy_identity_marked'`); everything after `hweak` is
generic in the density family `H`, the fluxes `J, C` and the scalar sources `S₁, S₂, S₃`:

1. `energy_identity_flux` (FluxForm): `hweak` ⇒ convexity-sandwich identity at any `C³` convex-type
   `Θ`, with flux field `A = H·retField − ν∑(DH e)e + ∑ vIn (J+C)` and `B = S₁+S₂+S₃`
   (`H` only continuous in `(s,Z)` on `[0,T]`, fluxes only measurable and majorised).
2. `energy_identity_thetaEps_of` + `lq_fixed_chi_limit'` (`ε → 0` at fixed cutoff `χ`).
3. `ExhaustionData.limit` (`χₙ → 1`), then `lqA'_eq_q_lqRHSDens` / `integral_q_lqRHSDens`.

This file wires 1–3 with NO backward-solution hypothesis and NO restriction on the sources:

* `fixedChiIdentity_of_weak`: the registered `FixedChiIdentity` for `u = (e^φ H)^q`, `a = lqA'`,
  `bd = lqBd'` from `hweak` alone (all fields are time-pre-clamped data, as consumed by
  `lq_fixed_chi_limit'`; a consumer clamps with `tclamp T`).
* `lq_integrated_identity_of_weak`: `N(t) = N(0) + ∫₀ᵗ ∫ a` from `ExhaustionData`.
* `lq_integrated_identity_lqRHS_of_weak`: the same with `∫ a = q · lqRHS …` in the exact form
  consumed by `lq_rhs_le` / `norm_ineq_of_lq_identity`, for any scalar sources `S₁ S₂ S₃` with
  `e^φ B = S₁ + S₂ + S₃` (the pointwise relation of `lqA'_eq_q_lqRHSDens`).

## What a cube-side consumer still has to supply (NOT done here)

* `hweak` for `H_k` of the path-weighted density `F_N` with marks `w = e^{d(u−m)}`: the marked
  equation with `(∂_s + v·∇ + E·∇_v + νΔ_v) w = νd²|∇_v u|² w` (the corresponding source passage), i.e. the cube analogue
  of `cmp_marked_eq`, with the compensator (`j ≤ k`) and the diffusion source
  `(N−k)νd²∫|∇u|²w H_{k+1}` placed in `S₁,S₂,S₃` (the `j > k` compensator cancels exactly);
  at level `k = 0` too. This is the main new mathematics (forward equation with scalar potential
  `−d∑ c_j·∇_v u_j` from `pathWeighted_forward_eq`, then the marginalisation).
* Regularity of `H_k` (`C²` slices, joint continuity of `H, DH`): from
  `cube_smooth_regularity_concrete_all`; flux/source measurability and the continuous majorant `M`.
* `ExhaustionData` (`int_u, int_a, bound_a, bound_bd`) and the integrability `hI1–hI4`: the cube
  analogue of `lq_bounds_of_families` (poly-weighted flux bounds, `Gp = G_L`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential
open scoped RealInnerProductSpace

variable {k : ℕ} {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space}

/-- **Fixed-cutoff weighted `L^q` identity for a general marked level equation** (A65). The only
equation input is the weak form `hweak` of the level-`k` density `H` with fluxes `Jc, Cc` and
arbitrary scalar sources `S1 S2 S3`; the mark and the sources enter only through `hweak`. -/
theorem fixedChiIdentity_of_weak {T ν : ℝ} (hT : 0 < T)
    (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) (hE : Continuous (uncurry E))
    {H : ℝ → (Fin k → Phase1) → ℝ} (hHc : Continuous (uncurry H))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2)
    (hH2 : ∀ s, ContDiff ℝ 2 (H s)) (hH0 : ∀ s ∈ Icc 0 T, ∀ Z, 0 ≤ H s Z)
    {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space} {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hS1 : Measurable fun p : ℝ × (Fin k → Phase1) => S1 p.1 p.2)
    (hS2 : Measurable fun p : ℝ × (Fin k → Phase1) => S2 p.1 p.2)
    (hS3 : Measurable fun p : ℝ × (Fin k → Phase1) => S3 p.1 p.2)
    {M : ℝ → (Fin k → Phase1) → ℝ} (hMc : Continuous (uncurry M))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ M r Z ∧ ‖Cc r Z i‖ ≤ M r Z) ∧ |S1 r Z| ≤ M r Z ∧ |S2 r Z| ≤ M r Z ∧
        |S3 r Z| ≤ M r Z)
    (hweak : ∀ ψt : (Fin k → Phase1) → ℝ, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
      ∀ t ∈ Icc 0 T, ∫ Z, ψt Z * H t Z = (∫ Z, ψt Z * H 0 Z) +
        ∫ s in Icc 0 t, ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a N E s Z * H s Z) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Jc s Z i))) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Cc s Z i))) +
          (∫ Z, ψt Z * S1 s Z) + (∫ Z, ψt Z * S2 s Z) + ∫ Z, ψt Z * S3 s Z))
    {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z) :
    FixedChiIdentity (volume : Measure (Fin k → Phase1)) T χ
      (fun t z => (Real.exp (φ z) * H t z) ^ q)
      (fun r => lqA' ν φ (H r) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φ (H r) (χ n) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)) := by
  have hT0 : 0 ≤ T := hT.le
  have hHcO : ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ) := hHc.continuousOn
  have hHdO : ContinuousOn (fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2)
      (Icc 0 T ×ˢ univ) := hHd.continuousOn
  have hMcO : ContinuousOn (uncurry M) (Icc 0 T ×ˢ univ) := hMc.continuousOn
  have hJm' : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i := hJm
  have hBm : Measurable fun p : ℝ × (Fin k → Phase1) => S1 p.1 p.2 + S2 p.1 p.2 + S3 p.1 p.2 :=
    (hS1.add hS2).add hS3
  have hM3 : Continuous (uncurry fun r Z => 3 * M r Z) :=
    continuous_const.mul hMc
  have hbd3 : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ 3 * M r Z ∧ ‖Cc r Z i‖ ≤ 3 * M r Z) ∧
        |S1 r Z + S2 r Z + S3 r Z| ≤ 3 * M r Z := by
    intro r hr
    filter_upwards [hbd r hr] with Z hZ
    obtain ⟨hJC, h1, h2, h3⟩ := hZ
    have hM0 : 0 ≤ M r Z := (abs_nonneg _).trans h1
    refine ⟨fun i => ⟨(hJC i).1.trans (by linarith), (hJC i).2.trans (by linarith)⟩, ?_⟩
    refine (abs_add_three _ _ _).trans ?_
    linarith
  intro n t ht
  have hpre : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      (∫ z, χ n z * thetaEps q ε (Real.exp (φ z) * H t z)) -
          ∫ z, χ n z * thetaEps q ε (Real.exp (φ z) * H 0 z) =
        ∫ r in Ioc 0 t, lqEllAt ν φ (H r) (χ n) (retField ψ ζ a N E r) (Jc r) (Cc r)
          (fun Z => S1 r Z + S2 r Z + S3 r Z)
          (thP1 q ε) (thP2 q ε) (thPΦ q ε) (thPG q ε) := by
    intro ε hε t ht
    have key := energy_identity_flux (ψ := ψ) (ζ := ζ) (a := a) (N := N) (E := E) hT
      (H := H) hHcO hHdO (fun s _ => hH2 s) hψ hζ ha hE (Jf := Jc) (Cf := Cc) (S1 := S1)
      (S2 := S2) (S3 := S3) hJm hCm hS1 hS2 hS3 (M := M) hMcO hbd
      (e := fun z => Real.exp (φ z)) (χ := χ n) (Real.contDiff_exp.comp hφ) (hχ n) (hχc n)
      (hχ0 n) (contDiff_thetaEps hε.1 3) (thetaEps_tangent hε.1 hq) (hweak := hweak) t ht
    refine energy_identity_thetaEps_of (T := T) hψ hζ ha hE (Hf := H) (Jf := Jc)
      (Cf := Cc) (Bf := fun r Z => S1 r Z + S2 r Z + S3 r Z) (fun s _ => hH2 s)
      (fun r _ i => (hJm' i).comp measurable_prodMk_left)
      (fun r _ i => (hCm i).comp measurable_prodMk_left)
      (fun r _ => hBm.comp measurable_prodMk_left) (M := fun r Z => 3 * M r Z) hM3.continuousOn
      hbd3 hφ (hχ n) (hχc n) hε.1 ht ?_
    exact key
  exact lq_fixed_chi_limit' hT0 hψ hζ ha hE hHc hHd hH2 hH0 hJm' hCm hBm hM3 hbd3
    hφ (hχ n) (hχc n) hq hpre ht


/-- **Integrated weighted `L^q` identity for a general marked level equation** (A65):
`N(t) = N(0) + ∫₀ᵗ ∫ a` for `u = (e^φ H)^q`, `a = lqA'`, given the registered `ExhaustionData`
(the uniform `L¹` bounds / integrability that are consumer-side inputs). -/
theorem lq_integrated_identity_of_weak {T ν : ℝ} (hT : 0 < T)
    (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) (hE : Continuous (uncurry E))
    {H : ℝ → (Fin k → Phase1) → ℝ} (hHc : Continuous (uncurry H))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2)
    (hH2 : ∀ s, ContDiff ℝ 2 (H s)) (hH0 : ∀ s ∈ Icc 0 T, ∀ Z, 0 ≤ H s Z)
    {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space} {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hS1 : Measurable fun p : ℝ × (Fin k → Phase1) => S1 p.1 p.2)
    (hS2 : Measurable fun p : ℝ × (Fin k → Phase1) => S2 p.1 p.2)
    (hS3 : Measurable fun p : ℝ × (Fin k → Phase1) => S3 p.1 p.2)
    {M : ℝ → (Fin k → Phase1) → ℝ} (hMc : Continuous (uncurry M))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ M r Z ∧ ‖Cc r Z i‖ ≤ M r Z) ∧ |S1 r Z| ≤ M r Z ∧ |S2 r Z| ≤ M r Z ∧
        |S3 r Z| ≤ M r Z)
    (hweak : ∀ ψt : (Fin k → Phase1) → ℝ, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
      ∀ t ∈ Icc 0 T, ∫ Z, ψt Z * H t Z = (∫ Z, ψt Z * H 0 Z) +
        ∫ s in Icc 0 t, ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a N E s Z * H s Z) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Jc s Z i))) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Cc s Z i))) +
          (∫ Z, ψt Z * S1 s Z) + (∫ Z, ψt Z * S2 s Z) + ∫ Z, ψt Z * S3 s Z))
    {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z)
    (hED : ExhaustionData (volume : Measure (Fin k → Phase1)) T χ
      (fun t z => (Real.exp (φ z) * H t z) ^ q) (fun r => lqA' ν φ (H r) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q)) (fun n r => lqBd' ν φ (H r) (χ n) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q))) :
    IntervalIntegrable (fun r => ∫ x, lqA' ν φ (H r) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q) x) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, (Real.exp (φ x) * H t x) ^ q) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, (Real.exp (φ x) * H t x) ^ q =
        (∫ x, (Real.exp (φ x) * H 0 x) ^ q) +
          ∫ r in (0 : ℝ)..t, ∫ x, lqA' ν φ (H r) (retField ψ ζ a N E r) (Jc r) (Cc r)
            (fun Z => S1 r Z + S2 r Z + S3 r Z)
            (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
            (fun x => (q - 2) * x ^ q) x := by
  have := isAddHaar_volume_markCarrier k
  exact hED.limit hT.le (fixedChiIdentity_of_weak hT hψ hζ ha hE hHc hHd hH2 hH0 hJm hCm hS1 hS2 hS3 hMc hbd hweak hφ hq hχ hχc hχ0)


/-- **The integrated weighted `L^q` identity in `lqRHS` form** (A65; the corresponding source passage): for the general
marked level equation `hweak` (any mark, any scalar sources `S₁ S₂ S₃`, in lqRHS form with
`Pⱼ = e^φ Sⱼ`),
`N(t) = N(0) + ∫₀ᵗ q · lqRHS …` — exactly the shape consumed by `lq_rhs_le` and
`norm_ineq_of_lq_identity`. Residual inputs: the registered `ExhaustionData` and the integrability
of the four `lqRHS` integrands (`hI1`–`hI4` of `lqAbsorbedData_level`) for `r ∈ [0,T]`. -/
theorem lq_integrated_identity_lqRHS_of_weak {T ν : ℝ} (hT : 0 < T)
    (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) (hE : Continuous (uncurry E))
    {H : ℝ → (Fin k → Phase1) → ℝ} (hHc : Continuous (uncurry H))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2)
    (hH2 : ∀ s, ContDiff ℝ 2 (H s)) (hH0 : ∀ s ∈ Icc 0 T, ∀ Z, 0 ≤ H s Z)
    {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space} {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hS1 : Measurable fun p : ℝ × (Fin k → Phase1) => S1 p.1 p.2)
    (hS2 : Measurable fun p : ℝ × (Fin k → Phase1) => S2 p.1 p.2)
    (hS3 : Measurable fun p : ℝ × (Fin k → Phase1) => S3 p.1 p.2)
    {M : ℝ → (Fin k → Phase1) → ℝ} (hMc : Continuous (uncurry M))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ M r Z ∧ ‖Cc r Z i‖ ≤ M r Z) ∧ |S1 r Z| ≤ M r Z ∧ |S2 r Z| ≤ M r Z ∧
        |S3 r Z| ≤ M r Z)
    (hweak : ∀ ψt : (Fin k → Phase1) → ℝ, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
      ∀ t ∈ Icc 0 T, ∫ Z, ψt Z * H t Z = (∫ Z, ψt Z * H 0 Z) +
        ∫ s in Icc 0 t, ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a N E s Z * H s Z) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Jc s Z i))) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Cc s Z i))) +
          (∫ Z, ψt Z * S1 s Z) + (∫ Z, ψt Z * S2 s Z) + ∫ Z, ψt Z * S3 s Z))
    {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z)
    (hED : ExhaustionData (volume : Measure (Fin k → Phase1)) T χ
      (fun t z => (Real.exp (φ z) * H t z) ^ q)
      (fun r => lqA' ν φ (H r) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φ (H r) (χ n) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)))
    (hI1 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 2) *
      ∑ i, ‖velSlot (fderiv ℝ (expWt φ (H r)) x) i‖ ^ 2) (volume : Measure (Fin k → Phase1)))
    (hI2 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ q *
      (fun x => fderiv ℝ φ x (retField ψ ζ a N E r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) x) (volume : Measure (Fin k → Phase1)))
    (hI3 : ∀ r ∈ Icc 0 T, ∀ i, Integrable (fun x =>
      (q - 1) * expWt φ (H r) x ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φ (H r)) x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫ +
      expWt φ (H r) x ^ (q - 1) * ⟪velSlot (fderiv ℝ φ x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫) (volume : Measure (Fin k → Phase1)))
    (hI4 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 1) *
      (Real.exp (φ x) * S1 r x + Real.exp (φ x) * S2 r x + Real.exp (φ x) * S3 r x))
      (volume : Measure (Fin k → Phase1))) :
    ∀ t ∈ Icc 0 T, ∫ x, (Real.exp (φ x) * H t x) ^ q =
      (∫ x, (Real.exp (φ x) * H 0 x) ^ q) +
        ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a N E r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
          (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z) := by
  have := isAddHaar_volume_markCarrier k
  intro t ht
  have h := (lq_integrated_identity_of_weak hT hψ hζ ha hE hHc hHd hH2 hH0 hJm hCm hS1 hS2 hS3 hMc hbd hweak hφ hq hχ hχc hχ0 hED).2.2 t ht
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hr' : r ∈ Icc 0 T := by
    rw [uIcc_of_le ht.1] at hr
    exact ⟨hr.1, hr.2.trans ht.2⟩
  have hpt : ∀ x, lqA' ν φ (H r) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q) x =
      q * lqRHSDens ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a N E r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
          (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z) x := by
    intro x
    refine lqA'_eq_q_lqRHSDens hq φ (H r) (retField ψ ζ a N E r) (Jc r) (Cc r)
      (fun Z => S1 r Z + S2 r Z + S3 r Z) (fun Z => Real.exp (φ Z) * S1 r Z)
      (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z) x
      (mul_nonneg (Real.exp_pos _).le (hH0 r hr' x)) (by ring)
  simp only [hpt]
  exact integral_q_lqRHSDens (hI1 r hr') (hI2 r hr') (hI3 r hr') (hI4 r hr')

end TerminalFieldCoulomb.Cube
