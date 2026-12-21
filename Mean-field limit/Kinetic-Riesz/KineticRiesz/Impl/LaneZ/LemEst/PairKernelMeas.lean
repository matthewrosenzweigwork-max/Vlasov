module

public import KineticRiesz.Impl.LaneZ.LemEst.CutScoreMeas
public import KineticRiesz.Impl.LaneZ.LemEst.TransMeasA
public import KineticRiesz.Frozen.LaneF.PairKernel
public import KineticRiesz.Frozen.LaneF.CenteredKernel
public import KineticRiesz.Frozen.LaneF.GridWeight
public import KineticRiesz.Frozen.Shared.densMeas
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# lem:est, LE-18m (lane Z): joint measurability of `centeredKernel` and `pairKernel` at a variable (clamped) time

`centeredKernel` contains `∫ y, J'(z.1, y.1) d(densMeas μ_{j,τ})`.  Writing `densMeas μ = volume.withDensity (ofReal ∘ μ)` as a
weighted Lebesgue integral (`integral_withDensity_eq_integral_toReal_smul`), measurability in the parameters `(τ, z.1)` is
`StronglyMeasurable.integral_prod_right` with the jointly measurable weight `(τ, y) ↦ μ_{j,clamp τ}(y)` (`measurable_compDens_clamp`).
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneZ.LemEst

variable {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
  {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- The parametric density integral `a ↦ ∫ J(x(a), y.1) d(densMeas μ_{j,clamp τ(a)}(y))` is measurable for measurable `τ`, `x`. -/
theorem measurable_densIntegral {α : Type*} [MeasurableSpace α]
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (j : Fin n) (h0 : 0 ≤ Tst)
    (hf₀ : Measurable f₀) {J : Pos d → Pos d → Pos d}
    (hJ : Measurable (fun p : Pos d × Pos d => J p.1 p.2))
    {τf : α → ℝ} {xf : α → Pos d} (hτ : Measurable τf) (hx : Measurable xf) :
    Measurable (fun a : α =>
      ∫ y, J (xf a) y.1 ∂(densMeas (compDens f₀ Ψ j (clampT Tst (τf a))))) := by
  have hrw : ∀ a : α, ∫ y, J (xf a) y.1 ∂(densMeas (compDens f₀ Ψ j (clampT Tst (τf a)))) =
      ∫ y, (ENNReal.ofReal (compDens f₀ Ψ j (clampT Tst (τf a)) y)).toReal • J (xf a) y.1 ∂volume := by
    intro a
    unfold densMeas
    refine integral_withDensity_eq_integral_toReal_smul ?_
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    exact ENNReal.measurable_ofReal.comp
      ((measurable_compDens_clamp hΨ j h0 hf₀).comp (measurable_prodMk_left (x := τf a)))
  have hw : Measurable (fun r : α × Phase d =>
      (ENNReal.ofReal (compDens f₀ Ψ j (clampT Tst (τf r.1)) r.2)).toReal) :=
    (ENNReal.measurable_ofReal.comp ((measurable_compDens_clamp hΨ j h0 hf₀).comp
      ((hτ.comp measurable_fst).prodMk measurable_snd))).ennreal_toReal
  have hJ' : Measurable (fun r : α × Phase d => J (xf r.1) r.2.1) :=
    hJ.comp ((hx.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hf : StronglyMeasurable (Function.uncurry fun (a : α) (y : Phase d) =>
      (ENNReal.ofReal (compDens f₀ Ψ j (clampT Tst (τf a)) y)).toReal • J (xf a) y.1) :=
    (hw.smul hJ').stronglyMeasurable
  have heq : (fun a : α => ∫ y, J (xf a) y.1 ∂(densMeas (compDens f₀ Ψ j (clampT Tst (τf a))))) =
      fun a => ∫ y, (ENNReal.ofReal (compDens f₀ Ψ j (clampT Tst (τf a)) y)).toReal • J (xf a) y.1
        ∂volume := funext hrw
  rw [heq]
  exact (hf.integral_prod_right (ν := (volume : Measure (Phase d)))).measurable

/-- Coordinate projections of `(τ, z, z')`. -/
theorem measurable_proj_z : Measurable (fun p : ℝ × Phase d × Phase d => p.2.1) :=
  measurable_fst.comp measurable_snd

theorem measurable_proj_z' : Measurable (fun p : ℝ × Phase d × Phase d => p.2.2) :=
  measurable_snd.comp measurable_snd

theorem measurable_proj_x : Measurable (fun p : ℝ × Phase d × Phase d => p.2.1.1) :=
  measurable_fst.comp (measurable_proj_z)

theorem measurable_proj_x' : Measurable (fun p : ℝ × Phase d × Phase d => p.2.2.1) :=
  measurable_fst.comp (measurable_proj_z')

theorem measurable_centeredAux_first {J : Pos d → Pos d → Pos d}
    (hJ : Measurable (fun p : Pos d × Pos d => J p.1 p.2)) :
    Measurable (fun p : ℝ × Phase d × Phase d => J p.2.1.1 p.2.2.1) :=
  hJ.comp (measurable_proj_x.prodMk measurable_proj_x')

theorem measurable_centeredAux_integral (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (j : Fin n)
    (h0 : 0 ≤ Tst) (hf₀ : Measurable f₀) {J : Pos d → Pos d → Pos d}
    (hJ : Measurable (fun p : Pos d × Pos d => J p.1 p.2)) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      ∫ y, J p.2.1.1 y.1 ∂(densMeas (compDens f₀ Ψ j (clampT Tst p.1)))) :=
  measurable_densIntegral hΨ j h0 hf₀ hJ (τf := fun p : ℝ × Phase d × Phase d => p.1)
    (xf := fun p : ℝ × Phase d × Phase d => p.2.1.1) measurable_fst measurable_proj_x

/-- `centeredKernel` at the clamped time `τ` is jointly measurable in `(τ, z, z')`. -/
theorem measurable_centeredKernel_clamp (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (j : Fin n)
    (h0 : 0 ≤ Tst) (hf₀ : Measurable f₀) {J : Pos d → Pos d → Pos d}
    (hJ : Measurable (fun p : Pos d × Pos d => J p.1 p.2)) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      centeredKernel f₀ N side Ψ J j (clampT Tst p.1) p.2.1 p.2.2) := by
  have h1 := measurable_centeredAux_first (d := d) hJ
  have h2 := measurable_centeredAux_integral hΨ j h0 hf₀ hJ
  have h3 : Measurable (fun p : ℝ × Phase d × Phase d =>
      J p.2.1.1 p.2.2.1 - ∫ y, J p.2.1.1 y.1 ∂(densMeas (compDens f₀ Ψ j (clampT Tst p.1)))) :=
    h1.sub h2
  exact h3.const_smul ((n : ℝ) * gridWeight N side j)

/-- The first summand of `pairKernel`. -/
theorem measurable_pairKernel_term (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (h0 : 0 ≤ Tst) {h : Phase d → ℝ} {χ : ℝ → ℝ} (H : ℝ) {φ : ℝ → ℝ} (b : ℝ)
    (hf₀ : Measurable f₀) (hh : Continuous h) (hχ : Continuous χ) (hφ : Continuous φ) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      cutScore f₀ h χ H Ψ i (clampT Tst p.1) p.2.1
        (centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j (clampT Tst p.1) p.2.1 p.2.2)) := by
  have hJ : Measurable (fun p : Pos d × Pos d => dyadicPiece s q hq φ b p.1 p.2) :=
    measurable_dyadicPiece_joint s q hq hφ b
  have hc := measurable_centeredKernel_clamp hΨ j h0 hf₀ (J := dyadicPiece s q hq φ b) hJ
  have hs := measurable_cutScore_clamp hΨ i h0 H hf₀ hh hχ
  exact hs.comp (measurable_fst.prodMk (measurable_proj_z.prodMk hc))

/-- `pairKernel` at the clamped time `τ` is jointly measurable in `(τ, z, z')`. -/
theorem measurable_pairKernel_clamp (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (h0 : 0 ≤ Tst) {h : Phase d → ℝ} {χ : ℝ → ℝ} (H : ℝ) {φ : ℝ → ℝ} (b : ℝ)
    (hf₀ : Measurable f₀) (hh : Continuous h) (hχ : Continuous χ) (hφ : Continuous φ) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst p.1) p.2.1 p.2.2) := by
  have t1 := measurable_pairKernel_term hΨ i j h0 H b hf₀ hh hχ hφ
  have t2 := measurable_pairKernel_term hΨ j i h0 H b hf₀ hh hχ hφ
  have hswap : Measurable (fun p : ℝ × Phase d × Phase d =>
      ((p.1, (p.2.2, p.2.1)) : ℝ × Phase d × Phase d)) :=
    measurable_fst.prodMk (measurable_proj_z'.prodMk measurable_proj_z)
  exact t1.add (t2.comp hswap)

end KineticRiesz.Impl.LaneZ.LemEst
