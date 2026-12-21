module

public import KineticRiesz.Impl.LaneZ.LemEst.BackFlow
public import KineticRiesz.Frozen.LaneF.CutScore
public import KineticRiesz.Frozen.LaneF.CompDens
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# lem:est, LE-18m (lane Z): joint measurability of the cut-off score

`cutScore f₀ h χ H Ψ i τ w k = χ(H log n h(Ψ_{i,τ,0} w)) · (if 0 < μ_{i,τ}(w) then ∂_v log μ_{i,τ}(w) k else 0)`.
At a positivity point `log μ_{i,τ}` is `v`-differentiable (`μ_{i,τ} ∈ C²` for `τ ∈ [0,T*]`, `IsCompFlow.regular`), so the score is the pointwise limit
of the difference quotients `m (g(w.1, w.2 + k/m) - g(w))`, each jointly measurable in `(τ, w, k)` by `measurable_compDens_clamp`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneZ.LemEst

variable {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
  {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- At a positivity point of `μ_{i,τ}` (`τ ∈ [0,T*]`) the velocity score `∂_v log μ_{i,τ}` exists. -/
theorem differentiableAt_log_compDens (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) Tst) {w : Phase d} (hw : 0 < compDens f₀ Ψ i τ w) :
    DifferentiableAt ℝ (fun v : Pos d => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2 := by
  obtain ⟨B, R, hreg⟩ := hΨ.regular
  have hc : ContDiff ℝ 2 (compDens f₀ Ψ i τ) := (hreg i τ hτ).1
  have hd : Differentiable ℝ (compDens f₀ Ψ i τ) := hc.differentiable (by simp)
  have hpair : DifferentiableAt ℝ (fun v : Pos d => ((w.1, v) : Phase d)) w.2 :=
    (differentiableAt_const w.1).prodMk differentiableAt_id
  have h1 : DifferentiableAt ℝ (fun v : Pos d => compDens f₀ Ψ i τ (w.1, v)) w.2 :=
    DifferentiableAt.comp (g := compDens f₀ Ψ i τ) (f := fun v : Pos d => ((w.1, v) : Phase d)) w.2
      (hd (w.1, w.2)) hpair
  exact h1.log (ne_of_gt hw)

/-- The difference-quotient limit of the velocity score at a positivity point. -/
theorem tendsto_score_quotient (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) Tst) {w : Phase d} (hw : 0 < compDens f₀ Ψ i τ w) (k : Pos d) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) *
        (Real.log (compDens f₀ Ψ i τ (w.1, w.2 + (1 / ((m : ℝ) + 1)) • k)) -
          Real.log (compDens f₀ Ψ i τ w)))
      atTop (𝓝 (fderiv ℝ (fun v : Pos d => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2 k)) := by
  have hdiff := differentiableAt_log_compDens hΨ i hτ hw
  set φ : Pos d → ℝ := fun v => Real.log (compDens f₀ Ψ i τ (w.1, v)) with hφdef
  have hφ : HasFDerivAt φ (fderiv ℝ φ w.2) (w.2 + (0 : ℝ) • k) := by
    rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => w.2 + t • k) ((1 : ℝ) • k) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const k).const_add w.2
  have hcomp0 : HasDerivAt (φ ∘ fun t : ℝ => w.2 + t • k) (fderiv ℝ φ w.2 ((1 : ℝ) • k)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ hl
  have hcomp : HasDerivAt (fun t : ℝ => φ (w.2 + t • k)) (fderiv ℝ φ w.2 k) 0 := by
    rw [one_smul] at hcomp0; exact hcomp0
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp)
  have ht : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun m => ne_of_gt (by positivity))⟩
  refine (hslope.comp ht).congr (fun m => ?_)
  simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, hφdef, zero_smul, add_zero]

/-- The cut-off score is jointly measurable in `(τ, w, k)` (time clamped to `[0,T*]`). -/
theorem measurable_cutScore_clamp (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) (h0 : 0 ≤ Tst)
    {h : Phase d → ℝ} {χ : ℝ → ℝ} (H : ℝ) (hf₀ : Measurable f₀) (hh : Continuous h)
    (hχ : Continuous χ) :
    Measurable (fun p : ℝ × Phase d × Pos d =>
      cutScore f₀ h χ H Ψ i (clampT Tst p.1) p.2.1 p.2.2) := by
  unfold cutScore
  have hback : Measurable (fun p : ℝ × Phase d × Pos d => Ψ i (clampT Tst p.1) 0 p.2.1) :=
    (measurable_backflow hΨ i h0).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hfac1 : Measurable (fun p : ℝ × Phase d × Pos d =>
      χ (H * Real.log n * h (Ψ i (clampT Tst p.1) 0 p.2.1))) :=
    hχ.measurable.comp (measurable_const.mul (hh.measurable.comp hback))
  refine hfac1.mul ?_
  -- the score factor
  have hdens : Measurable (fun p : ℝ × Phase d × Pos d => compDens f₀ Ψ i (clampT Tst p.1) p.2.1) :=
    (measurable_compDens_clamp hΨ i h0 hf₀).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hg : Measurable (fun p : ℝ × Phase d => Real.log (compDens f₀ Ψ i (clampT Tst p.1) p.2)) :=
    Real.measurable_log.comp (measurable_compDens_clamp hΨ i h0 hf₀)
  have hP : MeasurableSet {p : ℝ × Phase d × Pos d | 0 < compDens f₀ Ψ i (clampT Tst p.1) p.2.1} :=
    measurableSet_lt measurable_const hdens
  have hQ : ∀ m : ℕ, Measurable (fun p : ℝ × Phase d × Pos d => ((m : ℝ) + 1) *
      (Real.log (compDens f₀ Ψ i (clampT Tst p.1) (p.2.1.1, p.2.1.2 + (1 / ((m : ℝ) + 1)) • p.2.2)) -
        Real.log (compDens f₀ Ψ i (clampT Tst p.1) p.2.1))) := by
    intro m
    have hshift : Measurable (fun p : ℝ × Phase d × Pos d =>
        ((p.1, (p.2.1.1, p.2.1.2 + (1 / ((m : ℝ) + 1)) • p.2.2)) : ℝ × Phase d)) := by
      refine measurable_fst.prodMk (Measurable.prodMk ?_ ?_)
      · exact (measurable_fst.comp (measurable_fst.comp measurable_snd))
      · have hk : Measurable (fun p : ℝ × Phase d × Pos d => (1 / ((m : ℝ) + 1)) • p.2.2) :=
          by fun_prop
        exact (measurable_snd.comp (measurable_fst.comp measurable_snd)).add hk
    exact measurable_const.mul ((hg.comp hshift).sub (hg.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))))
  refine measurable_of_tendsto_metrizable
    (f := fun (m : ℕ) (p : ℝ × Phase d × Pos d) =>
      if 0 < compDens f₀ Ψ i (clampT Tst p.1) p.2.1 then ((m : ℝ) + 1) *
        (Real.log (compDens f₀ Ψ i (clampT Tst p.1) (p.2.1.1, p.2.1.2 + (1 / ((m : ℝ) + 1)) • p.2.2)) -
          Real.log (compDens f₀ Ψ i (clampT Tst p.1) p.2.1)) else 0)
    (fun m => Measurable.ite hP (hQ m) measurable_const) ?_
  refine tendsto_pi_nhds.2 (fun p => ?_)
  by_cases hp : 0 < compDens f₀ Ψ i (clampT Tst p.1) p.2.1
  · simp only [hp, ↓reduceIte]
    exact tendsto_score_quotient hΨ i (clampT_mem h0 p.1) hp p.2.2
  · simp only [hp, ↓reduceIte]
    exact tendsto_const_nhds

end KineticRiesz.Impl.LaneZ.LemEst
