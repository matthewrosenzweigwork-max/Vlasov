module

public import KineticRiesz.Impl.LaneZ.LemEst.PairKernelMeas
public import KineticRiesz.Frozen.LaneF.TransKernel
public import KineticRiesz.Frozen.LaneF.IsDyadicPartition
public import KineticRiesz.Frozen.Shared.densMeas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# lem:est, LE-18m, node (m1) (lane Z): `hF` for `V` and `U`

For `t ∈ [0,T*]` and `u ∈ (0, τ]` with `t + τ ≤ T*` the kernel `transKernel … t u z z' = pairKernel … (t+u) (Ψ_{i,t,t+u} z) (Ψ_{j,t,t+u} z')`
agrees with the same expression in which every time is clamped to `[0,T*]`; the clamped expression is jointly measurable in `(u, z, z')`
(`measurable_flow_uncurry`, `measurable_pairKernel_clamp`).  Hence `(z,z',u) ↦ transKernel … u z z'` (and the one-fixed sections) is
`AEStronglyMeasurable` for `μ ⊗ volume|_{(0,τ]}`: exactly the hypothesis `hF` of LE-18a at the three measures of eq:avg.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open KineticRiesz KineticRiesz.LaneF

namespace KineticRiesz.Impl.LaneZ.LemEst

/-- A function that agrees on `Ω × S` with a measurable real function is a.e. strongly measurable for `μ ⊗ volume|_S`. -/
theorem aesm_prod_restrict_of_eqOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {S : Set ℝ} (hS : MeasurableSet S) {G G' : Ω × ℝ → ℝ} (hG' : Measurable G')
    (hEq : ∀ ω u, u ∈ S → G (ω, u) = G' (ω, u)) :
    AEStronglyMeasurable G (μ.prod (volume.restrict S)) := by
  refine hG'.aestronglyMeasurable.congr ?_
  have hsub : {x : Ω × ℝ | ¬ (G' x = G x)} ⊆ (univ : Set Ω) ×ˢ Sᶜ := by
    rintro ⟨ω, u⟩ hx
    refine ⟨mem_univ _, fun hu => hx ?_⟩
    exact (hEq ω u hu).symm
  have h0 : (μ.prod (volume.restrict S)) ((univ : Set Ω) ×ˢ Sᶜ) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply hS.compl, Set.compl_inter_self, measure_empty, mul_zero]
  exact ae_iff.2 (measure_mono_null hsub h0)

variable {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {N : ℕ}
  {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- The clamped kernel is jointly measurable in `(u, z, z')`. -/
theorem measurable_transKernel_clamp (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) {h : Phase d → ℝ} {χ : ℝ → ℝ} (H : ℝ) {φ : ℝ → ℝ} (b : ℝ)
    (hf₀ : Measurable f₀) (hh : Continuous h) (hχ : Continuous χ) (hφ : Continuous φ) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst (t + p.1))
        (Ψ i t (max t (min (t + p.1) Tst)) p.2.1) (Ψ j t (max t (min (t + p.1) Tst)) p.2.2)) := by
  have h0 : 0 ≤ Tst := ht.1.trans ht.2
  have hi : Measurable (fun p : ℝ × Phase d × Phase d =>
      Ψ i t (max t (min (t + p.1) Tst)) p.2.1) :=
    (measurable_flow_uncurry hΨ i ht).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hj : Measurable (fun p : ℝ × Phase d × Phase d =>
      Ψ j t (max t (min (t + p.1) Tst)) p.2.2) :=
    (measurable_flow_uncurry hΨ j ht).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hτ : Measurable (fun p : ℝ × Phase d × Phase d => t + p.1) := measurable_const.add measurable_fst
  exact (measurable_pairKernel_clamp hΨ i j h0 H b hf₀ hh hχ hφ).comp (hτ.prodMk (hi.prodMk hj))

/-- On `0 ≤ u`, `t + u ≤ T*` the kernel equals its clamped form. -/
theorem transKernel_eq_clamp {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (hu : 0 ≤ u) (hut : t + u ≤ Tst)
    {h : Phase d → ℝ} {χ : ℝ → ℝ} (H : ℝ) {φ : ℝ → ℝ} (b : ℝ) (i j : Fin n) (z z' : Phase d) :
    transKernel s hq f₀ h χ H φ N side Ψ b i j t u z z' =
      pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst (t + u))
        (Ψ i t (max t (min (t + u) Tst)) z) (Ψ j t (max t (min (t + u) Tst)) z') := by
  have hmem : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], hut⟩
  have hmax : max t (min (t + u) Tst) = t + u := by
    rw [min_eq_left hut, max_eq_right (by linarith)]
  rw [clampT_of_mem hmem, hmax]
  rfl

/-- (m1), core form: `hF` of LE-18a for the kernel `u ↦ transKernel … t u z z'` against `μ ⊗ volume|_{(0,τ]}`, where the phases `(z,z')` are
parametrised by a measurable map `ι : Ω → Phase d × Phase d` (joint: `ι = id`; one-fixed: `ι z = (z, z')`, `ι z' = (z, z')`). -/
theorem aesm_transKernel (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    {t τ : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (hτT : t + τ ≤ Tst)
    {h : Phase d → ℝ} {χ : ℝ → ℝ} (H : ℝ) {φ : ℝ → ℝ} (b : ℝ)
    (hf₀ : Measurable f₀) (hh : Continuous h) (hχ : Continuous χ) (hφ : Continuous φ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (ι : Ω → Phase d × Phase d)
    (hι : Measurable ι) :
    AEStronglyMeasurable (fun r : Ω × ℝ =>
      transKernel s hq f₀ h χ H φ N side Ψ b i j t r.2 (ι r.1).1 (ι r.1).2)
      (μ.prod (volume.restrict (Ioc (0 : ℝ) τ))) := by
  refine aesm_prod_restrict_of_eqOn μ measurableSet_Ioc
    (G' := fun r : Ω × ℝ => pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst (t + r.2))
        (Ψ i t (max t (min (t + r.2) Tst)) (ι r.1).1) (Ψ j t (max t (min (t + r.2) Tst)) (ι r.1).2)) ?_ ?_
  · exact (measurable_transKernel_clamp hΨ i j ht H b hf₀ hh hχ hφ).comp
      (measurable_snd.prodMk (hι.comp measurable_fst))
  · intro ω u hu
    exact transKernel_eq_clamp ht hu.1.le (by linarith [hu.2]) H b i j _ _

end KineticRiesz.Impl.LaneZ.LemEst
