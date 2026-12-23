module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.LaneF.AvgU
public import KineticRiesz.Frozen.LaneF.GradL
public import KineticRiesz.Frozen.LaneF.TransKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# lem:est (lane P, helper S3): differentiation of the time average `avgU` in the velocity (for 10g and the `gradL` formula of LE-20)

Generic, premise-free helpers (no flow content):
* `hasFDerivAt_wavg`: differentiation under `∫_0^L (1 - u/L) f(u, v) du` with a uniform derivative bound near `v₀`.
* `aestronglyMeasurable_fderiv_of_ae_diff`: `u ↦ fderiv (f u) v₀` is a.e.-strongly measurable when `u ↦ f u v` is
  (near `v₀`) and `f u` is a.e. differentiable at `v₀` (finite-dimensional difference quotients).
* `hasFDerivAt_avgU_of_uniform`: the shape of the frozen `avgU`/`gradL`: with `f u v = transKernel … u (z.1, v) z'`, a uniform
  bound on `‖∂_v transKernel‖` near `z.2` (the C_n form of LE-17b v2 together with T's 17b-flow/17b-score discharges)
  gives `DifferentiableAt (v ↦ avgU …) z.2` (conjunct of 10g) AND the formula `gradL = ∫ (1-u/√b) ∂_v transKernel du`
  that LE-20 and LE-19 consume.  This file is a checked helper (never a provider): the hypotheses are discharged downstream.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF

/-- Differentiation under the weighted time average `∫_0^L (1 - u/L) f(u, v) du` (the shape of `avgU`):
if `v ↦ f u v` is differentiable near `v₀` with a uniformly bounded derivative, for a.e. `u`, then the average is
differentiable at `v₀` with derivative the average of the derivatives. -/
theorem hasFDerivAt_wavg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E → ℝ)
    {L : ℝ} (hL : 0 < L) (v₀ : E) {ε Cb : ℝ} (hε : 0 < ε)
    (hmeas : ∀ v ∈ ball v₀ ε, AEStronglyMeasurable (fun u => f u v) (volume.restrict (Ioc 0 L)))
    (hint : IntervalIntegrable (fun u => f u v₀) volume 0 L)
    (hdiff : ∀ u ∈ Ioc 0 L, ∀ v ∈ ball v₀ ε, DifferentiableAt ℝ (f u) v)
    (hbd : ∀ u ∈ Ioc 0 L, ∀ v ∈ ball v₀ ε, ‖fderiv ℝ (f u) v‖ ≤ Cb)
    (hF'm : AEStronglyMeasurable (fun u => fderiv ℝ (f u) v₀) (volume.restrict (Ioc 0 L))) :
    HasFDerivAt (fun v => ∫ u in (0 : ℝ)..L, (1 - u / L) * f u v)
      (∫ u in (0 : ℝ)..L, (1 - u / L) • fderiv ℝ (f u) v₀) v₀ := by
  simp only [intervalIntegral.integral_of_le hL.le]
  have hw : Continuous (fun u : ℝ => 1 - u / L) := by fun_prop
  have hwb : ∀ u ∈ Ioc (0 : ℝ) L, |1 - u / L| ≤ 1 := fun u hu => by
    rw [abs_le]
    constructor
    · have : u / L ≤ 1 := (div_le_one hL).2 hu.2
      linarith
    · have : 0 ≤ u / L := div_nonneg hu.1.le hL.le
      linarith
  have hint' : Integrable (fun u => f u v₀) (volume.restrict (Ioc 0 L)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).1 hint
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioc 0 L))
    (F := fun v u => (1 - u / L) * f u v) (F' := fun v u => (1 - u / L) • fderiv ℝ (f u) v)
    (x₀ := v₀) (bound := fun _ => Cb) (s := ball v₀ ε) (ball_mem_nhds v₀ hε)
    (Filter.eventually_of_mem (ball_mem_nhds v₀ hε) fun v hv =>
      hw.aestronglyMeasurable.mul (hmeas v hv))
    (hint'.bdd_mul (c := 1) hw.aestronglyMeasurable ?_)
    (hw.aestronglyMeasurable.smul hF'm)
    ?_ (integrable_const Cb) ?_
  · exact key
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => by
      simpa using hwb u hu)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu v hv => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |1 - u / L| * ‖fderiv ℝ (f u) v‖ ≤ 1 * Cb :=
          mul_le_mul (hwb u hu) (hbd u hu v hv) (norm_nonneg _) zero_le_one
      _ = Cb := one_mul _
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu v hv => ?_)
    exact ((hdiff u hu v hv).hasFDerivAt).const_mul (1 - u / L)


theorem clm_eq_sum_proj {d : ℕ} (φ : Pos d →L[ℝ] ℝ) :
    φ = ∑ c : Fin d, (φ (EuclideanSpace.single c (1 : ℝ))) • (EuclideanSpace.proj c : Pos d →L[ℝ] ℝ) := by
  ext x
  have hx : x = ∑ c : Fin d, x c • EuclideanSpace.single c (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using this.symm
  conv_lhs => rw [hx]
  simp [map_sum, mul_comm]

/-- The directional difference quotients at `v₀` converge to `fderiv` applied to `single c 1`. -/
theorem tendsto_quot {d : ℕ} {g : Pos d → ℝ} {v₀ : Pos d} (hg : DifferentiableAt ℝ g v₀) (c : Fin d) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) *
      (g (v₀ + (1 / ((m : ℝ) + 1)) • EuclideanSpace.single c (1 : ℝ)) - g v₀)) atTop
      (𝓝 (fderiv ℝ g v₀ (EuclideanSpace.single c (1 : ℝ)))) := by
  set w : Pos d := EuclideanSpace.single c (1 : ℝ)
  have hpath : HasDerivAt (fun r : ℝ => v₀ + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v₀
  have hcomp : HasDerivAt (fun r : ℝ => g (v₀ + r • w)) (fderiv ℝ g v₀ w) 0 := by
    have h1 : HasFDerivAt g (fderiv ℝ g v₀) (v₀ + (0 : ℝ) • w) := by simpa using hg.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hpath
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp)
  have ht : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun m => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
  refine (hs.comp ht).congr fun m => ?_
  simp [one_div, add_comm]

/-- Measurability of `u ↦ fderiv (f u) v₀` from measurability of `u ↦ f u v` near `v₀` and a.e. differentiability. -/
theorem aestronglyMeasurable_fderiv_of_ae_diff {d : ℕ} (f : ℝ → Pos d → ℝ) (μ : Measure ℝ) (v₀ : Pos d)
    (hmeas : ∀ᶠ v in 𝓝 v₀, AEStronglyMeasurable (fun u => f u v) μ)
    (hdiff : ∀ᵐ u ∂μ, DifferentiableAt ℝ (f u) v₀) :
    AEStronglyMeasurable (fun u => fderiv ℝ (f u) v₀) μ := by
  have hv : ∀ c : Fin d, Tendsto (fun m : ℕ => v₀ + (1 / ((m : ℝ) + 1)) • EuclideanSpace.single c (1 : ℝ))
      atTop (𝓝 v₀) := by
    intro c
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
      (EuclideanSpace.single c (1 : ℝ))
    simpa using h1.const_add v₀
  have hev : ∀ᶠ m : ℕ in atTop, ∀ c : Fin d,
      AEStronglyMeasurable (fun u => f u (v₀ + (1 / ((m : ℝ) + 1)) • EuclideanSpace.single c (1 : ℝ))) μ :=
    eventually_all.2 fun c => (hv c).eventually hmeas
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev
  set G : ℕ → ℝ → Pos d →L[ℝ] ℝ := fun m u => ∑ c : Fin d,
    (((m + m₀ : ℕ) + 1 : ℝ) * (f u (v₀ + (1 / (((m + m₀ : ℕ) : ℝ) + 1)) • EuclideanSpace.single c (1 : ℝ)) -
      f u v₀)) • (EuclideanSpace.proj c : Pos d →L[ℝ] ℝ) with hG
  have hm00 : AEStronglyMeasurable (fun u => f u v₀) μ := hmeas.self_of_nhds
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun m => G m) ?_ ?_
  · intro m
    simp only [hG]
    refine Finset.aestronglyMeasurable_fun_sum _ fun c _ => ?_
    exact (aestronglyMeasurable_const.mul ((hm₀ (m + m₀) (by omega) c).sub hm00)).smul
      aestronglyMeasurable_const
  · filter_upwards [hdiff] with u hu
    have hq := fun c : Fin d => (tendsto_quot hu c).comp (tendsto_add_atTop_nat m₀)
    rw [clm_eq_sum_proj (fderiv ℝ (f u) v₀)]
    simp only [hG]
    refine tendsto_finsetSum _ fun c _ => ?_
    exact (hq c).smul_const _


/-- The `avgU`/`gradL` shape: if `v ↦ transKernel … u (z.1, v) z'` is differentiable near `z.2` with a uniform bound on the
derivative, for `u ∈ (0, √b]`, then `avgU` is differentiable in `v` at `z.2` and `gradL` is the time average of the
derivatives. -/
theorem hasFDerivAt_avgU_of_uniform {d q n : ℕ} (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    {b : ℝ} (hb : 0 < b) (i j : Fin n) (t : ℝ) (z z' : Phase d) {ε Cb : ℝ} (hε : 0 < ε)
    (hmeas : ∀ v ∈ ball z.2 ε, AEStronglyMeasurable
      (fun u => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v) z')
      (volume.restrict (Ioc 0 (Real.sqrt b))))
    (hint : IntervalIntegrable (fun u => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, z.2) z')
      volume 0 (Real.sqrt b))
    (hdiff : ∀ u ∈ Ioc 0 (Real.sqrt b), ∀ v ∈ ball z.2 ε,
      DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v') z') v)
    (hbd : ∀ u ∈ Ioc 0 (Real.sqrt b), ∀ v ∈ ball z.2 ε,
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v') z') v‖ ≤ Cb) :
    HasFDerivAt (fun v => avgU s hq f₀ h χ H φ N side Ψ b i j t (z.1, v) z')
      (∫ u in (0 : ℝ)..Real.sqrt b, (1 - u / Real.sqrt b) •
        fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v') z') z.2) z.2 ∧
    gradL s hq f₀ h χ H φ N side Ψ b i j t z z' =
      ∫ u in (0 : ℝ)..Real.sqrt b, (1 - u / Real.sqrt b) •
        fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v') z') z.2 := by
  have hL : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hF'm := aestronglyMeasurable_fderiv_of_ae_diff
    (fun u v => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v) z')
    (volume.restrict (Ioc 0 (Real.sqrt b))) z.2
    (Filter.eventually_of_mem (ball_mem_nhds z.2 hε) hmeas)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => hdiff u hu z.2 (mem_ball_self hε)))
  have key := hasFDerivAt_wavg (fun u v => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v) z')
    hL z.2 hε hmeas hint hdiff hbd hF'm
  refine ⟨key, ?_⟩
  unfold gradL
  exact key.fderiv

end KineticRiesz.Impl.LaneP.LemEst
