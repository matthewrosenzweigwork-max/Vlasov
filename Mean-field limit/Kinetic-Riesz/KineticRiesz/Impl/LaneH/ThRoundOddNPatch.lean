module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneH.ObservedEntropy
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.marg
public import KineticRiesz.Frozen.Shared.prodDensity
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.LaneG.DensLaw
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Provider for `KineticRiesz.LaneH.th_round_oddN_patch`

Author: worker-H (Claude Opus 5.5), 2026-12-15 (port). Exports `KineticRiesz.Impl.LaneH.th_round_oddN_patch`.
Provenance: proof and helpers moved verbatim from the pre-freeze candidate Workers/H/impl/KineticRiesz/LaneH/OddNPatch.lean
(07120ade…, coordinator replay rc=0, 7 consts, STATUS l.198), whose local copies of `densLaw`/`observedEntropy`
are dropped in favour of the frozen `KineticRiesz.LaneG.densLaw` and `KineticRiesz.LaneH.observedEntropy`
(same bodies). Helpers live in `KineticRiesz.Impl.LaneH.OddN`. Statement = byte slice of
Frozen/LaneH/ThRoundOddNPatch.lean.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.OddN

open MeasureTheory Filter Topology InformationTheory KineticRiesz
open KineticRiesz.LaneG (densLaw)

theorem isProbabilityMeasure_densMeas {d : ℕ} {f0 : Phase d → ℝ} (hf : IsProbDensity f0) :
    IsProbabilityMeasure (densMeas f0) := by
  obtain ⟨hnn, hint, hone⟩ := hf
  constructor
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), hone,
    ENNReal.ofReal_one]

/-- The marginal on the first `k` coordinates of a product measure is the product measure. -/
theorem marg_pi {d : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ] (k n : ℕ) :
    marg k n (Measure.pi fun _ : Fin (k + n) => μ) = Measure.pi fun _ : Fin k => μ := by
  have hmeas : Measurable fun (Z : Config d (k + n)) (i : Fin k) => Z (Fin.castAdd n i) :=
    by fun_prop
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [marg, Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (Z : Config d (k + n)) (i : Fin k) => Z (Fin.castAdd n i)) ⁻¹'
      (Set.univ.pi s) = Set.univ.pi (Fin.append s fun _ : Fin n => (Set.univ : Set (Phase d))) := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]; exact h i
      · rw [Fin.append_right]; exact Set.mem_univ _
    · intro h i
      have := h (Fin.castAdd n i)
      rwa [Fin.append_left] at this
  rw [hpre, Measure.pi_pi, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, measure_univ, Finset.prod_const_one, mul_one]

/-- A product of identical factors is invariant under permutation of coordinates. -/
theorem pi_map_perm {d N : ℕ} (μ : Measure (Phase d)) [SigmaFinite μ] (σ : Equiv.Perm (Fin N)) :
    (Measure.pi fun _ : Fin N => μ).map (fun Z => Z ∘ σ) = Measure.pi fun _ : Fin N => μ := by
  have hmeas : Measurable fun (Z : Config d N) => Z ∘ σ :=
    by fun_prop
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (Z : Config d N) => Z ∘ σ) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun j => s (σ.symm j)) := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j
      have := h (σ.symm j)
      rwa [Equiv.apply_symm_apply] at this
    · intro h i
      have := h (σ i)
      rwa [Equiv.symm_apply_apply] at this
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => μ (s i))

/-- The product law is the law with the product density. -/
theorem prodLaw_eq_densLaw {d : ℕ} {f0 : Phase d → ℝ} (hf : IsProbDensity f0) (N : ℕ) :
    prodLaw f0 N = densLaw (prodDensity (N := N) f0) := by
  have := isProbabilityMeasure_densMeas hf
  obtain ⟨hnn, hint, -⟩ := hf
  refine Measure.pi_eq fun s hs => ?_
  set h : Fin N → Phase d → ℝ := fun i => (s i).indicator f0 with hh
  have hhnn : ∀ i z, 0 ≤ h i z := fun i z => Set.indicator_nonneg (fun z _ => hnn z) z
  have hhint : ∀ i, Integrable (h i) := fun i => hint.indicator (hs i)
  have hprodint : Integrable (fun Z : Config d N => ∏ i, h i (Z i)) :=
    Integrable.fintype_prod (μ := fun _ => (volume : Measure (Phase d))) hhint
  have hind : ∀ Z : Config d N, (Set.univ.pi s).indicator
      (fun Z => ENNReal.ofReal (prodDensity f0 Z)) Z = ENNReal.ofReal (∏ i, h i (Z i)) := by
    intro Z
    by_cases hZ : Z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hZ, prodDensity]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hh]
      rw [Set.indicator_of_mem (hZ i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hZ]
      simp only [Set.mem_univ_pi, not_forall] at hZ
      obtain ⟨i, hi⟩ := hZ
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hh]; rw [Set.indicator_of_notMem hi]),
        ENNReal.ofReal_zero]
  have : SigmaFinite (volume : Measure (Config d N)) := Measure.pi.sigmaFinite _
  rw [densLaw, withDensity_apply' _ _, ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [← ofReal_integral_eq_lintegral_ofReal hprodint
      (Filter.Eventually.of_forall fun Z => Finset.prod_nonneg fun i _ => hhnn i (Z i)),
    volume_pi, integral_fintype_prod_eq_prod (𝕜 := ℝ) h,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hhnn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hhint i) (Filter.Eventually.of_forall (hhnn i)),
    densMeas, withDensity_apply' _ _, ← lintegral_indicator (hs i)]
  congr 1
  funext z
  by_cases hz : z ∈ s i
  · simp only [hh]; rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
  · simp only [hh]; rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]

end KineticRiesz.Impl.LaneH.OddN

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.LaneG (densLaw)
open KineticRiesz.Impl.LaneH.OddN
open scoped ENNReal NNReal ContDiff

theorem th_round_oddN_patch (d : ℕ) (f0 : Phase d → ℝ) (hf : IsProbDensity f0) :
    (∀ n : ℕ, marg 1 n (prodLaw f0 (1 + n)) = prodLaw f0 1) ∧
    (∀ k n : ℕ, klDiv (marg k n (prodLaw f0 (k + n))) (prodLaw f0 k) = 0) ∧
    (∀ N : ℕ, klDiv (prodLaw f0 N) (prodLaw f0 N) = 0) ∧
    (∀ D : Phase d → Phase d, Measurable D → ∀ N : ℕ, observedEntropy D (prodLaw f0 N) f0 = 0) ∧
    (∀ N : ℕ, IsSymmetric (prodLaw f0 N)) ∧
    (∀ N : ℕ, prodLaw f0 N = densLaw (prodDensity (N := N) f0)) ∧
    (ContDiff ℝ ∞ f0 → ∀ N : ℕ, ContDiff ℝ ∞ (prodDensity (N := N) f0)) := by
  have := isProbabilityMeasure_densMeas hf
  refine ⟨fun n => marg_pi _ 1 n, fun k n => ?_, fun N => by rw [prodLaw]; exact klDiv_self _, fun D hD N => ?_,
    fun N σ => pi_map_perm _ σ, prodLaw_eq_densLaw hf, fun hs N => ?_⟩
  · simp only [prodLaw]
    rw [marg_pi]
    exact klDiv_self _
  · rw [observedEntropy, prodLaw,
      Measure.pi_map_pi (f := fun _ => D) (fun _ => hD.aemeasurable)]
    exact klDiv_self _
  · have : prodDensity (N := N) f0 = fun Z => ∏ i ∈ Finset.univ, f0 (Z i) := rfl
    rw [this]
    exact contDiff_prod fun i _ => hs.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) i)

end KineticRiesz.Impl.LaneH
