module

public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.LaneG.DensLaw
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# th:failure, node F18a: the product density `f^{⊗N}` as a `C_c^∞` density

Consumer: th:failure conjuncts 3-5 for particle numbers not divisible by `m` (source l.6811,
"Use the product for particle numbers not divisible by `m`"): `Q N = ∏ f₀(Z_i)` there, and
`densLaw (Q N) = prodLaw f₀ N`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG
open scoped ENNReal

/-- Lebesgue integral of a product of coordinate functions against a finite product measure. -/
theorem lintegral_pi_prod {α : Type*} [MeasurableSpace α] :
    ∀ (n : ℕ) (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)] (g : Fin n → α → ℝ≥0∞),
      (∀ i, Measurable (g i)) →
      ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ y, g i y ∂(μ i)
  | 0, μ, _, g, _ => by
    simp
  | n + 1, μ, _, g, hg => by
    have e := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hfun : (fun p : α × (Fin n → α) =>
        ∏ i, g i ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm p i)) =
        fun p => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) := by
      funext p
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hfun, lintegral_prod_mul (f := g 0) (g := fun y : Fin n → α => ∏ j, g j.succ (y j))
      (hg 0).aemeasurable
      (Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)).aemeasurable,
      lintegral_pi_prod n (fun j => μ (Fin.succAbove 0 j)) (fun j => g j.succ) (fun j => hg j.succ),
      Fin.prod_univ_succ]
    rfl

/-- The product density `f^{⊗N}`. -/
@[expose] def prodDens {d : ℕ} (f : Phase d → ℝ) (N : ℕ) (Z : Config d N) : ℝ := ∏ i, f (Z i)

theorem densLaw_prodDens {d : ℕ} {f : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfm : Measurable f)
    (N : ℕ) : densLaw (prodDens f N) = prodLaw f N := by
  have : SigmaFinite (densMeas f) := by unfold densMeas; infer_instance
  unfold prodLaw
  refine (Measure.pi_eq (μ := fun _ => densMeas f) fun s hs => ?_).symm
  rw [densLaw, withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have h : (fun Z : Config d N => ENNReal.ofReal (prodDens f N Z)) =
      fun Z => ∏ i, ENNReal.ofReal (f (Z i)) := by
    funext Z
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => hf0 _
  rw [h, lintegral_pi_prod N _ (fun _ z => ENNReal.ofReal (f z))
    (fun _ => ENNReal.measurable_ofReal.comp hfm)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [densMeas, withDensity_apply _ (hs i)]

theorem isCcProbDensity_prodDens {d : ℕ} {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) (N : ℕ) :
    IsCcProbDensity (prodDens f N) := by
  refine ⟨?_, ?_, fun Z => Finset.prod_nonneg fun i _ => hf.1 _, ?_⟩
  · exact contDiff_prod fun i _ => hfs.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) i)
  · refine HasCompactSupport.intro (isCompact_univ_pi fun _ => hfc) fun Z hZ => ?_
    simp only [mem_univ_pi, not_forall] at hZ
    obtain ⟨i, hi⟩ := hZ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
  · have := integral_fintype_prod_volume_eq_pow (ι := Fin N) (E := Phase d) f
    unfold prodDens
    rw [this, hf.2.2, one_pow]

end KineticRiesz.Impl.LaneG.Failure
