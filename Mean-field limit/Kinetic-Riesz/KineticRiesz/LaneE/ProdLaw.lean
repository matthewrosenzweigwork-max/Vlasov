module

public import KineticRiesz.Shared.Basic
public import KineticRiesz.Shared.Particles

/-!
# Lane E checked helpers: `prodLaw`-level facts consumed by thm:fluct / thm:tagged anchors

`P_t = f_t^{⊗N}` (l.166) for a probability density: probability, symmetry, marginals, the i.i.d.
case of `eq:init` (l.126-129), chaos, and self-contiguity.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace KineticRiesz.LaneE

theorem densMeas_isProbabilityMeasure {d : ℕ} {f : Phase d → ℝ} (hf : IsProbDensity f) :
    IsProbabilityMeasure (densMeas f) := by
  constructor
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (Filter.Eventually.of_forall hf.1), hf.2.2,
    ENNReal.ofReal_one]

theorem prodLaw_isProbabilityMeasure {d : ℕ} {f : Phase d → ℝ} (hf : IsProbDensity f) (N : ℕ) :
    IsProbabilityMeasure (prodLaw f N) := by
  have := densMeas_isProbabilityMeasure hf
  unfold prodLaw
  infer_instance

/-- `f^{⊗N}` is exchangeable. -/
theorem prodLaw_isSymmetric {d : ℕ} {f : Phase d → ℝ} (hf : IsProbDensity f) (N : ℕ) :
    IsSymmetric (prodLaw f N) := by
  have := densMeas_isProbabilityMeasure hf
  intro σ
  unfold prodLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  have hpre : (fun Z : Config d N => Z ∘ σ) ⁻¹' univ.pi s = univ.pi fun j => s (σ.symm j) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => densMeas f (s i))

/-- The law of the first `k` coordinates of `f^{⊗(k+n)}` is `f^{⊗k}`. -/
theorem marg_prodLaw {d : ℕ} {f : Phase d → ℝ} (hf : IsProbDensity f) (k n : ℕ) :
    marg k n (prodLaw f (k + n)) = prodLaw f k := by
  have := densMeas_isProbabilityMeasure hf
  unfold marg prodLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun (Z : Config d (k + n)) (i : Fin k) => Z (Fin.castAdd n i) := by
    fun_prop
  have hpre : (fun (Z : Config d (k + n)) (i : Fin k) => Z (Fin.castAdd n i)) ⁻¹' univ.pi s =
      univ.pi (Fin.addCases s fun _ => univ) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using h i
      · simp
    · intro h i
      simpa using h (Fin.castAdd n i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi, Fin.prod_univ_add]
  simp

/-- i.i.d. data satisfy `eq:init` (l.126-129). -/
theorem initCond_prodLaw {d : ℕ} {f : Phase d → ℝ} (hf : IsProbDensity f) :
    InitCond f (fun N => prodLaw f N) := by
  have := densMeas_isProbabilityMeasure hf
  refine ⟨fun n => marg_prodLaw hf 1 n, fun k _ => ?_⟩
  simp_rw [marg_prodLaw hf k]
  have : IsProbabilityMeasure (prodLaw f k) := prodLaw_isProbabilityMeasure hf k
  simp only [InformationTheory.klDiv_self]
  exact tendsto_const_nhds

/-- i.i.d. data are `f`-chaotic (l.119-123). -/
theorem isChaotic_prodLaw {d : ℕ} {f : Phase d → ℝ} (hf : IsProbDensity f) :
    IsChaotic (fun N => prodLaw f N) f := by
  refine ⟨fun N => prodLaw_isProbabilityMeasure hf N, fun N => prodLaw_isSymmetric hf N,
    fun k _ φ => ?_⟩
  simp_rw [marg_prodLaw hf k]
  exact tendsto_const_nhds

/-- Every sequence of laws is contiguous to itself (l.166-169). -/
theorem contiguousTo_refl {d : ℕ} (P : (N : ℕ) → Measure (Config d N)) : ContiguousTo P P :=
  fun _ _ h => h

end KineticRiesz.LaneE
