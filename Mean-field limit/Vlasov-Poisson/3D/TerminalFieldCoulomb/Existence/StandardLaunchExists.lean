import Mathlib
import TerminalFieldCoulomb.Frozen.IsStandardLaunch
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Existence.BrownianExists

/-!
# Existence of a standard launch (advisory A26(a))

For every admissible `f₀` and every `N`, the canonical product space
`(Fin N → Phase) × (Fin N × Fin 3 → Coeffs)`, carrying `⊗ densityLaw f₀` on the initial sample and
`⊗ gaussCoeffs` on the Gaussian coefficients of the `3N` Lévy–Ciesielski Brownian coordinates
(`BrownianConstruction.brown`), is a standard launch in the exact sense of the frozen
`IsStandardLaunch` (manuscript the corresponding source passage).  This also shows that the frozen roots quantifying over
standard launches are not vacuous.
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.BrownianConstruction

theorem isProbabilityMeasure_densityLaw {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    IsProbabilityMeasure (densityLaw f₀) := by
  obtain ⟨h0, hC, hcs, h1⟩ := hf₀
  have hint : Integrable f₀ := hC.continuous.integrable_of_hasCompactSupport hcs
  constructor
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0), h1, ENNReal.ofReal_one]

/-- Coordinates of a measure-preserving map into a finite product of probability measures are
independent. -/
theorem iIndepFun_of_measurePreserving_pi {Ω ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)] {φ : Ω → ∀ i, α i}
    (hφ : MeasurePreserving φ P (Measure.pi μ)) :
    iIndepFun (fun i ω => φ ω i) P := by
  refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => φ ω i)
    (fun i => ((measurable_pi_apply i).comp hφ.measurable).aemeasurable)).2 ?_
  have : ∀ i, P.map (fun ω => φ ω i) = μ i :=
    fun i => ((measurePreserving_eval μ i).comp hφ).map_eq
  simp_rw [this]
  exact hφ.map_eq

/-- Brownian motion transported along a measure-preserving map into `gaussCoeffs`. -/
theorem isBrownianReal_brown_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : Ω → Coeffs} (hφ : MeasurePreserving φ P gaussCoeffs) :
    IsBrownianReal (fun t ω => brown t (φ ω)) P where
  toIsPreBrownianReal := ⟨fun I => (isBrownianReal_brown.hasLaw I).comp hφ.hasLaw⟩
  cont := hφ.quasiMeasurePreserving.ae isBrownianReal_brown.cont

/-- The canonical launch space. -/
abbrev LaunchSpace (N : ℕ) : Type := (Fin N → Phase) × (Fin N × Fin 3 → Coeffs)

/-- The canonical launch law: i.i.d. `densityLaw f₀` sample, independent i.i.d. Gaussian
coefficient sequences. -/
noncomputable def launchMeasure (N : ℕ) (f₀ : Phase → ℝ) : Measure (LaunchSpace N) :=
  (Measure.pi fun _ : Fin N => densityLaw f₀).prod (Measure.pi fun _ : Fin N × Fin 3 => gaussCoeffs)

/-- Initial positions on the canonical space. -/
def launchX₀ {N : ℕ} (ω : LaunchSpace N) : Fin N → Space := fun i => (WithLp.ofLp (ω.1 i)).1

/-- Initial velocities on the canonical space. -/
def launchV₀ {N : ℕ} (ω : LaunchSpace N) : Fin N → Space := fun i => (WithLp.ofLp (ω.1 i)).2

/-- The `N` three-dimensional Brownian motions on the canonical space. -/
noncomputable def launchW {N : ℕ} (i : Fin N) (t : ℝ≥0) (ω : LaunchSpace N) : Space :=
  WithLp.toLp 2 fun k => brown t (ω.2 (i, k))

theorem isProbabilityMeasure_launchMeasure {N : ℕ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    IsProbabilityMeasure (launchMeasure N f₀) := by
  have := isProbabilityMeasure_densityLaw hf₀
  unfold launchMeasure; infer_instance

/-- **The canonical space is a standard launch.** -/
theorem isStandardLaunch_canonical {N : ℕ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    IsStandardLaunch (launchMeasure N f₀) N f₀ launchX₀ launchV₀ launchW := by
  have hd := isProbabilityMeasure_densityLaw hf₀
  have hP := isProbabilityMeasure_launchMeasure (N := N) hf₀
  have hfst : MeasurePreserving (Prod.fst : LaunchSpace N → _) (launchMeasure N f₀)
      (Measure.pi fun _ : Fin N => densityLaw f₀) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : LaunchSpace N → _) (launchMeasure N f₀)
      (Measure.pi fun _ : Fin N × Fin 3 => gaussCoeffs) := measurePreserving_snd
  have hpath : Measurable fun (x : Coeffs) (t : ℝ≥0) => brown t x :=
    measurable_pi_iff.2 fun t => measurable_brown t
  have hphase : ∀ (ω : LaunchSpace N) i, phase (launchX₀ ω i) (launchV₀ ω i) = ω.1 i := by
    intro ω i; rfl
  have hXm : Measurable fun z : Fin N → Phase =>
      ((fun i => (WithLp.ofLp (z i)).1 : Fin N → Space),
        (fun i => (WithLp.ofLp (z i)).2 : Fin N → Space)) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_pi_iff.2 fun i => ?_)
    · exact measurable_fst.comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply i))
    · exact measurable_snd.comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply i))
  have hWm : Measurable fun (c : Fin N × Fin 3 → Coeffs) (i : Fin N) (t : ℝ≥0) =>
      (WithLp.toLp 2 fun k => brown t (c (i, k)) : Space) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => ?_
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k =>
      (measurable_brown t).comp (measurable_pi_apply (i, k)))
  refine ⟨hXm.comp measurable_fst, fun i t => ?_, fun i k => ?_, ?_, fun i => ?_, ?_, ?_⟩
  · exact (measurable_pi_apply t).comp ((measurable_pi_apply i).comp (hWm.comp measurable_snd))
  · have e : (fun t (ω : LaunchSpace N) => launchW i t ω k) =
        fun t ω => brown t (ω.2 (i, k)) := by
      funext t ω; simp [launchW]
    rw [e]
    exact isBrownianReal_brown_comp ((measurePreserving_eval _ (i, k)).comp hsnd)
  · have := (iIndepFun_of_measurePreserving_pi hsnd).comp (fun _ x t => brown t x)
      (fun _ => hpath)
    convert this using 2 with ik
    funext ω t
    simp [launchW]
  · have e : (fun ω : LaunchSpace N => phase (launchX₀ ω i) (launchV₀ ω i)) =
        fun ω => ω.1 i := funext fun ω => hphase ω i
    rw [e]
    exact ((measurePreserving_eval _ i).comp hfst).hasLaw
  · have e : (fun i (ω : LaunchSpace N) => phase (launchX₀ ω i) (launchV₀ ω i)) =
        fun i ω => ω.1 i := funext fun i => funext fun ω => hphase ω i
    rw [e]
    exact iIndepFun_of_measurePreserving_pi hfst
  · exact indepFun_prod hXm hWm

/-- **Existence of a standard launch** (A26(a)): for every admissible `f₀` and every `N`. -/
theorem exists_standardLaunch {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (N : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W :=
  ⟨LaunchSpace N, inferInstance, launchMeasure N f₀, isProbabilityMeasure_launchMeasure hf₀,
    launchX₀, launchV₀, launchW, isStandardLaunch_canonical hf₀⟩

end TerminalFieldCoulomb.Existence
