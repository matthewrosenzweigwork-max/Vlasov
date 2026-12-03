import Mathlib
import TerminalFieldCoulomb.Frozen.IsStandardLaunch

/-!
# Enlarging the launch space by an independent uniform variable (A13 G2; manuscript the corresponding source passage, the corresponding source passage)

The acceptance variable `ξ` (uniform on `[0, 1]`, independent of the initial sample and of the
noise) is not part of `IsStandardLaunch`. The consumer at the corresponding source passage ("for the original product sample
use the same acceptance variable") needs it on the probability space of the launch. Given any
standard launch on `(Ω, P)`, `enlarge_launch` constructs it on `Ω × ℝ` with
`P' = P ⊗ Unif[0, 1]`:

* `P'` is a probability measure and `Prod.fst` is measure preserving `P' → P` (so every law of a
  functional of the original launch is unchanged);
* the lifted launch `(X₀ ∘ fst, V₀ ∘ fst, W ∘ fst)` is again a standard launch for `P'`
  (all seven conjuncts transfer: `transfer_*` lemmas for a measure-preserving map);
* `ξ = Prod.snd` is measurable, has law `Unif[0, 1]`, and is independent of the full launch
  `((X₀, V₀), W)` (hence also of `(X₀, V₀)`, the hypothesis of `acceptance_prep`).
-/

namespace TerminalFieldCoulomb

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Enlarge

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} {π : Ω' → Ω}

theorem transfer_hasLaw {β : Type*} [MeasurableSpace β] {X : Ω → β} {μ : Measure β}
    (hπ : MeasurePreserving π P' P) (h : HasLaw X μ P) : HasLaw (X ∘ π) μ P' :=
  h.comp hπ.hasLaw

theorem transfer_isBrownianReal {X : ℝ≥0 → Ω → ℝ} (hπ : MeasurePreserving π P' P)
    (h : IsBrownianReal X P) : IsBrownianReal (fun t ω' => X t (π ω')) P' where
  hasLaw I := (h.hasLaw I).comp hπ.hasLaw
  cont := hπ.quasiMeasurePreserving.ae h.cont

theorem transfer_iIndepFun [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : Type*}
    [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i}
    (hf : ∀ i, Measurable (f i)) (hπ : MeasurePreserving π P' P) (h : iIndepFun f P) :
    iIndepFun (fun i => f i ∘ π) P' := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hf i).comp hπ.measurable).aemeasurable)]
  have h' := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)).1 h
  have hF : Measurable fun ω i => f i ω := measurable_pi_iff.2 hf
  have e1 : (fun ω' i => (f i ∘ π) ω') = (fun ω i => f i ω) ∘ π := rfl
  rw [e1, ← Measure.map_map hF hπ.measurable, hπ.map_eq, h']
  congr 1
  funext i
  rw [← Measure.map_map (hf i) hπ.measurable, hπ.map_eq]

theorem transfer_indepFun [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ] {f : Ω → β} {g : Ω → γ} (hf : Measurable f)
    (hg : Measurable g) (hπ : MeasurePreserving π P' P) (h : IndepFun f g P) :
    IndepFun (f ∘ π) (g ∘ π) P' := by
  rw [indepFun_iff_map_prod_eq_prod_map_map ((hf.comp hπ.measurable).aemeasurable)
    ((hg.comp hπ.measurable).aemeasurable)]
  have h' := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 h
  have e1 : (fun ω' => ((f ∘ π) ω', (g ∘ π) ω')) = (fun ω => (f ω, g ω)) ∘ π := rfl
  rw [e1, ← Measure.map_map (hf.prodMk hg) hπ.measurable, hπ.map_eq, h',
    ← Measure.map_map hf hπ.measurable, ← Measure.map_map hg hπ.measurable, hπ.map_eq]

/-- A standard launch transfers along a measure-preserving map. -/
theorem transfer_isStandardLaunch [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {N : ℕ}
    {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}
    (hπ : MeasurePreserving π P' P) (h : IsStandardLaunch P N f₀ X₀ V₀ W) :
    IsStandardLaunch P' N f₀ (X₀ ∘ π) (V₀ ∘ π) (fun i t => W i t ∘ π) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hWk : ∀ (ik : Fin N × Fin 3), Measurable fun ω => fun t : ℝ≥0 => W ik.1 t ω ik.2 :=
    fun ik => measurable_pi_iff.2 fun t =>
      ((EuclideanSpace.proj ik.2 : Space →L[ℝ] ℝ).continuous.measurable).comp (h2 ik.1 t)
  have hZ : ∀ i, Measurable fun ω => phase (X₀ ω i) (V₀ ω i) := fun i =>
    (WithLp.measurable_toLp 2 (Space × Space)).comp
      (((measurable_pi_apply i).comp (measurable_fst.comp h1)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp h1)))
  have hWm : Measurable fun ω i t => W i t ω :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => h2 i t
  exact ⟨h1.comp hπ.measurable, fun i t => (h2 i t).comp hπ.measurable,
    fun i k => transfer_isBrownianReal hπ (h3 i k),
    transfer_iIndepFun hWk hπ h4,
    fun i => transfer_hasLaw (X := fun ω => phase (X₀ ω i) (V₀ ω i)) hπ (h5 i),
    transfer_iIndepFun (f := fun i ω => phase (X₀ ω i) (V₀ ω i)) hZ hπ h6,
    transfer_indepFun h1 hWm hπ h7⟩

end Enlarge

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_unif :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]⟩

/-- **Enlarged launch** (A13 G2): from a standard launch on `(Ω, P)`, a standard launch on
`(Ω × ℝ, P ⊗ Unif[0, 1])` with the same law (`Prod.fst` measure preserving), together with an
acceptance variable `ξ = Prod.snd` that is measurable, uniform on `[0, 1]` and independent of the
whole launch `((X₀, V₀), W)`, in particular of `(X₀, V₀)`. -/
theorem enlarge_launch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}
    (h : IsStandardLaunch P N f₀ X₀ V₀ W) :
    IsProbabilityMeasure (P.prod (volume.restrict (Icc (0 : ℝ) 1))) ∧
      MeasurePreserving Prod.fst (P.prod (volume.restrict (Icc (0 : ℝ) 1))) P ∧
      IsStandardLaunch (P.prod (volume.restrict (Icc (0 : ℝ) 1))) N f₀
        (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1) (fun i t ω' => W i t ω'.1) ∧
      Measurable (Prod.snd : Ω × ℝ → ℝ) ∧
      HasLaw (Prod.snd : Ω × ℝ → ℝ) (volume.restrict (Icc (0 : ℝ) 1))
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) ∧
      IndepFun (Prod.snd : Ω × ℝ → ℝ) (fun ω' => ((X₀ ω'.1, V₀ ω'.1), fun i t => W i t ω'.1))
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) ∧
      IndepFun (Prod.snd : Ω × ℝ → ℝ) (fun ω' => (X₀ ω'.1, V₀ ω'.1))
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hU := isProbabilityMeasure_unif
  have hP' : IsProbabilityMeasure (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := inferInstance
  have hπ : MeasurePreserving Prod.fst (P.prod (volume.restrict (Icc (0 : ℝ) 1))) P :=
    measurePreserving_fst
  have hWm : Measurable fun ω i t => W i t ω :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => h.2.1 i t
  have hfull : Measurable fun ω => ((X₀ ω, V₀ ω), fun i t => W i t ω) := h.1.prodMk hWm
  have hind : IndepFun (fun ω' : Ω × ℝ => ((X₀ ω'.1, V₀ ω'.1), fun i t => W i t ω'.1))
      (Prod.snd : Ω × ℝ → ℝ) (P.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    indepFun_prod₀ hfull.aemeasurable measurable_id.aemeasurable
  refine ⟨hP', hπ, Enlarge.transfer_isStandardLaunch hπ h, measurable_snd,
    measurePreserving_snd.hasLaw, hind.symm, ?_⟩
  exact (hind.comp measurable_fst measurable_id).symm

end TerminalFieldCoulomb
