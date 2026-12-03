import Mathlib
import TerminalFieldCoulomb.Existence.Wellposed
import TerminalFieldCoulomb.Hierarchy.EnlargedLaunch

/-!
# `rec_space_extension` (manuscript the corresponding source passage, the corresponding source passage), part A: the product extension

For a standard launch `(X₀, V₀, W)` on an arbitrary probability space `(Ω, P)` and a global
collision-free solution `(X, V)` of `eq:system`, on the product extension `(Ω × ℝ, P ⊗ Unif[0,1])`
(`enlarge_launch`, with the acceptance uniform `ξ = Prod.snd` independent of the launch):

* the lifted launch is a standard launch and the lifted pair `(X ∘ fst, V ∘ fst)` is again a global
  collision-free solution (for the lifted launch filtration);
* expectations of every (a.e.-measurable) functional of `ω` are unchanged;
* by pathwise uniqueness (`wellposed_eqSystem`) every global collision-free solution on the
  extension agrees almost surely with the lifted one.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb

section Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

omit [IsProbabilityMeasure P] in
/-- The lifted launch filtration contains the pull-back of the original one. -/
theorem comap_fst_launchFiltration_le (t : ℝ≥0) :
    (launchFiltration P X₀ V₀ W t).comap
        (Prod.fst : Ω × ℝ → Ω) ≤
      launchFiltration (P.prod (volume.restrict (Icc (0 : ℝ) 1))) (fun ω' => X₀ ω'.1)
        (fun ω' => V₀ ω'.1) (fun i t ω' => W i t ω'.1) t := by
  have hU := isProbabilityMeasure_unif
  have hπ : MeasurePreserving Prod.fst (P.prod (volume.restrict (Icc (0 : ℝ) 1))) P :=
    measurePreserving_fst
  unfold launchFiltration
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le_sup (sup_le_sup ?_ (iSup_mono fun s => ?_)) ?_
  · rw [MeasurableSpace.comap_comp]; exact le_rfl
  · rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hs => ?_
    refine le_iSup_of_le hs ?_
    rw [MeasurableSpace.comap_comp]; exact le_rfl
  · rw [nullSetsSigma, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨hs.preimage measurable_fst, ?_⟩
    rw [hπ.measure_preimage hs.nullMeasurableSet, hs0]

omit [IsProbabilityMeasure P] in
/-- **The lifted solution** is a global collision-free solution on the product extension. -/
theorem isGlobalCollisionFreeSolution_lift {ν : ℝ} {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) :
    IsGlobalCollisionFreeSolution (P.prod (volume.restrict (Icc (0 : ℝ) 1))) N ν
      (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1) (fun i t ω' => W i t ω'.1)
      (fun t ω' => X t ω'.1) (fun t ω' => V t ω'.1) := by
  have hU := isProbabilityMeasure_unif
  have hπ : MeasurePreserving Prod.fst (P.prod (volume.restrict (Icc (0 : ℝ) 1))) P :=
    measurePreserving_fst
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  refine ⟨fun t => ?_, fun ω' i => h2 ω'.1 i, hπ.quasiMeasurePreserving.ae h3,
    hπ.quasiMeasurePreserving.ae h4, hπ.quasiMeasurePreserving.ae h5⟩
  have hm : Measurable[launchFiltration (P.prod (volume.restrict (Icc (0 : ℝ) 1)))
      (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1) (fun i t ω' => W i t ω'.1) t,
      launchFiltration P X₀ V₀ W t] (Prod.fst : Ω × ℝ → Ω) :=
    Measurable.of_comap_le (comap_fst_launchFiltration_le t)
  exact (h1 t).comp hm

end Lift

section Main

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

/-- **`rec_space_extension`** (manuscript the corresponding source passage, the corresponding source passage; supporting estimate `rec_space_extension`), the part
that is argued in the source: for every standard launch on every probability space and every
global collision-free solution `(X, V)` of `eq:system` with `N ≥ 1`, `ν > 0`, on the product
extension `(Ω × ℝ, P ⊗ Unif[0,1])`

1. the extension is a probability space, `Prod.fst` is measure preserving, the lifted launch is a
   standard launch, `ξ = Prod.snd` is uniform on `[0,1]` and independent of the whole launch
   (`enlarge_launch`);
2. the lifted pair is a global collision-free solution (for the lifted launch filtration);
3. expectations of every a.e.-measurable `G : Ω → ℝ≥0∞` agree: `E_{P⊗U} G∘fst = E_P G`;
4. (pathwise uniqueness) every global collision-free solution on the extension coincides
   almost surely, for all times, with the lifted one. -/
theorem rec_space_extension (hN : 1 ≤ N) {ν : ℝ} (hν : 0 < ν) {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    {X V : ℝ≥0 → Ω → Fin N → Space} (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) :
    IsProbabilityMeasure (P.prod (volume.restrict (Icc (0 : ℝ) 1))) ∧
    MeasurePreserving Prod.fst (P.prod (volume.restrict (Icc (0 : ℝ) 1))) P ∧
    IsStandardLaunch (P.prod (volume.restrict (Icc (0 : ℝ) 1))) N f₀
      (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1) (fun i t ω' => W i t ω'.1) ∧
    HasLaw (Prod.snd : Ω × ℝ → ℝ) (volume.restrict (Icc (0 : ℝ) 1))
      (P.prod (volume.restrict (Icc (0 : ℝ) 1))) ∧
    IndepFun (Prod.snd : Ω × ℝ → ℝ) (fun ω' => ((X₀ ω'.1, V₀ ω'.1), fun i t => W i t ω'.1))
      (P.prod (volume.restrict (Icc (0 : ℝ) 1))) ∧
    IsGlobalCollisionFreeSolution (P.prod (volume.restrict (Icc (0 : ℝ) 1))) N ν
      (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1) (fun i t ω' => W i t ω'.1)
      (fun t ω' => X t ω'.1) (fun t ω' => V t ω'.1) ∧
    (∀ G : Ω → ℝ≥0∞, AEMeasurable G P →
      ∫⁻ ω', G ω'.1 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) = ∫⁻ ω, G ω ∂P) ∧
    (∀ X' V' : ℝ≥0 → Ω × ℝ → Fin N → Space,
      IsGlobalCollisionFreeSolution (P.prod (volume.restrict (Icc (0 : ℝ) 1))) N ν
        (fun ω' => X₀ ω'.1) (fun ω' => V₀ ω'.1) (fun i t ω' => W i t ω'.1) X' V' →
      ∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))), ∀ t,
        X' t ω' = X t ω'.1 ∧ V' t ω' = V t ω'.1) := by
  obtain ⟨hP', hπ, hL', -, hξ, hind, -⟩ := enlarge_launch hL
  refine ⟨hP', hπ, hL', hξ, hind, isGlobalCollisionFreeSolution_lift hS,
    fun G hG => ?_, fun X' V' hS' => ?_⟩
  · have h := lintegral_map' (μ := P.prod (volume.restrict (Icc (0 : ℝ) 1))) (g := Prod.fst)
      (f := G) (by rw [hπ.map_eq]; exact hG) hπ.measurable.aemeasurable
    rw [hπ.map_eq] at h
    exact h.symm
  · have hu := (Existence.wellposed_eqSystem _ N hN ν hν f₀ hf₀ _ _ _ hL').2
    exact hu X' V' _ _ hS' (isGlobalCollisionFreeSolution_lift hS)

end Main

end TerminalFieldCoulomb.Recovery
