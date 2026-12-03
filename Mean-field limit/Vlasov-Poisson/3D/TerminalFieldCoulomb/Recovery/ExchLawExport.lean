import Mathlib
import TerminalFieldCoulomb.Recovery.ExchLaw

/-!
# Named exports of the two facts inside `lintegral_tagged_error_eq` (advisory A31(a))

* `map_pair_perm`: the joint law `Λ` of (launch data with continuous noise version, solution
  paths) of a standard launch and a global collision-free solution is invariant under
  relabelling: `Λ.map perm = Λ`.
* `map_pair_eq_of_map_launch_eq` (law determination): two global collision-free solutions of
  standard launches (possibly on different probability spaces) whose launch-data laws agree have
  the same joint law, by `measure_eq_of_functional`, `measurableSet_solRel` and
  `solRel_functional`.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence

section Export

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

/-- **(1) Relabelling invariance of the joint law of (launch data, solution).** -/
theorem map_pair_perm (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {ν : ℝ}
    {X V : ℝ≥0 → Ω → Fin N → Space} (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V)
    {Wc : Ω → C(ℝ≥0, Cfg N)} (hWc : Measurable Wc)
    (hae : ∀ᵐ ω ∂P, ∀ t i, Wc ω t i = W i t ω) (σ : Equiv.Perm (Fin N)) :
    (P.map fun ω => (((X₀ ω, V₀ ω, Wc ω) : LData N), solPath hS.2.1 ω)).map
        (fun p => (permLData σ p.1, permSPath σ p.2)) =
      P.map fun ω => (((X₀ ω, V₀ ω, Wc ω) : LData N), solPath hS.2.1 ω) := by
  set ℓ : Ω → LData N := fun ω => (X₀ ω, V₀ ω, Wc ω) with hℓ
  have hℓm : Measurable ℓ := hL.1.fst.prodMk (hL.1.snd.prodMk hWc)
  have hSm := measurable_solPath hL hS
  have hpair : Measurable fun ω => (ℓ ω, solPath hS.2.1 ω) := hℓm.prodMk hSm
  set Λ : Measure (LData N × SPath N) := P.map fun ω => (ℓ ω, solPath hS.2.1 ω) with hΛ
  set perm : LData N × SPath N → LData N × SPath N :=
    fun p => (permLData σ p.1, permSPath σ p.2) with hperm
  have hpermm : Measurable perm :=
    ((measurable_permLData σ).comp measurable_fst).prodMk
      ((measurable_permSPath σ).comp measurable_snd)
  have hR := measurableSet_solRel (N := N) ν
  have hmem := ae_mem_solRel hS hae
  have hΛR : Λ (SolRel N ν)ᶜ = 0 := by
    rw [hΛ, Measure.map_apply hpair hR.compl]
    exact ae_iff.1 hmem
  have hΛ'R : (Λ.map perm) (SolRel N ν)ᶜ = 0 := by
    rw [Measure.map_apply hpermm hR.compl]
    refine measure_mono_null ?_ hΛR
    intro p hp hpR
    exact hp (solRel_perm σ hpR)
  have hL1 : Λ.map Prod.fst = P.map ℓ := by
    rw [hΛ, Measure.map_map measurable_fst hpair]
    rfl
  have hmarg : (Λ.map perm).map Prod.fst = Λ.map Prod.fst := by
    rw [Measure.map_map measurable_fst hpermm]
    have e : (Prod.fst ∘ perm) = permLData σ ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map (measurable_permLData σ) measurable_fst, hL1]
    exact map_launch_perm hL hWc hae σ
  have hinj : ∀ p ∈ SolRel N ν, ∀ q ∈ SolRel N ν, p.1 = q.1 → p = q := by
    rintro ⟨d, z⟩ hp ⟨d', z'⟩ hq h
    simp only at h
    subst h
    exact Prod.ext rfl (solRel_functional hp hq)
  have hSB1 : StandardBorelSpace (LData N) :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance
      (@StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance)
  have hSB2 : StandardBorelSpace (SPath N) :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance
  exact measure_eq_of_functional hR hinj hΛ'R hΛR hmarg

end Export

section LawDetermination

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {N : ℕ}
  {f₀ f₀' : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}
  {X₀' V₀' : Ω' → Fin N → Space} {W' : Fin N → ℝ≥0 → Ω' → Space}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
/-- **(2) Law determination.** Two global collision-free solutions of standard launches with the
same law of launch data (with continuous noise versions) have the same joint law of (launch data,
solution paths). -/
theorem map_pair_eq_of_map_launch_eq (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {ν : ℝ}
    {X V : ℝ≥0 → Ω → Fin N → Space} (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V)
    {Wc : Ω → C(ℝ≥0, Cfg N)} (hWc : Measurable Wc)
    (hae : ∀ᵐ ω ∂P, ∀ t i, Wc ω t i = W i t ω)
    (hL' : IsStandardLaunch P' N f₀' X₀' V₀' W')
    {X' V' : ℝ≥0 → Ω' → Fin N → Space}
    (hS' : IsGlobalCollisionFreeSolution P' N ν X₀' V₀' W' X' V')
    {Wc' : Ω' → C(ℝ≥0, Cfg N)} (hWc' : Measurable Wc')
    (hae' : ∀ᵐ ω ∂P', ∀ t i, Wc' ω t i = W' i t ω)
    (hlaw : P.map (fun ω => ((X₀ ω, V₀ ω, Wc ω) : LData N)) =
      P'.map (fun ω => ((X₀' ω, V₀' ω, Wc' ω) : LData N))) :
    P.map (fun ω => (((X₀ ω, V₀ ω, Wc ω) : LData N), solPath hS.2.1 ω)) =
      P'.map (fun ω => (((X₀' ω, V₀' ω, Wc' ω) : LData N), solPath hS'.2.1 ω)) := by
  have hℓm : Measurable fun ω => ((X₀ ω, V₀ ω, Wc ω) : LData N) :=
    hL.1.fst.prodMk (hL.1.snd.prodMk hWc)
  have hℓm' : Measurable fun ω => ((X₀' ω, V₀' ω, Wc' ω) : LData N) :=
    hL'.1.fst.prodMk (hL'.1.snd.prodMk hWc')
  have hpair := hℓm.prodMk (measurable_solPath hL hS)
  have hpair' := hℓm'.prodMk (measurable_solPath hL' hS')
  have hR := measurableSet_solRel (N := N) ν
  have hΛR : (P.map fun ω => (((X₀ ω, V₀ ω, Wc ω) : LData N), solPath hS.2.1 ω))
      (SolRel N ν)ᶜ = 0 := by
    rw [Measure.map_apply hpair hR.compl]
    exact ae_iff.1 (ae_mem_solRel hS hae)
  have hΛR' : (P'.map fun ω => (((X₀' ω, V₀' ω, Wc' ω) : LData N), solPath hS'.2.1 ω))
      (SolRel N ν)ᶜ = 0 := by
    rw [Measure.map_apply hpair' hR.compl]
    exact ae_iff.1 (ae_mem_solRel hS' hae')
  have hinj : ∀ p ∈ SolRel N ν, ∀ q ∈ SolRel N ν, p.1 = q.1 → p = q := by
    rintro ⟨d, z⟩ hp ⟨d', z'⟩ hq h
    simp only at h
    subst h
    exact Prod.ext rfl (solRel_functional hp hq)
  have hSB1 : StandardBorelSpace (LData N) :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance
      (@StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance)
  have hSB2 : StandardBorelSpace (SPath N) :=
    @StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance
  refine measure_eq_of_functional hR hinj hΛR hΛR' ?_
  rw [Measure.map_map measurable_fst hpair, Measure.map_map measurable_fst hpair']
  exact hlaw

end LawDetermination

end TerminalFieldCoulomb.Recovery
