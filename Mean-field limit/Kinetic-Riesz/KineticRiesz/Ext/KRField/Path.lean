module

public import KineticRiesz.Ext.KRField.Joint
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Tightness and identification of path laws. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter ProbabilityTheory MeasureTheory Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem map_eq_of_approx {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m : ℕ} {F : ℕ → X → Fin m → ℝ} {G : X → Fin m → ℝ}
    (hF : ∀ j, Continuous (F j)) (hG : Continuous G)
    (he : ∀ j, μ.map (F j) = ν.map (F j))
    (hμ : ∀ k, TendstoInMeasure μ (fun j x => F j x k) atTop (fun x => G x k))
    (hν : ∀ k, TendstoInMeasure ν (fun j x => F j x k) atTop (fun x => G x k)) :
    μ.map G = ν.map G := by
  have h {P : Measure X} [IsProbabilityMeasure P]
      (hP : ∀ k, TendstoInMeasure P (fun j x => F j x k) atTop (fun x => G x k)) :
      TendstoInDistribution F atTop G (fun _ => P) P := by
    have h' : TendstoInMeasure P F atTop G := by
      rw [tendstoInMeasure_iff_norm]
      refine finite_tail (μ := fun _ => P) (X := fun _ => G) (Y := F) ?_
      intro k
      simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp (hP k)
    exact h'.tendstoInDistribution_of_aemeasurable (fun j => (hF j).aemeasurable) hG.aemeasurable
  have hμ' := (h hμ).tendsto
  have hν' := (h hν).tendsto
  have ht := tendsto_nhds_unique hμ' (hν'.congr (fun j => Subtype.ext (he j).symm))
  exact congrArg Subtype.val ht

theorem path_limit_of_tight_unique [T2Space X] {Ω : ℕ → Type}
    [∀ N, MeasurableSpace (Ω N)] {Q : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (Q N)]
    {Y : ∀ N, Ω N → X} (hm : ∀ N, AEMeasurable (Y N) (Q N))
    (ht : IsTightMeasureSet (range (fun N => (Q N).map (Y N))))
    (hu : ∀ {l r : Filter ℕ} [l.NeBot] [r.NeBot], l ≤ atTop → r ≤ atTop →
      ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      TendstoInDistribution Y l id Q μ → TendstoInDistribution Y r id Q ν → μ = ν) :
    ∃ (μ : Measure X) (_ : IsProbabilityMeasure μ), TendstoInDistribution Y atTop id Q μ := by
  let ρ : ℕ → ProbabilityMeasure X := fun N => ⟨(Q N).map (Y N),
    by have := hm N; infer_instance⟩
  have hc : IsCompact (closure (range ρ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht using 1
    ext μ
    constructor
    · rintro ⟨ν, ⟨N, rfl⟩, rfl⟩
      exact ⟨N,rfl⟩
    · rintro ⟨N,rfl⟩
      exact ⟨ρ N,mem_range_self N,rfl⟩
  have he : ∀ᶠ N in atTop, ρ N ∈ closure (range ρ) :=
    Eventually.of_forall fun N => subset_closure (mem_range_self N)
  have hcl {μ : ProbabilityMeasure X} (hp : MapClusterPt μ atTop ρ) :
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ TendstoInDistribution Y l id Q (μ : Measure X) := by
    let l := atTop ⊓ comap ρ (𝓝 μ)
    have hne : l.NeBot := by
      apply neBot_inf_comap_iff_map.mpr
      simpa only [inf_comm] using hp.clusterPt.neBot
    refine ⟨l,hne,inf_le_left,hm,aemeasurable_id,?_⟩
    have hρ : Tendsto ρ l (𝓝 μ) := tendsto_iff_comap.mpr inf_le_right
    simpa [ρ] using! hρ
  obtain ⟨μ, _, hp⟩ := hc.exists_mapClusterPt_of_frequently he.frequently
  obtain ⟨l,hl,hl',hμ⟩ := hcl hp
  refine ⟨(μ : Measure X),inferInstance,hm,aemeasurable_id,?_⟩
  suffices Tendsto ρ atTop (𝓝 μ) by simpa [ρ] using! this
  refine hc.tendsto_nhds_of_unique_mapClusterPt he ?_
  intro ν _ hν
  obtain ⟨r,hr,hr',hν⟩ := hcl hν
  exact Subtype.ext (hu hr' hl' (ν : Measure X) (μ : Measure X) hν hμ)

#print axioms map_eq_of_approx
#print axioms path_limit_of_tight_unique
end KineticRiesz.Pro.Fluct
