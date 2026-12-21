module
public import KineticRiesz.Ext.KRFinal.Sign
public import KineticRiesz.Ext.KRObs.Product
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
open KineticRiesz.LaneH
def budget (j : ℕ) : ℝ := 1 / ((j:ℝ) + 2)

theorem budget_pos (j : ℕ) : 0 < budget j := by unfold budget; positivity

structure Barrier (δ : FailData d) (s : ℝ) (j : ℕ) (o V : Bool) (I : Finset (Fin d))
    (H : ℝ) (K : Set (KRObs.Active d)) (η : ℝ) : Prop where
  pos : 0 < η
  comp : IsCompact K
  safe : ∀ x ∈ K, safeWindow δ s j o x
  run : ∀ {n : ℕ} {E : Type} [MeasurableSpace E]
      (ν : Measure E) [IsProbabilityMeasure ν] {h u σ : ℝ},
      0 < h → h ≤ 1 → 0 < u → 0 < σ → σ ≤ η →
      ∀ {S : Set (KRObs.Arr d n × E)}, MeasurableSet S →
      ∀ {z : KRObs.Arr d n × E → Fin n → KRObs.Duo d}, Measurable z →
      (∀ x ∈ S, ∀ i, x.1 i ∈ window δ j o) →
      (∀ x ∈ S, ∀ i, KRObs.free V u (KRObs.side V h * (H * σ)) (KRObs.broken h (x.1 i))) →
      (∀ x ∈ S, ∀ i, ‖KRObs.err h (x.1 i) (z x i)‖ ≤ σ) →
      (∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → ∀ i,
        dist (KRObs.err h (x.1 i) (z x i)) (KRObs.err h (y.1 i) (z y i)) ≤
        η * dist (KRObs.normalize h x.1) (KRObs.normalize h y.1)) →
      KRObs.outcome ν V I (activeWeight δ j o) K (budget j) h u S z

theorem exists_barrier (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) {j : ℕ} (hj : 1 ≤ j)
    (o V : Bool) (I : Finset (Fin d)) :
    let δ := pairBundle d hd s
    ∃ H : ℝ, 0 < H ∧ ∀ M, H ≤ M → ∃ K η, Barrier δ s j o V I M K η := by
  intro δ
  have hδ : IsFailData d s δ := isFailData_pairBundle hd (Or.inl hs)
  obtain ⟨hk,K,hK,hi,hsf⟩ := enlarge hd hs hj o
  obtain ⟨hw,hm⟩ := activeLaw_eq hd hδ j o
  have : IsProbabilityMeasure (volume.withDensity (activeWeight δ j o)) := by
    rw [← hw]; exact active_prob hd hδ j o
  have hh : ∀ x ∈ window δ j o, safeWindow δ s j o x :=
    fun x hx => hsf x (mem_of_mem_nhds (hi x hx))
  obtain ⟨r,hr,hr'⟩ := weight_compare hk hi (activeWeight_finite δ j o)
    (fun x hx => (hh x hx).2.1.1) (fun x hx => (hh x hx).2.1.2) (budget_pos j)
  obtain ⟨H,η,hH,hη,h⟩ := KRObs.obs_product V I hm hk hK.measurableSet
    (fun x hx => (hh x hx).1) hr (budget_pos j) hr'
  refine ⟨H,hH,fun M hM => ⟨K,η,hη,hK,hsf,?_⟩⟩
  intro n E _ ν _ h₀ u σ hp ha hu hσ hσ' S hS z hz hs' hfree
  apply h ν hp ha hu hσ hσ' hS hz hs'
  intro x hx i k hk
  have hl : KRObs.side V h₀ * (H * σ) ≤ KRObs.side V h₀ * (M * σ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hσ.le)
      (by cases V <;> simp [KRObs.side,hp.le])
  exact ⟨fun l => hl.trans ((hfree x hx i k hk).1 l), fun l => hl.trans ((hfree x hx i k hk).2 l)⟩

theorem barriers (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) :
    ∃ M : ℕ → ℝ, (∀ j, 0 < M j) ∧ ∀ j : ℕ, 1 ≤ j → ∀ o V I, ∃ K η,
      Barrier (pairBundle d hd s) s j o V I (M j) K η := by
  suffices ∀ j : ℕ, ∃ m : ℝ, 0 < m ∧ (1 ≤ j → ∀ o V I, ∃ K η,
      Barrier (pairBundle d hd s) s j o V I m K η) by
    choose m h hm using this
    exact ⟨m,h,hm⟩
  intro j
  by_cases hj : 1 ≤ j
  · choose H _ hg using (fun i : Bool × Bool × Finset (Fin d) =>
      exists_barrier hd hs hj i.1 i.2.1 i.2.2)
    obtain ⟨m,hm⟩ := (Set.finite_range H).bddAbove
    exact ⟨max 1 m,lt_max_of_lt_left one_pos, fun _ o V I =>
      hg (o,V,I) _ ((hm (mem_range_self _)).trans (le_max_right _ _))⟩
  exact ⟨1,one_pos, fun h => (hj h).elim⟩
end KineticRiesz.Pro.Round
