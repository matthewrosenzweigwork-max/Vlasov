module
public import KineticRiesz.Pro.ClassExit

/-! First exit through a closed set, with a measurable increasing integral threshold. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {T r : ℝ}


theorem first_time (hT : 0 ≤ T) (B : Set (ℝ × X)) (hc : IsClosed B)
    (W : ℝ → X → ℝ) (hw : ∀ z, ContinuousOn (fun t => W t z) (Icc 0 T))
    (hw' : ∀ z, MonotoneOn (fun t => W t z) (Icc 0 T))
    (hm : ∀ t, Measurable (W t)) (r : ℝ) :
    ∃ σ : X → ℝ, Measurable σ ∧ (∀ z, 0 ≤ σ z) ∧
      (∀ z, ∀ t ∈ Icc 0 T, t < σ z → (t,z) ∉ B ∧ W t z < r) ∧
      ∀ z, σ z ≤ T → (σ z,z) ∈ B ∨ r ≤ W (σ z) z := by
  let E (z : X) := insert (T+1) {t | t ∈ Icc 0 T ∧ ((t,z) ∈ B ∨ r ≤ W t z)}
  have hE (z : X) : IsCompact (E z) := by
    unfold E
    refine IsCompact.insert ?_ (T+1)
    have he : {t | t ∈ Icc 0 T ∧ ((t,z) ∈ B ∨ r ≤ W t z)} =
        (Icc 0 T ∩ (fun t => (t,z)) ⁻¹' B) ∪ (Icc 0 T ∩ (fun t => W t z) ⁻¹' Ici r) := by
      ext t; simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_preimage,mem_Ici,and_or_left]
    rw [he]
    refine (isCompact_Icc.inter_right (hc.preimage (continuous_id.prodMk continuous_const))).union ?_
    have he' : (Icc 0 T ∩ (fun t => W t z) ⁻¹' Ici r) =
        Subtype.val '' {t : Icc (0:ℝ) T | r ≤ W t.val z} := by
      ext t
      constructor
      · rintro ⟨ht,hw⟩
        exact ⟨⟨t,ht⟩,hw,rfl⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u.2,hu⟩
    rw [he']
    have hc' : Continuous (fun t : Icc (0:ℝ) T => W t.val z) :=
      continuousOn_iff_continuous_restrict.mp (hw z)
    exact (isClosed_le continuous_const hc').isCompact.image continuous_subtype_val
  choose σ hs using fun z => (hE z).exists_isLeast (Set.insert_nonempty _ _)
  have h0 (z) : 0 ≤ σ z := by
    rcases (hs z).1 with h|h
    · rw [h]; linarith
    · exact h.1.1
  refine ⟨σ,measurable_of_Iic fun t => ?_,h0,fun z t ht hs' => ?_,fun z hz => ?_⟩
  · let a := min t T
    let K := {z : X | ∃ u ∈ Icc 0 a, (u,z) ∈ B}
    have hk : IsClosed K := by
      let P : Icc (0:ℝ) a × X → ℝ × X := fun p => (p.1.val,p.2)
      have hp : Continuous P := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      have he : K = Prod.snd '' (P ⁻¹' B) := by
        ext z
        constructor
        · rintro ⟨u,hu,huz⟩
          exact ⟨(⟨u,hu⟩,z),huz,rfl⟩
        · rintro ⟨⟨u,z⟩,huz,rfl⟩
          exact ⟨u,u.2,huz⟩
      rw [he]
      exact isClosedMap_snd_of_compactSpace _ (hc.preimage hp)
    have he : σ ⁻¹' Iic t = {z : X | T + 1 ≤ t} ∪ K ∪
        ({z : X | 0 ≤ a} ∩ {z : X | r ≤ W a z}) := by
      ext z
      change σ z ≤ t ↔ (T+1 ≤ t ∨ z ∈ K) ∨ (0 ≤ a ∧ r ≤ W a z)
      constructor
      · intro hz
        rcases (hs z).1 with h|⟨hu,h|h⟩
        · exact Or.inl (Or.inl (h ▸ hz))
        · exact Or.inl (Or.inr ⟨σ z,⟨hu.1,le_min hz hu.2⟩,h⟩)
        · have hsa : σ z ≤ a := le_min hz hu.2
          have ha := hu.1.trans hsa
          exact Or.inr ⟨ha,h.trans (hw' z hu ⟨ha,min_le_right _ _⟩ hsa)⟩
      · rintro ((h|⟨u,hu,h⟩)|⟨ha,h⟩)
        · exact ((hs z).2 (Or.inl rfl)).trans h
        · exact ((hs z).2 (Or.inr ⟨⟨hu.1,hu.2.trans (min_le_right _ _)⟩,Or.inl h⟩)).trans
            (hu.2.trans (min_le_left _ _))
        · exact ((hs z).2 (Or.inr ⟨⟨ha,min_le_right _ _⟩,Or.inr h⟩)).trans (min_le_left _ _)
    rw [he]
    exact ((measurableSet_le measurable_const measurable_const).union hk.measurableSet).union
      ((measurableSet_le measurable_const measurable_const).inter (measurableSet_le measurable_const (hm a)))
  · exact ⟨fun h => hs'.not_ge ((hs z).2 (Or.inr ⟨ht,Or.inl h⟩)),
      lt_of_not_ge fun h => hs'.not_ge ((hs z).2 (Or.inr ⟨ht,Or.inr h⟩))⟩
  · rcases (hs z).1 with h|h
    · linarith
    · exact h.2

end KineticRiesz.Pro.Class
