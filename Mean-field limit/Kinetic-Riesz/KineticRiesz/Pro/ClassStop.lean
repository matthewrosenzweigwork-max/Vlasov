module
public import KineticRiesz.Pro.ClassChange
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {T r : ℝ}


theorem first_change (hT : 0 ≤ T) (B : Set (ℝ × X)) (hc : IsClosed B)
    {F : X → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {M : ℝ} (hM : 0 ≤ M)
    (U : ℝ → X → ℝ)
    (hu : ∀ t ∈ Icc 0 T, ∀ z, (t,z) ∉ B → 0 ≤ U t z)
    (hd : ∀ t ∈ Ioo 0 T, ∀ z, (t,z) ∉ B → ∃ v, HasDerivAt (F z) v t ∧ |v| ≤ M ∧ |v| ≤ U t z)
    (r : ℝ) :
    ∃ (σ : X → ℝ) (D : ℝ → X → ℝ),
      Measurable σ ∧ (∀ z, 0 ≤ σ z) ∧
      Measurable (fun p : X × ℝ => D p.2 p.1) ∧
      (∀ z, IntervalIntegrable (fun t => D t z) volume 0 T) ∧
      (∀ z, ∀ t ∈ Icc 0 T, σ z ≤ t → D t z = 0 ∧ 0 ≤ accum D t z) ∧
      (∀ z, ∀ t ∈ Icc 0 T, t < σ z → (t,z) ∉ B ∧ D t z ≤ U t z ∧ accum D t z < r ∧
          |F z t - F z 0| ≤ accum D t z) ∧
      ∀ z, σ z ≤ T → (σ z,z) ∈ B ∨ r ≤ accum D T z := by
  obtain ⟨σ,D,hσ,h0,hm,hi,hzero,hpre,hex⟩ := first_freeze hT B hc hM (rate_meas hF T M)
    (rate_nonneg hM F) r
  refine ⟨σ,D,hσ,h0,hm,hi,hzero,?_,hex⟩
  intro z t ht hs
  obtain ⟨hb,he,hl⟩ := hpre z t ht hs
  refine ⟨hb,?_,hl,?_⟩
  · rw [he]
    unfold rate
    split
    · rename_i h
      obtain ⟨v,hv,_,hvu⟩ := hd t h z hb
      rw [hv.deriv]
      exact (min_le_right _ _).trans hvu
    · exact hu t ht z hb
  · rw [accum_eq ht.1]
    have hc' : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)
    refine change_le ht hc'.continuousOn ((hi z).mono_set ?_) ?_
    · rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    · intro u h
      have hut : u ∈ Ioo 0 T := ⟨h.1,h.2.trans_le ht.2⟩
      obtain ⟨hbu,heu,_⟩ := hpre z u (Ioo_subset_Icc_self hut) (h.2.trans hs)
      obtain ⟨v,hv,hvm,_⟩ := hd u hut z hbu
      refine ⟨v,hv,?_⟩
      rw [heu,rate,ite_eq_left hut,hv.deriv,min_eq_right hvm]

#print axioms first_change
end KineticRiesz.Pro.Class
