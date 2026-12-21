module
public import KineticRiesz.Ext.ICPack.Vitali

/-! Finite selection in the weighted measure. No global bounds on the
condition numbers and no measurability of a choice of ellipsoids are used. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Function Topology
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Iso" => X ≃L[ℝ] X

theorem icGood_mono (Q : Iso → X → Prop) : Monotone (icGood Q) := by
  intro i j hij x hx
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  obtain ⟨T,hT,hT',hq⟩ := hx
  exact ⟨T,hT.trans h,hT'.trans h,hq⟩

theorem ic_mass_exhaustion
    (f : X → ℝ) (hf : Measurable f)
    (Q : Iso → X → Prop)
    (hQ : ∀ x, 0 < f x → ∃ T : Iso, ∀ᶠ y in 𝓝 x, Q T y)
    {a : ℝ} (h : ENNReal.ofReal a < ∫⁻ x, ENNReal.ofReal (f x)) :
    ∃ k : ℕ, 0 < (k:ℝ) ∧ ENNReal.ofReal a <
      (volume.withDensity (fun x => ENNReal.ofReal (f x))) (icGood Q k) := by
  let μ : Measure X := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hU : ENNReal.ofReal a < μ (⋃ k, icGood Q k) := by
    have h' : ENNReal.ofReal a < μ univ := by
      unfold μ
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine h'.trans_le (measure_mono_ae ?_)
    change ∀ᵐ x ∂μ, x ∈ (univ : Set X) → x ∈ ⋃ k, icGood Q k
    unfold μ
    rw [ae_withDensity_iff hf.ennreal_ofReal]
    refine ae_of_all _ fun x hx _ => ?_
    obtain ⟨T,hT⟩ := hQ x (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx))
    obtain ⟨k,hk⟩ := exists_nat_ge (max ‖T.toContinuousLinearMap‖ ‖T.symm.toContinuousLinearMap‖)
    exact mem_iUnion.mpr ⟨k,T,(max_le_iff.mp hk).1,(max_le_iff.mp hk).2,hT⟩
  rw [(icGood_mono Q).measure_iUnion] at hU
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp hU
  exact ⟨k+1, by positivity, hk.trans_le (measure_mono (icGood_mono Q (Nat.le_succ k)))⟩

theorem ic_mass_finite
    (f : X → ℝ) (hf : Measurable f)
    (Q : Iso → X → Prop)
    (hQ : ∀ x, 0 < f x → ∃ T : Iso, ∀ᶠ y in 𝓝 x, Q T y)
    {a : ℝ} (ha : 0 < a) (h : ENNReal.ofReal a < ∫⁻ x, ENNReal.ofReal (f x)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (x : ι → X) (r : ι → ℝ) (T : ι → Iso),
      let E := fun i => icEllClosed (x i) (r i) (T i)
      (∀ i, 0 < r i) ∧ (∀ i, ∀ y ∈ E i, Q (T i) y) ∧
      Pairwise (Disjoint on E) ∧
      ENNReal.ofReal a < ∑ i, volume.withDensity (fun y => ENNReal.ofReal (f y)) (E i) := by
  classical
  let μ : Measure X := volume.withDensity (fun x => ENNReal.ofReal (f x))
  obtain ⟨k,hk,hs⟩ := ic_mass_exhaustion f hf Q hQ h
  obtain ⟨u,hu,hu',hd,hn⟩ := ic_vitali Q k hk
  let B := fun p : X × ℝ × Iso => icEllClosed p.1 p.2.1 p.2.2
  let U := ⋃ p ∈ u, B p
  have he : μ (icGood Q k \ U) = 0 :=
    withDensity_absolutelyContinuous _ _ hn
  have hi : μ (icGood Q k) ≤ μ U := by
    have hh : icGood Q k ⊆ (icGood Q k \ U) ∪ U := by
      intro x hx
      by_cases hx' : x ∈ U
      · exact Or.inr hx'
      · exact Or.inl ⟨hx,hx'⟩
    exact (measure_mono hh).trans ((measure_union_le _ _).trans_eq (by rw [he,zero_add]))
  have ht := hs.trans_le (hi.trans (measure_biUnion_le μ hu' B))
  rw [ENNReal.tsum_eq_iSup_sum] at ht
  obtain ⟨I,hI⟩ := lt_iSup_iff.mp ht
  have hne : I.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.sum_empty] at hI
    exact (ENNReal.ofReal_pos.mpr ha).not_ge hI.le
  let P := fun i : I => i.val.val
  refine ⟨I, inferInstance, ⟨hne.choose,hne.choose_spec⟩,
    fun i => (P i).1, fun i => (P i).2.1, fun i => (P i).2.2, ?_⟩
  intro E
  refine ⟨fun i => (hu i.val.property).1,fun i => (hu i.val.property).2.2.2,?_,?_⟩
  · intro i j hij
    exact hd i.val.property j.val.property (fun e => hij (Subtype.ext (Subtype.ext e)))
  · change ENNReal.ofReal a < ∑ i : I, μ (B (P i))
    rw [← Finset.sum_attach I (fun p : u => μ (B p))] at hI
    exact hI

#print axioms ic_mass_finite
end KineticRiesz.Pro.IC
