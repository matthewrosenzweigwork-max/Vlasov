module
public import KineticRiesz.Ext.KRCycles.Pack
public import KineticRiesz.Ext.KRCycles.Matching
public import KineticRiesz.LaneG.FailureProduct

public section
noncomputable section
namespace KRCycles
open Set MeasureTheory Function
open KineticRiesz.Impl.LaneL.Round KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {α : Type*} {n N : ℕ}

def indices {s : Fin (2*n) → Fin (2*n)} (a : Fin n → Fin (2*n)) :
    Fin (2*n) → Fin (2*n) := pack (fun i => (a i,s (a i)))

theorem pack_surjective {s : Fin (2*n) → Fin (2*n)} (hs : ∀ i, s i ≠ i ∧ s (s i) = i)
    (a : Fin n → Fin (2*n)) (h : ∀ i, i < s i → ∃ j, a j = i) :
    Surjective (indices (s := s) a) := by
  intro i
  unfold indices
  rcases lt_or_gt_of_ne (hs i).1 with hi|hi
  · obtain ⟨j,hj⟩ := h (s i) (by rw [(hs i).2]; exact hi)
    exact ⟨finProdFinEquiv ((1 : Fin 2), j), by simp [hj, (hs i).2]⟩
  · obtain ⟨j,hj⟩ := h i hi
    exact ⟨finProdFinEquiv ((0 : Fin 2), j), by simp [hj]⟩

theorem edge_repr (s : Fin (2*n) → Fin (2*n)) (hs : s ∈ matchings Finset.univ) :
    ∃ π : Equiv.Perm (Fin (2*n)), ∀ (k : α → α → ℝ≥0∞) (y : Fin (2*n) → α),
      edgeProd Finset.univ s (fun _ => k) y = ∏ i : Fin n,
        k (y (π (finProdFinEquiv ((0 : Fin 2), i)))) (y (π (finProdFinEquiv ((1 : Fin 2), i)))) := by
  classical
  let E := Finset.univ.filter (fun i => i < s i)
  have h : ∀ i, s i ≠ i ∧ s (s i) = i := fun i =>
    ((c3a_mem _ _).mp hs).1 i (Finset.mem_univ i) |>.2
  have hE : Fintype.card E = n := by
    rw [Fintype.card_coe]
    exact c3a_card_r (Fintype.card_fin _) s h
  let e : Fin n ≃ E := (Fintype.equivFinOfCardEq hE).symm
  let a := fun i => (e i).val
  have surj : ∀ i, i < s i → ∃ j, a j = i := by
    intro i hi
    have hiE : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    exact ⟨e.symm ⟨i,hiE⟩, by simp [a]⟩
  let π := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (pack_surjective h a surj))
  refine ⟨π, fun k y => ?_⟩
  have e0 i : π (finProdFinEquiv ((0 : Fin 2), i)) = a i := pack_zero (fun j => (a j,s (a j))) i
  have e1 i : π (finProdFinEquiv ((1 : Fin 2), i)) = s (a i) := pack_one (fun j => (a j,s (a j))) i
  simp_rw [e0,e1]
  change ∏ i ∈ E, k (y i) (y (s i)) = _
  exact (Finset.prod_attach E (fun i => k (y i) (y (s i)))).symm.trans
    (Fintype.prod_equiv e.symm _ _ fun i => by simp [a])

variable [MeasurableSpace α]

theorem mp_perm (P : Measure α) [IsProbabilityMeasure P] (π : Equiv.Perm (Fin N)) :
    (Measure.pi (fun _ : Fin N => P)).map (fun x i => x (π i)) =
      Measure.pi (fun _ : Fin N => P) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => measurable_pi_apply (π i))
      (MeasurableSet.univ_pi hs)]
  have he : (fun x i => x (π i)) ⁻¹' (univ.pi s) = univ.pi (fun i => s (π.symm i)) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, forall_const]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => by simpa using h (π i)⟩
  rw [he, Measure.pi_pi]
  exact Fintype.prod_equiv π.symm _ _ (fun i => rfl)

theorem mp_pack (P : Measure α) [IsProbabilityMeasure P] :
    (Measure.pi (fun _ : Fin n => P.prod P)).map pack =
      Measure.pi (fun _ : Fin (2*n) => P) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_pack (MeasurableSet.univ_pi hs)]
  have he : pack ⁻¹' (univ.pi s) = univ.pi (fun i : Fin n =>
      (s (finProdFinEquiv ((0 : Fin 2), i))) ×ˢ (s (finProdFinEquiv ((1 : Fin 2), i)))) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, forall_const, mem_prod]
    constructor
    · intro h i
      exact ⟨by simpa using h (finProdFinEquiv ((0 : Fin 2),i)),
        by simpa using h (finProdFinEquiv ((1 : Fin 2),i))⟩
    · intro h j
      obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
      fin_cases a
      · simpa using (h i).1
      · simpa using (h i).2
  rw [he, Measure.pi_pi]
  simp_rw [Measure.prod_prod]
  rw [Finset.prod_mul_distrib]
  have he' := Fintype.prod_equiv (finProdFinEquiv (m := 2) (n := n))
      (fun p => P (s (finProdFinEquiv p))) (fun i => P (s i)) (fun i => rfl)
  rw [← he', Fintype.prod_prod_type, Fin.prod_univ_two]

theorem pi_weight (P J : Measure α) [IsFiniteMeasure J] [IsFiniteMeasure P]
    (k : α → ℝ≥0∞) (hk : Measurable k) (e : J = P.withDensity k) :
    Measure.pi (fun _ : Fin n => J) =
      (Measure.pi (fun _ : Fin n => P)).withDensity (fun x => ∏ i, k (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_pi_prod n _ (fun _ => k) (fun _ => hk)]
  exact Finset.prod_congr rfl fun i _ => by rw [e, withDensity_apply _ (hs i)]

end KRCycles
end
