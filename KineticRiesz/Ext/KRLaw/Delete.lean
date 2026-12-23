module
public import KineticRiesz.Ext.KRLaw.Insertion
public import KineticRiesz.Impl.LaneF.RestoreBasic

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.Round KineticRiesz.Impl.LaneC.FailIII

variable {μ : Measure (Param d)} {h B V : ℝ} {G : Set (Param d)} {p : ℝ≥0∞}

@[expose] def valid (h B V : ℝ) (G : Set (Param d)) (ι : Type) : Set (ι → Param d) :=
  {ω | (∀ i, ω i ∈ G) ∧ ω ∈ relSepSet (compat h B V) ι}

theorem valid_meas (h B V : ℝ) (hG : MeasurableSet G) (ι : Type) [Fintype ι] :
    MeasurableSet (valid h B V G ι) := by
  simp only [valid, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurable_pi_apply i hG).inter
    (measurableSet_relSepSet (compat_meas h B V) _)

theorem valid_eq_card (μ : Measure (Param d)) [IsProbabilityMeasure μ]
    (h B V : ℝ) (G : Set (Param d)) (ι : Type) [Fintype ι] :
    Measure.pi (fun _ : ι => μ) (valid h B V G ι) =
      Measure.pi (fun _ : Fin (Fintype.card ι) => μ) {ω | admitR h B V G ω} := by
  let e := Fintype.equivFin ι
  have hmp := measurePreserving_arrowCongr' (fun _ : ι => μ)
    (fun _ : Fin (Fintype.card ι) => μ) e (MeasurableEquiv.refl (Param d))
    (fun _ => MeasurePreserving.id μ)
  rw [← hmp.measure_preimage_equiv]
  congr 1
  ext ω
  change _ ↔ admitR h B V G (fun i => ω (e.symm i))
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨fun i => h1 _,fun i l h => h2 _ _ (e.symm.injective.ne h)⟩
  · rintro ⟨h1,h2⟩
    refine ⟨fun i => ?_,fun i l hil => ?_⟩
    · simpa using h1 (e i)
    · simpa using h2 (e i) (e l) (e.injective.ne hil)

@[expose] def off (h B V : ℝ) (G : Set (Param d)) (sel : Fin n → Prop) :
    Set (Fin n → Param d) :=
  {ω | (fun i : {i // ¬sel i} => ω i.val) ∈ valid h B V G _}

theorem delete [IsProbabilityMeasure μ] (hG : MeasurableSet G)
    (hp : CanInsert μ h B V G n p) (sel : Fin n → Prop) [DecidablePred sel] :
    p ^ Fintype.card (Subtype sel) • (Measure.pi (fun _ : Fin n => μ))[|{ω | admitR h B V G ω}] ≤
      (Measure.pi (fun _ : Fin n => μ))[|off h B V G sel] := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) sel
  have hset : off h B V G sel =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Param d) sel) ⁻¹'
        (univ ×ˢ valid h B V G {i // ¬sel i}) := by
    ext ω
    simp only [off, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and]
    rfl
  refine smul_cond_le_cond _ (admit_meas _ _ _ hG) ?_ ?_ ?_
  · rw [hset]
    exact hmp.measurable (MeasurableSet.univ.prod (valid_meas _ _ _ hG _))
  · rintro ω ⟨h1,h2⟩
    exact ⟨fun i => h1 _,fun i l hil => h2 _ _ (fun h => hil (Subtype.ext h))⟩
  · rw [hset,hmp.measure_preimage_equiv,Measure.prod_prod,measure_univ,one_mul,valid_eq_card]
    have e : Fintype.card {i // ¬sel i} + Fintype.card (Subtype sel) = n := by
      rw [Fintype.card_subtype_compl,Fintype.card_fin]
      have : Fintype.card (Subtype sel) ≤ n := by simpa using Fintype.card_subtype_le sel
      exact Nat.sub_add_cancel this
    have hi := insert_pow hG hp _ _ e.le
    rw [e] at hi
    exact hi


theorem off_pair [IsProbabilityMeasure μ] (hG : MeasurableSet G) (h B V : ℝ)
    (sel : Fin n → Prop) [DecidablePred sel] (i l : Fin n) (hi : sel i) (hl : sel l) (hil : i ≠ l) :
    ((Measure.pi (fun _ : Fin n => μ))[|off h B V G sel]).map (fun ω => (ω i, ω l)) ≤ μ.prod μ := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) sel
  let U := valid h B V G {i // ¬sel i}
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Param d) sel
  have hset : off h B V G sel = e ⁻¹' (univ ×ˢ U) := by
    ext ω
    simp only [off, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and]
    rfl
  let φ := fun ω : Fin n → Param d => (ω i, ω l)
  have hm : Measurable φ := (measurable_pi_apply i).prodMk (measurable_pi_apply l)
  have hmoff : MeasurableSet (off h B V G sel) := by
    rw [hset]
    exact hmp.measurable (MeasurableSet.univ.prod (valid_meas _ _ _ hG _))
  refine Measure.le_iff.mpr fun S hS => ?_
  let T := {q : Subtype sel → Param d | (q ⟨i,hi⟩,q ⟨l,hl⟩) ∈ S}
  have hE : off h B V G sel ∩ φ ⁻¹' S = e ⁻¹' (T ×ˢ U) := by
    ext ω; exact and_comm
  rw [Measure.map_apply hm hS,cond_apply hmoff,hE,hset]
  rw [hmp.measure_preimage_equiv,hmp.measure_preimage_equiv,Measure.prod_prod,Measure.prod_prod,
    measure_univ,one_mul,mul_left_comm]
  have ht : Measure.pi (fun _ : Subtype sel => μ) T = μ.prod μ S := by
    have hφ : Measure.pi (fun _ : Fin n => μ) (φ ⁻¹' S) = μ.prod μ S := by
      rw [← Measure.map_apply hm hS, Impl.LaneF.restore_map_pair_pi μ hil]
    have hs' : φ ⁻¹' S = e ⁻¹' (T ×ˢ univ) := by ext ω; exact ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
    rwa [hs', hmp.measure_preimage_equiv, Measure.prod_prod, measure_univ, mul_one] at hφ
  rw [ht]
  exact (mul_le_mul_of_nonneg_left (ENNReal.inv_mul_le_one _) bot_le).trans_eq (mul_one _)


theorem pair_delete [IsProbabilityMeasure μ] (hG : MeasurableSet G)
    (hp : CanInsert μ h B V G n p) (hp0 : (2 : ℝ≥0∞)⁻¹ ≤ p) (i l : Fin n) (hil : i ≠ l) :
    ((Measure.pi (fun _ : Fin n => μ))[|{ω | admitR h B V G ω}]).map (fun ω => (ω i, ω l)) ≤
      (4 : ℝ≥0∞) • μ.prod μ := by
  classical
  let sel := fun k => k = i ∨ k = l
  have hcard : Fintype.card (Subtype sel) = 2 := by
    rw [Fintype.card_subtype]
    have he : Finset.univ.filter sel = {i,l} := by ext k; simp [sel]
    rw [he, Finset.card_pair hil]
  let π := Measure.pi (fun _ : Fin n => μ)
  let φ := fun ω : Fin n → Param d => (ω i,ω l)
  have hm : Measurable φ := (measurable_pi_apply i).prodMk (measurable_pi_apply l)
  have h1 := (Measure.map_mono (delete hG hp sel) hm).trans
    (off_pair hG _ _ _ sel i l (Or.inl rfl) (Or.inr rfl) hil)
  rw [Measure.map_smul _ hm.aemeasurable,hcard] at h1
  have h2 := (show ((2:ℝ≥0∞)⁻¹)^2 • (π[|{ω | admitR h B V G ω}]).map φ ≤ μ.prod μ from
    le_trans (by intro A; rw [Measure.smul_apply,Measure.smul_apply]; exact mul_le_mul_left (pow_le_pow_left' hp0 2) _) h1)
  have h3 : (4:ℝ≥0∞) * ((2:ℝ≥0∞)⁻¹)^2 = 1 := by
    rw [← show (2:ℝ≥0∞)^2 = 4 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num)
      (by simp),one_pow]
  refine le_trans ?_ (show (4:ℝ≥0∞) • (((2:ℝ≥0∞)⁻¹)^2 • (π[|{ω | admitR h B V G ω}]).map φ)
      ≤ (4:ℝ≥0∞) • μ.prod μ from by intro A; rw [Measure.smul_apply,Measure.smul_apply]; exact mul_le_mul_right (h2 A) _)
  rw [smul_smul,h3,one_smul]

end KineticRiesz.Pro.Round
