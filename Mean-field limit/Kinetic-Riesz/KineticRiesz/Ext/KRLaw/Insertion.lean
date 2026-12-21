module
public import KineticRiesz.Ext.KRLaw.Admit
public import KineticRiesz.Impl.LaneC.FailIII.CondRatio
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.Round

/-- Uniform lower bound for a new parameter passing the single-pair and old-pair tests. -/
@[expose] def CanInsert (μ : Measure (Param d)) (h B V : ℝ) (G : Set (Param d))
    (n : ℕ) (p : ℝ≥0∞) : Prop :=
  ∀ m : ℕ, m ≤ n → ∀ b : Fin m → Param d, p ≤ μ {x | x ∈ G ∧ ∀ j, compat h B V x (b j)}

variable {μ : Measure (Param d)} {h B V : ℝ} {G : Set (Param d)} {p : ℝ≥0∞}

theorem canInsert_of [IsProbabilityMeasure μ] {q : ℝ≥0∞}
    (hq : ∀ x, μ {y | ¬compat h B V y x} ≤ q) (hgood : p + n * q ≤ μ G) :
    CanInsert μ h B V G n p := by
  intro m hm b
  let E := {x | x ∈ G ∧ ∀ j, compat h B V x (b j)}
  have hu : G ⊆ E ∪ (⋃ j, {x | ¬compat h B V x (b j)}) := by
    intro x hx
    by_cases hall : ∀ j, compat h B V x (b j)
    · exact Or.inl ⟨hx,hall⟩
    · exact Or.inr (Set.mem_iUnion.mpr (not_forall.mp hall))
  have he := hgood.trans ((measure_mono hu).trans (measure_union_le _ _))
  have hf : μ (⋃ j, {x | ¬compat h B V x (b j)}) ≤ n*q := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => hq (b j))).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hfin : n * q ≠ ∞ := ne_of_lt ((le_add_self.trans hgood).trans_lt (measure_lt_top _ _))
  exact (ENNReal.add_le_add_iff_left hfin).mp (by
    rw [add_comm _ p,add_comm _ (μ E)]
    exact he.trans (add_le_add le_rfl hf))

theorem insert_step [IsProbabilityMeasure μ] (hG : MeasurableSet G)
    (hp : CanInsert μ h B V G n p) {m : ℕ} (hm : m ≤ n) :
    p * Measure.pi (fun _ : Fin m => μ) {ω | admitR h B V G ω} ≤
      Measure.pi (fun _ : Fin (m+1) => μ) {ω | admitR h B V G ω} := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) (Fin.last m)
  rw [← hmp.symm.measure_preimage (admit_meas _ _ _ hG).nullMeasurableSet,
    Measure.prod_apply_symm (hmp.symm.measurable (admit_meas _ _ _ hG)),
    ← lintegral_indicator_const (admit_meas _ _ _ hG)]
  refine lintegral_mono fun b => ?_
  by_cases hb : admitR h B V G b
  · rw [Set.indicator_of_mem (show b ∈ {ω | admitR h B V G ω} from hb)]
    refine (hp m hm b).trans (measure_mono ?_)
    rintro y ⟨hy,hc⟩
    simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,Set.mem_ofPred_eq]
    refine ⟨?_,insertNth_mem_relSepSet compat_symm _ hb.2 hc⟩
    intro k
    rcases Fin.eq_self_or_eq_succAbove (Fin.last m) k with hk | ⟨k,rfl⟩
    · subst hk; simpa
    · simpa using hb.1 k
  · rw [Set.indicator_of_notMem (show b ∉ {ω | admitR h B V G ω} from hb)]
    exact bot_le

theorem insert_pow [IsProbabilityMeasure μ] (hG : MeasurableSet G)
    (hp : CanInsert μ h B V G n p) (m k : ℕ) (hm : m+k ≤ n) :
    p ^ k * Measure.pi (fun _ : Fin m => μ) {ω | admitR h B V G ω} ≤
      Measure.pi (fun _ : Fin (m+k) => μ) {ω | admitR h B V G ω} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_right (ih (by omega)) p).trans (insert_step hG hp (by omega))

theorem admit_ge [IsProbabilityMeasure μ] (hG : MeasurableSet G)
    (hp : CanInsert μ h B V G n p) :
    p ^ n ≤ Measure.pi (fun _ : Fin n => μ) {ω | admitR h B V G ω} := by
  have h0 : {ω : Fin 0 → Param d | admitR h B V G ω} = univ := by
    ext ω; simp [admitR,relSepSet_fin_zero]
  have hi := insert_pow hG hp 0 n (by omega)
  rw [Nat.zero_add] at hi
  simpa [h0] using hi

end KineticRiesz.Pro.Round
