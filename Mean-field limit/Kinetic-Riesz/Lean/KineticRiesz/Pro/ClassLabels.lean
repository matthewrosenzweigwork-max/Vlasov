module
public import KineticRiesz.Pro.ClassSample
public import KineticRiesz.Impl.LaneG.FailEntSymm

/-! Reindexing the averaging measure and its fixed marginals. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneG.FailEnt
attribute [local instance] phaseHaar configHaar
variable {d q n N k m : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {u c t : ℝ}
variable {side : Fin n → Fin q → ℕ} (e : Fin N ≃ Vertex side)
variable {f : Config d N → ℝ}

def labelled (hq : 2*q ≤ d) (e : Fin N ≃ Vertex side) (ξ : DataSp d q n side) :=
  fun a => arrayMap hq ξ (e a)

theorem array_symm (hq : 2*q ≤ d) (P : Measure (DataSp d q n side)) :
    arrayLaw hq N P = symmLaw (P.map (labelled hq e)) := by
  let E : Equiv.Perm (Fin N) ≃ (Fin N ≃ Vertex side) :=
    ⟨fun σ => σ.trans e,fun r => r.trans e.symm,by intro σ; apply Equiv.ext; intro i; simp,by intro r; apply Equiv.ext; intro i; simp⟩
  rw [arrayLaw,symmLaw, Fintype.card_congr E]
  congr 1
  rw [← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Measure.map_map (measurable_comp_perm σ)
    (show Measurable (labelled hq e) from labelled_measurable hq e)]
  rfl

theorem experiment_prob (hb : BumpWith q hq c h μ) (hu : 0 < u) (hM : 0 < massKept μ u)
    (hf : GoodNoise e t f) : IsProbabilityMeasure (experiment e μ u f) := by
  have := restore_densMeas_isProb (trimmed_spec hb hu hM).1
  have : IsProbabilityMeasure (prodLaw (trimmed μ u) n) := by unfold prodLaw; infer_instance
  have : IsProbabilityMeasure (configMeas f) := hf.2.2.2.1
  exact (Measure.isProbabilityMeasure_map_iff (latent_meas e).aemeasurable).mpr inferInstance

theorem experiment_reps (r : Phase d → ℝ) (u : ℝ) (hf : GoodNoise e t f) :
    (experiment e r u f).map Prod.fst = prodLaw (trimmed r u) n := by
  have : IsProbabilityMeasure (configMeas f) := hf.2.2.2.1
  rw [experiment,Measure.map_map measurable_fst (latent_meas e)]
  change ((prodLaw (trimmed r u) n).prod (configMeas f)).map Prod.fst = _
  rw [Measure.map_fst_prod,measure_univ,one_smul]

theorem entropy_experiment (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u) (hM : 0 < massKept μ u) (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (hm0 : 0 < m) (hm : ∀ i l, side i l ≤ m)
    {M : ℕ} (hcard : ∀ i, Fintype.card (GridIdx (side i)) ≤ M) (hk : k ≤ N) :
    ∃ β : ℝ≥0∞, β * ↑(N - 1) ≤ (k:ℝ≥0∞) * k * M ∧
      klDiv (margLE k hk (arrayLaw hq N (experiment e μ u f))) (prodLaw μ k) ≤
      ENNReal.ofReal (Real.log (((ENNReal.ofReal (massKept μ u)⁻¹)^k).toReal)) +
        β * ENNReal.ofReal (Real.log ((projectCost d n N k m t * ((ENNReal.ofReal (u/2))^k)⁻¹).toReal)) := by
  have := experiment_prob e hb hu hM hf
  have : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have : IsProbabilityMeasure (prodLaw μ k) := by unfold prodLaw; infer_instance
  have hml : Measurable (labelled hq e) := labelled_measurable hq e
  have : IsProbabilityMeasure ((experiment e μ u f).map (labelled hq e)) :=
    (Measure.isProbabilityMeasure_map_iff hml.aemeasurable).mpr inferInstance
  rw [array_symm e]
  refine label_entropy (fun a => (e a).1) hk M ?_ _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (projectCost_ne_top ht)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos hu)).ne'))) ?_ ?_
  · intro x
    let i := (e x).1
    let G := fun a : GridIdx (side i) => e.symm ⟨i,a⟩
    refine le_trans ?_ (hcard i)
    calc
      _ ≤ (Finset.univ.image G).card := by
        apply Finset.card_le_card
        intro y hy
        have hy' : (e y).1 = i := (Finset.mem_filter.mp hy).2
        obtain ⟨⟨j,a⟩,he⟩ := e.symm.surjective y
        subst y
        rw [Equiv.apply_symm_apply] at hy'
        change j = i at hy'
        subst j
        exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
      _ ≤ _ := Finset.card_image_le.trans_eq Finset.card_univ
  · intro b hg
    have hm' : Measurable (fun Z : Config d N => fun i => Z (b i)) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    rw [Measure.map_map hm' hml]
    exact display_good e hS hb hu hM hf ht hmargin b hg
  · intro b
    have hm' : Measurable (fun Z : Config d N => fun i => Z (b i)) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    rw [Measure.map_map hm' hml]
    exact display_bad e hS hb hu hM hf ht hmargin hm0 hm b

end KineticRiesz.Pro.Class
