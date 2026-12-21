module
public import KineticRiesz.Pro.ClassLabels
public import KineticRiesz.Impl.LaneG.FailEntSymm

/-! Representative, pair and one-particle bounds on the actual experiment. -/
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

theorem display_one (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u) (hM : 0 < massKept μ u) (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2) (i : Fin N) :
    (experiment e μ u f).map (fun ξ => arrayMap hq ξ (e i)) ≤
      (ENNReal.ofReal (massKept μ u)⁻¹) • densMeas μ := by
  let b : Fin 1 ↪ Fin N := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have h := display_good e hS hb hu hM hf ht hmargin b (fun _ _ _ => Subsingleton.elim _ _)
  have hm : Measurable (fun ξ : DataSp d q n side => arrayMap hq ξ (e i)) :=
    (measurable_pi_apply _).comp (labelled_measurable hq e)
  have hm' : Measurable (fun ξ : DataSp d q n side => fun j => arrayMap hq ξ (e (b j))) :=
    measurable_pi_iff.mpr fun _ => hm
  have : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hp := measurePreserving_eval (fun _ : Fin 1 => densMeas μ) 0
  apply Measure.le_iff.mpr
  intro B hB
  have h' := h ((fun Z => Z (0:Fin 1)) ⁻¹' B)
  rw [Measure.map_apply hm' (hp.measurable hB), Measure.smul_apply, pow_one,
    prodLaw,hp.measure_preimage hB.nullMeasurableSet] at h'
  rw [Measure.map_apply hm hB,Measure.smul_apply]
  exact h'

theorem display_pair (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u) (hM : 0 < massKept μ u) (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2) (a a' : Vertex side) (ha : a.1 ≠ a'.1) :
    (experiment e μ u f).map (fun ξ => (arrayMap hq ξ a, arrayMap hq ξ a')) ≤
      (ENNReal.ofReal (massKept μ u)⁻¹)^2 • (densMeas μ).prod (densMeas μ) := by
  let b₀ : Fin 2 → Fin N := ![e.symm a,e.symm a']
  have hg : Function.Injective (fun i => (e (b₀ i)).1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [b₀,ha,ha.symm] at hij ⊢
  let b : Fin 2 ↪ Fin N := ⟨b₀,fun i j h => hg (congrArg (fun y => (e y).1) h)⟩
  have h := display_good e hS hb hu hM hf ht hmargin b hg
  let F := fun ξ : DataSp d q n side => fun j => arrayMap hq ξ (e (b j))
  let ψ := fun Z : Config d 2 => (Z 0,Z 1)
  have hm : Measurable F := measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply _).comp (labelled_measurable hq e)
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  have he : (fun ξ : DataSp d q n side => (arrayMap hq ξ a,arrayMap hq ξ a')) = ψ ∘ F := by
    funext ξ
    simp [ψ,F,show b 0 = e.symm a from rfl,show b 1 = e.symm a' from rfl]
  have : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hpair : (prodLaw μ 2).map ψ = (densMeas μ).prod (densMeas μ) :=
    restore_map_pair_pi _ (show (0:Fin 2) ≠ 1 by decide)
  apply Measure.le_iff.mpr
  intro B hB
  rw [he, ← Measure.map_map hψ hm,Measure.map_apply hψ hB,← hpair,Measure.smul_apply,
    Measure.map_apply hψ hB]
  exact h _
theorem array_first (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u) (hM : 0 < massKept μ u) (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2) (i : Fin N) :
    ENNReal.ofReal (massKept μ u) •
      (arrayLaw hq N (experiment e μ u f)).map (fun x => x i) ≤ densMeas μ := by
  rw [array_symm e]
  apply Measure.le_iff.mpr
  intro B hB
  have hbi : MeasurableSet ((fun X : Config d N => X i) ⁻¹' B) := (show Measurable (fun X : Config d N => X i) from measurable_pi_apply i) hB
  rw [Measure.smul_apply, smul_eq_mul,Measure.map_apply (measurable_pi_apply i) hB,
    symmLaw_apply _ hbi]
  have hcard : (Fintype.card (Equiv.Perm (Fin N)):ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h (σ : Equiv.Perm (Fin N)) :
      ((experiment e μ u f).map (labelled hq e))
        ((fun Z => Z ∘ σ) ⁻¹' (fun X => X i) ⁻¹' B) ≤
        ENNReal.ofReal (massKept μ u)⁻¹ * densMeas μ B := by
    have hm : Measurable (labelled hq e) := labelled_measurable hq e
    have hm' : Measurable (fun ξ : DataSp d q n side => arrayMap hq ξ (e (σ i))) :=
      (measurable_pi_apply _).comp hm
    have hh := display_one e hS hb hu hM hf ht hmargin (σ i) B
    rw [Measure.map_apply hm' hB] at hh
    rw [Measure.map_apply hm (measurable_comp_perm σ hbi)]
    exact hh
  refine (mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum (fun σ _ => h σ)) _) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _),one_mul,
    ENNReal.ofReal_inv_of_pos hM,← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top,one_mul]

end KineticRiesz.Pro.Class
