module
public import KineticRiesz.Pro.ClassTrim
public import KineticRiesz.Impl.LaneE.CriterionHellinger
public import KineticRiesz.Impl.LaneE.X5aMoll

/-! Shifted and rotated vertex laws. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneE.X5a
open KineticRiesz.Impl.LaneE.Criterion ProbabilityTheory
attribute [local instance] phaseHaar configHaar
variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {u c : ℝ}

lemma preserving_bound {α : Type*} [MeasurableSpace α] {m : Measure α}
    {P : α → α} (hP : MeasurePreserving P m m) {f g : α → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, f x ≤ C * g (P x)) :
    (m.withDensity (fun x => ENNReal.ofReal (f x))).map P ≤
      ENNReal.ofReal C • m.withDensity (fun x => ENNReal.ofReal (g x)) := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply hP.measurable hB, withDensity_apply _ (hP.measurable hB),
    Measure.smul_apply,smul_eq_mul,withDensity_apply _ hB]
  have hmp := hP.restrict_preimage hB
  rw [← hmp.lintegral_comp hg.ennreal_ofReal,
    ← lintegral_const_mul _ (show Measurable (fun x => ENNReal.ofReal (g (P x))) from hg.ennreal_ofReal.comp hP.measurable)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x)

def twist (hq : 2*q ≤ d) (α : Fin k → Fin q → ℝ) (U Z : Config d k) :=
  fun i => phaseRotation q hq (α i) (Z i + U i)

theorem twist_preserving (hq : 2*q ≤ d) (α : Fin k → Fin q → ℝ) (U : Config d k) :
    MeasurePreserving (twist hq α U) volume volume := by
  let : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  exact volume_preserving_pi (f := fun i z => rotME q hq (α i) (z + U i)) (fun i =>
    (measurePreserving_rotME q hq (α i)).comp (measurePreserving_add_right volume (U i)))

lemma prod_select (r : Phase d → ℝ) (hr : IsProbDensity r) (g : Fin k → Fin n)
    (hg : Function.Injective g) :
    (prodLaw r n).map (fun Z i => Z (g i)) = prodLaw r k := by
  have := restore_densMeas_isProb hr
  have h := (restore_iIndep_pi (densMeas r) n).precomp hg
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)] at h
  rw [prodLaw, prodLaw,h]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin n => densMeas r) _).map_eq

lemma twist_trim (hb : BumpWith q hq c h μ) (hu : 0 < u) (hM : 0 < massKept μ u)
    (α : Fin q → ℝ) (z U : Phase d) (hU : |μ z - μ (z + U)| ≤ u/2) :
    trimmed μ u z ≤ (massKept μ u)⁻¹ * μ (phaseRotation q hq α (z + U)) ∧
    (trimmed μ u z ≠ 0 → u/2 ≤ μ (phaseRotation q hq α (z + U))) := by
  rw [bump_invariant hb]
  have h1 := (abs_le.mp hU).2
  have h2 := (trimmed_spec hb hu hM).2.2.2.1 z
  refine ⟨?_,fun hz => by linarith [h2 hz]⟩
  by_cases hz : trimmed μ u z = 0
  · rw [hz]; exact mul_nonneg (inv_pos.mpr hM).le (bump_nonneg hb _)
  rw [le_inv_mul_iff₀ hM,trimmed,mul_div_cancel₀ _ hM.ne']
  exact (shave_on hu (h2 hz)).2.trans (by linarith)

lemma twist_good (hb : BumpWith q hq c h μ) (hu : 0 < u) (hM : 0 < massKept μ u)
    (α : Fin k → Fin q → ℝ) (U : Config d k) (hU : ∀ i z, |μ z - μ (z + U i)| ≤ u/2) :
    (prodLaw (trimmed μ u) k).map (twist hq α U) ≤
      (ENNReal.ofReal (massKept μ u)⁻¹)^k • prodLaw μ k := by
  have ht := (trimmed_spec hb hu hM).1
  have hp : IsProbDensity μ := ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  rw [prodLaw_eq_withDensity ht,prodLaw_eq_withDensity hp,← ENNReal.ofReal_pow (inv_pos.mpr hM).le]
  have hm : Measurable (prodDensity (N := k) μ) :=
    Finset.measurable_prod _ (fun i _ => (bump_contDiff hb (n := 0)).continuous.measurable.comp
      (measurable_pi_apply i))
  apply preserving_bound (twist_preserving hq α U) hm (by positivity)
  intro Z
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => ht.1 (Z i))
    (fun i _ => (twist_trim hb hu hM (α i) (Z i) (U i) (hU i _)).1)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

end KineticRiesz.Pro.Class
