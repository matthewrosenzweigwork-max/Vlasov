module
public import KineticRiesz.Pro.MainCEndpoint
public import KineticRiesz.Pro.MainCUstatL1


set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

section
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
variable {V : E → E → ℝ}

theorem recenter_one (hV : StronglyMeasurable (Function.uncurry V)) :
    eLpNorm (Function.uncurry (recenter μ V)) 1 (μ.prod μ) ≤
      4 * eLpNorm (Function.uncurry V) 1 (μ.prod μ) := by
  let A := fun y => ∫ z, V z y ∂μ
  let B' := fun y => ∫ z, V y z ∂μ
  let M := fun _ : E × E => ∫ z, B' z ∂μ
  let Y := eLpNorm (Function.uncurry V) 1 (μ.prod μ)
  have hA : eLpNorm (A ∘ Prod.snd) 1 (μ.prod μ) ≤ Y := by
    rw [eLpNorm_comp_measurePreserving hV.integral_prod_left.aestronglyMeasurable measurePreserving_snd]
    unfold Y
    rw [eLpNorm_one_eq_lintegral_enorm hV.integral_prod_left.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm hV.aestronglyMeasurable,
      lintegral_prod_symm _ hV.measurable.enorm.aemeasurable]
    exact lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _
  have hB : eLpNorm B' 1 μ ≤ Y := by
    unfold Y
    rw [eLpNorm_one_eq_lintegral_enorm hV.integral_prod_right.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm hV.aestronglyMeasurable,
      lintegral_prod _ hV.measurable.enorm.aemeasurable]
    exact lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _
  have hB' : eLpNorm (B' ∘ Prod.fst) 1 (μ.prod μ) ≤ Y := by
    rw [eLpNorm_comp_measurePreserving hV.integral_prod_right.aestronglyMeasurable measurePreserving_fst]
    exact hB
  have hM : eLpNorm M 1 (μ.prod μ) ≤ Y := by
    refine le_trans ?_ hB
    unfold M
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
      eLpNorm_one_eq_lintegral_enorm hV.integral_prod_right.aestronglyMeasurable]
    exact enorm_integral_le_lintegral_enorm _
  change eLpNorm (Function.uncurry V - A ∘ Prod.snd - B' ∘ Prod.fst + M) 1 (μ.prod μ) ≤ _
  refine (eLpNorm_add_le le_rfl).trans
    ((add_le_add ((eLpNorm_sub_le le_rfl).trans
      (add_le_add ((eLpNorm_sub_le le_rfl).trans (add_le_add le_rfl hA)) hB')) hM).trans ?_)
  unfold Y
  exact le_of_eq (by ring)

theorem recenter_sub_bdd {W : E → E → ℝ} {B C : ℝ}
    (hV : StronglyMeasurable (Function.uncurry V)) (hB : ∀ z y, |V z y| ≤ B)
    (hW : StronglyMeasurable (Function.uncurry W)) (hC : ∀ z y, |W z y| ≤ C) :
    recenter μ (fun x y => V x y - W x y) = fun x y => recenter μ V x y - recenter μ W x y := by
  have hV1 (x : E) : Integrable (V x) μ :=
    integrable_of_sm_bound (hV.comp_measurable measurable_prodMk_left) B (hB x)
  have hV2 (y : E) : Integrable (fun x => V x y) μ :=
    integrable_of_sm_bound (hV.comp_measurable measurable_prodMk_right) B (fun x => hB x y)
  have hW1 (x : E) : Integrable (W x) μ :=
    integrable_of_sm_bound (hW.comp_measurable measurable_prodMk_left) C (hC x)
  have hW2 (y : E) : Integrable (fun x => W x y) μ :=
    integrable_of_sm_bound (hW.comp_measurable measurable_prodMk_right) C (fun x => hC x y)
  have hVr : Integrable (fun z => ∫ y, V z y ∂μ) μ :=
    integrable_of_sm_bound hV.integral_prod_right B (fun z => abs_integral_le_of_bound (hB z))
  have hWr : Integrable (fun z => ∫ y, W z y ∂μ) μ :=
    integrable_of_sm_bound hW.integral_prod_right C (fun z => abs_integral_le_of_bound (hC z))
  funext z y
  unfold recenter
  simp_rw [integral_sub (hV1 _) (hW1 _), integral_sub (hV2 _) (hW2 _), integral_sub hVr hWr]
  ring

end

theorem ustat_rec_one {μ : Measure (Phase d)} [IsProbabilityMeasure μ] (hN : 2 ≤ N)
    {V W : Phase d → Phase d → ℝ} {B C : ℝ}
    (hV : StronglyMeasurable (Function.uncurry V)) (hB : ∀ z y, |V z y| ≤ B)
    (hW : StronglyMeasurable (Function.uncurry W)) (hC : ∀ z y, |W z y| ≤ C) :
    eLpNorm (ustat (N := N) (recenter μ V) - ustat (recenter μ W))
      1 (Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ≥0∞) * (4 * ∫⁻ p, ‖V p.1 p.2 - W p.1 p.2‖ₑ ∂μ.prod μ) := by
  let D := fun z y => V z y - W z y
  have hD : StronglyMeasurable (Function.uncurry D) := hV.sub hW
  have hm : Measurable (Function.uncurry (recenter μ D)) := recenter_meas (μ := μ) hD.measurable
  rw [← ustat_sub, ← recenter_sub_bdd hV hB hW hC,
    eLpNorm_one_eq_lintegral_enorm (measurable_ustat (f := recenter μ D) hm).aestronglyMeasurable]
  refine (ustat_l1 hN μ (b := recenter μ D) hm).trans (mul_le_mul_right ?_ _)
  have h := recenter_one (μ := μ) hD
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hD.aestronglyMeasurable] at h
  exact h

#print axioms ustat_rec_one
end KineticRiesz.Pro.MainC
