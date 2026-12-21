module
public import KineticRiesz.Pro.MainCJScore
public import KineticRiesz.Pro.MainCMinkowski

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

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
variable {V : E → E → ℝ}

theorem const_mean {G : E → ℝ} (hG : StronglyMeasurable G) :
    eLpNorm (fun _ : E => ∫ x, G x ∂μ) 2 μ ≤ eLpNorm G 2 μ := by
  rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

theorem recenter_rows (hV : StronglyMeasurable (Function.uncurry V)) (x : E) :
    let Y := eLpNorm (Function.uncurry V) 2 (μ.prod μ)
    (eLpNorm (recenter μ V x) 2 μ ≤ 2 * eLpNorm (V x) 2 μ + 2 * Y) ∧
      (eLpNorm (fun y => recenter μ V y x) 2 μ ≤
        2 * eLpNorm (fun y => V y x) 2 μ + 2 * Y) := by
  intro Y
  let A := fun y => ∫ z, V z y ∂μ
  let B' := fun y => ∫ z, V y z ∂μ
  let M := fun _ : E => ∫ z, B' z ∂μ
  have hA : eLpNorm A 2 μ ≤ Y := eLpNorm_integral_left_le hV
  have hB : eLpNorm B' 2 μ ≤ Y := eLpNorm_integral_right_le hV
  have hM : eLpNorm M 2 μ ≤ Y := (const_mean hV.integral_prod_right).trans hB
  have hAx : eLpNorm (fun _ : E => A x) 2 μ ≤ eLpNorm (fun y => V y x) 2 μ :=
    const_mean (hV.comp_measurable measurable_prodMk_right)
  have hBx : eLpNorm (fun _ : E => B' x) 2 μ ≤ eLpNorm (V x) 2 μ :=
    const_mean (hV.comp_measurable measurable_prodMk_left)
  constructor
  · change eLpNorm (V x - A - (fun _ => B' x) + M) 2 μ ≤ _
    refine (eLpNorm_add_le (by norm_num)).trans
      ((add_le_add ((eLpNorm_sub_le (by norm_num)).trans
        (add_le_add ((eLpNorm_sub_le (by norm_num)).trans (add_le_add le_rfl hA)) hBx)) hM).trans ?_)
    exact le_of_eq (by ring)
  · change eLpNorm ((fun y => V y x) - (fun _ : E => A x) - B' + M) 2 μ ≤ _
    refine (eLpNorm_add_le (by norm_num)).trans
      ((add_le_add ((eLpNorm_sub_le (by norm_num)).trans
        (add_le_add ((eLpNorm_sub_le (by norm_num)).trans (add_le_add le_rfl hAx)) hB)) hM).trans ?_)
    exact le_of_eq (by ring)

theorem recenter_square (hV : StronglyMeasurable (Function.uncurry V)) :
    eLpNorm (Function.uncurry (recenter μ V)) 2 (μ.prod μ) ≤
      4 * eLpNorm (Function.uncurry V) 2 (μ.prod μ) := by
  let A := fun y => ∫ z, V z y ∂μ
  let B' := fun y => ∫ z, V y z ∂μ
  let M := fun _ : E × E => ∫ z, B' z ∂μ
  let Y := eLpNorm (Function.uncurry V) 2 (μ.prod μ)
  have hA : eLpNorm (A ∘ Prod.snd) 2 (μ.prod μ) ≤ Y := by
    rw [eLpNorm_comp_measurePreserving hV.integral_prod_left.aestronglyMeasurable measurePreserving_snd]
    exact eLpNorm_integral_left_le hV
  have hB : eLpNorm (B' ∘ Prod.fst) 2 (μ.prod μ) ≤ Y := by
    rw [eLpNorm_comp_measurePreserving hV.integral_prod_right.aestronglyMeasurable measurePreserving_fst]
    exact eLpNorm_integral_right_le hV
  have hM : eLpNorm M 2 (μ.prod μ) ≤ Y := by
    have h := (const_mean hV.integral_prod_right (μ := μ)).trans (eLpNorm_integral_right_le hV)
    unfold M
    simpa only [B',eLpNorm_const _ (by norm_num : (2:ℝ≥0∞) ≠ 0) (NeZero.ne _),measure_univ] using h
  change eLpNorm (Function.uncurry V - A ∘ Prod.snd - B' ∘ Prod.fst + M) 2 (μ.prod μ) ≤ _
  refine (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add ((eLpNorm_sub_le (by norm_num)).trans
      (add_le_add ((eLpNorm_sub_le (by norm_num)).trans (add_le_add le_rfl hA)) hB)) hM).trans ?_)
  unfold Y
  exact le_of_eq (by ring)

#print axioms recenter_rows
#print axioms recenter_square
end KineticRiesz.Pro.MainC
