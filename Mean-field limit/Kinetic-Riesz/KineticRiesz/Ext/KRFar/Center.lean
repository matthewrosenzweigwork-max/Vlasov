module
public import KineticRiesz.Ext.KRTight.OnePair
public import KineticRiesz.Ext.KRTight.CutFinite
public import KineticRiesz.Ext.KRTag.Impulse
public import KineticRiesz.Ext.KRTag.Observe
public import KineticRiesz.Ext.KRFluct.Transfer
public import KineticRiesz.Ext.KRFluct.Param
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Frozen.LaneE.IsPhaseCutoff

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged.FarField
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k m N : ℕ} {T : ℝ≥0} {K A : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {ψ : Phase d → ℝ} {R C : ℝ}

def row (B : Phase d → Phase d → Pos d) (ρ : Phase d → ℝ) (x y : Phase d) :=
  B x y - ∫ z, B x z ∂densMeas ρ

def avg (B : Phase d → Phase d → Pos d) (ρ : Phase d → ℝ)
    (i : Fin N) (Z : Config d N) :=
  (Real.sqrt N / (N-1:ℝ)) • ∑ j ∈ Finset.univ.erase i, row B ρ (Z i) (Z j)

theorem pair_mean {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    (hN : 2 ≤ N) (i : Fin N)
    {B : Phase d → Phase d → Pos d} (hb : Measurable (Function.uncurry B))
    (hbd : ∀ x y, ‖B x y‖ ≤ C)
    {W : Phase d → ℝ} (hw : Measurable W) (h : ∀ x y, ‖B x y‖ ≤ ‖W y‖) :
    ∫⁻ Z, ‖avg B ρ i Z‖ₑ ∂prodLaw ρ N ≤ 4 * eLpNorm W 2 (densMeas ρ) := by
  let μ := densMeas ρ
  have : IsProbabilityMeasure μ := densMeas_isProbabilityMeasure' hρ
  have : IsProbabilityMeasure (prodLaw ρ N) := prodLaw_isProbabilityMeasure' hρ N
  let g (x) := ∫ y, B x y ∂μ
  have hm : Measurable g := hb.stronglyMeasurable.integral_prod_right.measurable
  have hm' : Measurable (Function.uncurry (row B ρ)) := hb.sub (hm.comp measurable_fst)
  have hr (x) : Measurable (B x) := hb.comp measurable_prodMk_left
  have hrow (x) : ∫ y, row B ρ x y ∂μ = 0 := by
    have hi : Integrable (B x) μ :=
      Integrable.of_bound (hr x).aestronglyMeasurable C (ae_of_all _ (hbd x))
    unfold row
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hmp : Measurable (avg B ρ i) := by
    unfold avg
    have hs (j : Fin N) : Measurable (fun Z : Config d N => row B ρ (Z i) (Z j)) := by
      have hz : Measurable (fun Z : Config d N => (Z i, Z j)) := by fun_prop
      exact hm'.comp hz
    exact (Finset.measurable_sum (Finset.univ.erase i) fun j _ => hs j).const_smul (Real.sqrt N / (N-1:ℝ))
  have h1 := onePair_l2 hρ N hN i (row B ρ) hm'.aestronglyMeasurable (ae_of_all _ hrow)
  rw [← eLpNorm_one_eq_lintegral_enorm hmp.aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (h1.trans ?_)
  let A := eLpNorm W 2 μ
  have hw1 : eLpNorm (Function.uncurry B) 2 (μ.prod μ) ≤ A := by
    refine (eLpNorm_mono (g := W ∘ Prod.snd) hb.aestronglyMeasurable
      (fun z => h z.1 z.2)).trans_eq ?_
    exact eLpNorm_comp_measurePreserving hw.aestronglyMeasurable measurePreserving_snd
  have hg (x) : ‖g x‖ₑ ≤ A := by
    refine (enorm_integral_le_lintegral_enorm (μ := μ) (B x)).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm (hr x).aestronglyMeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans
      (eLpNorm_mono (hr x).aestronglyMeasurable (h x))
  have hw2 : eLpNorm (g ∘ Prod.fst) 2 (μ.prod μ) ≤ A := by
    simpa using eLpNorm_le_of_ae_enorm_bound (p := 2) (μ := μ.prod μ)
      (hm.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => hg z.1)
  have h2 := (eLpNorm_sub_le (μ := μ.prod μ) (f := Function.uncurry B)
    (g := g ∘ Prod.fst) one_le_two).trans (add_le_add hw1 hw2)
  exact (mul_le_mul_right h2 (2:ℝ≥0∞)).trans_eq (by
    change 2 * (A + A) = 4 * A
    rw [← two_mul, ← mul_assoc]; norm_num)

theorem avg_meas (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {B : Phase d → Phase d → Pos d} (hb : Measurable (Function.uncurry B)) (i : Fin N) :
    Measurable fun p : ℝ × Config d N => avg B (f (clampT T p.1)) i p.2 := by
  have hz : Measurable (fun p : (ℝ × Config d N) × Phase d => (p.1.2 i,p.2)) := by fun_prop
  have hi : Measurable (fun p : ℝ × Config d N => ∫ z, B (p.2 i) z ∂densMeas (f (clampT T p.1))) :=
    meas_int hsol measurable_fst (F := fun p : ℝ × Config d N => B (p.2 i)) (hb.comp hz)
  have hs (j : Fin N) : Measurable (fun p : ℝ × Config d N =>
      row B (f (clampT T p.1)) (p.2 i) (p.2 j)) := by
    have hj : Measurable (fun p : ℝ × Config d N => (p.2 i,p.2 j)) := by fun_prop
    exact (hb.comp hj).sub hi
  exact (Finset.measurable_sum (Finset.univ.erase i) fun j _ => hs j).const_smul (Real.sqrt N / (N-1:ℝ))

#print axioms pair_mean
#print axioms avg_meas
end KineticRiesz.Pro.Tagged.FarField

