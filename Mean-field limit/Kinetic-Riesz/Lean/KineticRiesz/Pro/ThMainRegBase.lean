module

public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Pro.ThMainHolder

/-!
# Residual marginal and product regularity

Use a lower semicontinuous representative in the general case and the
given function in the continuous case. A positive part is needed only
for the choice of a representative, not in the differentiability proof.
-/
set_option autoImplicit false
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.ThMain
open KineticRiesz.LaneF

theorem lsc_mul_nonneg {E : Type} [TopologicalSpace E] {f g : E → ℝ}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) :
    LowerSemicontinuous (fun z => f z * g z) := by
  intro z r hr
  change r < f z * g z at hr
  rcases lt_or_ge r 0 with h | h
  · exact Eventually.of_forall fun y => h.trans_le (mul_nonneg (hf0 y) (hg0 y))
  have hg' : 0 < g z := lt_of_le_of_ne (hg0 z)
    (fun he => by rw [← he, mul_zero] at hr; exact not_lt.mpr h hr)
  obtain ⟨b, hb, hb'⟩ := exists_between ((div_lt_iff₀ hg').mpr hr)
  have hb0 := (div_nonneg h hg'.le).trans_lt hb
  have hr' := (div_lt_iff₀ hg').mp hb
  filter_upwards [hf z b hb', hg z (r / b) ((div_lt_iff₀' hb0).mpr hr')] with y hy hy'
  exact ((div_lt_iff₀' hb0).mp hy').trans_le (mul_le_mul_of_nonneg_right hy.le (hg0 y))

variable {d q N : ℕ} {hq : 2 * q ≤ d} {s a : ℝ} {f₀ μ w : Phase d → ℝ}

theorem residual_density (hf : IsRotationAdmissible s q hq f₀) (hμ : IsProbDensity μ)
    (hμs : Continuous μ) (ha : 0 < a) (ha1 : a < 1)
    (hle : ∀ᵐ z ∂volume, a * μ z ≤ f₀ z) :
    ∃ w : Phase d → ℝ, IsProbDensity w ∧ LowerSemicontinuous w ∧
      (∀ᵐ z ∂volume, a * μ z + (1-a) * w z = f₀ z) ∧
      (Continuous f₀ → w = fun z => (f₀ z - a * μ z) / (1-a)) ∧
      (HasCompactSupport f₀ → HasCompactSupport w) := by
  have ha' := sub_pos.mpr ha1
  obtain ⟨g, hg, hgf, hgcont⟩ : ∃ g, LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧
      (Continuous f₀ → g = f₀) := by
    by_cases h : Continuous f₀
    · exact ⟨f₀, h.lowerSemicontinuous, EventuallyEq.rfl, fun _ => rfl⟩
    obtain ⟨g, hg, hgf, -⟩ := hf.2.2
    exact ⟨g, hg, hgf, fun hc => (h hc).elim⟩
  let w := fun z => max 0 (g z - a * μ z) * (1-a)⁻¹
  have hw0 : ∀ z, 0 ≤ w z := fun z =>
    mul_nonneg (le_max_left _ _) (inv_nonneg.mpr ha'.le)
  have hw : LowerSemicontinuous w := by
    have hg' : LowerSemicontinuous (fun z => g z - a * μ z) := by
      simp only [sub_eq_add_neg]
      exact hg.add ((continuous_const.mul hμs).neg.lowerSemicontinuous)
    exact lsc_mul_nonneg (continuous_const.lowerSemicontinuous.sup hg')
      continuous_const.lowerSemicontinuous (fun _ => le_max_left _ _) (fun _ => inv_nonneg.mpr ha'.le)
  have hwae : w =ᵐ[volume] (fun z => (f₀ z - a * μ z) / (1-a)) := by
    filter_upwards [hle, hgf] with z hz hg'
    simp only [w, hg', max_eq_right (sub_nonneg.mpr hz), div_eq_mul_inv]
  have hi := hf.1.2.1.sub (hμ.2.1.const_mul a)
  have hwint : Integrable w := (hi.div_const _).congr hwae.symm
  have hw1 : ∫ z, w z = 1 := by
    rw [integral_congr_ae hwae, integral_div, integral_sub hf.1.2.1 (hμ.2.1.const_mul a),
      integral_const_mul, hf.1.2.2, hμ.2.2, mul_one, div_self ha'.ne']
  have hmix : ∀ᵐ z ∂volume, a * μ z + (1-a) * w z = f₀ z := by
    filter_upwards [hwae] with z hz
    rw [hz, mul_div_cancel₀ _ ha'.ne']
    ring
  refine ⟨w, ⟨hw0, hwint, hw1⟩, hw, hmix, ?_, ?_⟩
  · intro hc
    have hwc : Continuous w := by
      unfold w
      rw [hgcont hc]
      fun_prop
    exact (hwc.ae_eq_iff_eq (μ := volume)
      ((hc.sub (continuous_const.mul hμs)).div_const _)).mp hwae
  · intro hcomp
    refine HasCompactSupport.intro (show IsCompact (tsupport f₀) from hcomp) ?_
    intro z hz
    by_contra h
    have hp : 0 < w z := lt_of_le_of_ne (hw0 z) (Ne.symm h)
    have hu : IsOpen {y | 0 < w y} := hw.isOpen_preimage 0
    have ho := hu.inter (isClosed_tsupport f₀).isOpen_compl
    have hn := ho.measure_pos volume ⟨z, hp, hz⟩
    apply hn.ne'
    apply measure_mono_null _ (ae_iff.mp hmix)
    intro y hy he
    have hy0 : 0 < w y := hy.1
    have hf0 : f₀ y = 0 := image_eq_zero_of_notMem_tsupport hy.2
    have : 0 < a * μ y + (1-a) * w y :=
      add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hμ.1 y)) (mul_pos ha' hy0)
    exact (this.trans_eq (he.trans hf0)).false

theorem product_lsc (hw : LowerSemicontinuous w) (hw0 : ∀ z, 0 ≤ w z) (S : Finset (Fin N)) :
    LowerSemicontinuous (fun Z : Config d N => ∏ i ∈ S, w (Z i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const.lowerSemicontinuous
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact lsc_mul_nonneg (hw.comp (continuous_apply a)) ih (fun _ => hw0 _)
      (fun _ => Finset.prod_nonneg fun _ _ => hw0 _)

theorem product_support (hw : HasCompactSupport w) :
    HasCompactSupport (fun Z : Config d N => ∏ i, w (Z i)) := by
  refine HasCompactSupport.intro
    (isCompact_univ_pi (fun _ : Fin N => (show IsCompact (tsupport w) from hw))) ?_
  intro Z hZ
  by_contra h
  apply hZ
  intro i _
  exact subset_tsupport w (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _))

end KineticRiesz.Pro.ThMain
