module

public import KineticRiesz.Pro.ClassClipCost

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X Y : Ω → ℝ} {c d C D R r : ℝ}

/-- The two quantities on the right of eq:res, excluding its constant.
The estimates use the reference law, before restricting to a stopping event. -/
def Controlled (ν : Measure Ω) (X : Ω → ℝ) (c C r : ℝ) : Prop :=
  ∃ P E : Ω → ℝ, Measurable P ∧ Measurable E ∧ (∀ x, 0 ≤ P x ∧ 0 ≤ E x ∧ X x ≤ P x + E x) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (c * P x)) ∂ν) ≤ ENNReal.ofReal C ∧
    (∫⁻ x, ENNReal.ofReal (E x) ∂ν) ≤ ENNReal.ofReal (C * r)

theorem Controlled.mono (h : Controlled ν X c C r) (hxy : ∀ x, Y x ≤ X x)
    (hd : d ≤ c) (hD : C ≤ D) (hr : 0 ≤ r) : Controlled ν Y d D r := by
  obtain ⟨P,E,hP,hE,hx,h1,h2⟩ := h
  refine ⟨P,E,hP,hE,fun x => ⟨(hx x).1,(hx x).2.1,(hxy x).trans (hx x).2.2⟩,?_,
    h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD hr))⟩
  exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hd (hx x).1))).trans (h1.trans (ENNReal.ofReal_le_ofReal hD))

theorem Controlled.add (h : Controlled ν X c C r) (g : Controlled ν Y d D r)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r) :
    Controlled ν (fun x => X x + Y x) (min c d / 2) (C+D) r := by
  obtain ⟨P,E,hP,hE,hx,h1,h2⟩ := h
  obtain ⟨Q,F,hQ,hF,hy,h3,h4⟩ := g
  refine ⟨fun x => P x + Q x, fun x => E x + F x, hP.add hQ, hE.add hF, fun x =>
    ⟨add_nonneg (hx x).1 (hy x).1, add_nonneg (hx x).2.1 (hy x).2.1, by
      linarith [(hx x).2.2,(hy x).2.2]⟩,?_,?_⟩
  · have hpt (x) : ENNReal.ofReal (Real.exp (min c d / 2 * (P x + Q x))) ≤
        ENNReal.ofReal (Real.exp (c * P x)) + ENNReal.ofReal (Real.exp (d * Q x)) := by
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left c d) (hx x).1
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right c d) (hy x).1
      rcases le_total (c * P x) (d * Q x) with h|h
      · exact le_add_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
      · exact le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (show Measurable (fun x => ENNReal.ofReal (Real.exp (c*P x))) from (hP.const_mul c).exp.ennreal_ofReal), ENNReal.ofReal_add hC hD]
    exact add_le_add h1 h3
  · simp_rw [fun x => ENNReal.ofReal_add (hx x).2.1 (hy x).2.1]
    rw [lintegral_add_left hE.ennreal_ofReal, add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add h2 h4

theorem Controlled.small [IsProbabilityMeasure ν] (hm : Measurable X) (hn : ∀ x, 0 ≤ X x)
    (h : (∫⁻ x, ENNReal.ofReal (X x) ∂ν) ≤ ENNReal.ofReal (C*r)) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    Controlled ν X c (C+1) r := by
  refine ⟨fun _ => 0,X,measurable_const,hm, fun x => ⟨le_rfl, hn x, by simp⟩,
    ?_, h.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
  simp [ENNReal.ofReal_add hC zero_le_one]

theorem PairTail.controlled (h : PairTail ν X c C R) {B : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B) (hr : 0 < r) (hR : 1 ≤ R)
    (hex : Real.exp (-(2*c)*R) ≤ r^2) (hQ : eLpNorm X 2 ν ≤ ENNReal.ofReal B) :
    Controlled ν (fun x => |X x|) c (2*C + B^2) r := by
  let P := fun x => min |X x| R
  have hm : Measurable P := h.meas.abs.min measurable_const
  refine ⟨P,fun x => |X x| - P x, hm,h.meas.abs.sub hm,fun x =>
    ⟨le_min (abs_nonneg _) (by linarith), sub_nonneg.mpr (min_le_left _ _), by linarith⟩,?_,?_⟩
  · exact (h.clip_cost hc hC hR).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  · exact (h.clip_excess hr hB hC hR hex hQ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hr.le))

end KineticRiesz.Pro.Class
