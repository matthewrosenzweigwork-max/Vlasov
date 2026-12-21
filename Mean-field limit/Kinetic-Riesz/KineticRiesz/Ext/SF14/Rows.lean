module
public import KineticRiesz.Ext.SF14.Window
public import KineticRiesz.Impl.LaneC.LemPairRow8
public import KineticRiesz.Frozen.Shared.densMeas

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF
open KineticRiesz.Fluct KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.PairFlow
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {t : Icc (0:ℝ) T} {L : ℝ≥0} {h r : ℝ}

def rowC (d : ℕ) (A : ℝ≥0) (Cw Me M1 : ℝ) : ℝ :=
  12 * Cw * ((A : ℝ) * 4) ^ (d + d) * 2 ^ d *
    (volume (ball (0 : Pos d) 1)).toReal *
      (Me * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-1 : ℝ))).toReal + M1)

theorem rowScale {M A s α : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hh : 0 < h)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hα : 1+s ≤ α) :
    ENNReal.ofReal (M * r ^ (-(1+s))) *
      ENNReal.ofReal (A * r ^ (d+1) * h) ^ ((1:ℝ)/2) ≤
    ENNReal.ofReal ((M * Real.sqrt A) * (r ^ (((d:ℝ)+1)/2-α) * Real.sqrt h)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),Real.mul_rpow (by positivity) hh.le,
    Real.mul_rpow ha (by positivity),← Real.rpow_natCast_mul hr.le,
    Nat.cast_add,Nat.cast_one,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hr1
      (by linarith : ((d:ℝ)+1)/2-α ≤ -(1+s)+((d:ℝ)+1)*(1/2)))
      (by positivity)) (by positivity))
  rw [Real.rpow_add hr]
  ring

theorem row_estimate (hd : 2 ≤ d) {M s α : ℝ} (hm : 0 ≤ M) (hα : 1+s ≤ α)
    (Cw Me M1 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Pd r h : ℝ} {t : Icc (0:ℝ) T},
    Window K χ f Z L t h → Control K f Z L Cw Me M1 Pd t →
    IsProbabilityMeasure (densMeas (f t)) → 0 < r → r ≤ 1 →
    ∀ F : Phase d → Phase d → Pos d, Measurable (Function.uncurry F) →
    (∀ z, ‖F z.1 z.2‖ₑ ≤ ENNReal.ofReal (M * r^(-(1+s))) * occ Z t h r z) →
    ∀ z, eLpNorm (F z) 2 (densMeas (f t)) + eLpNorm (fun z' => F z' z) 2 (densMeas (f t)) ≤
      ENNReal.ofReal (C * (r ^ (((d:ℝ)+1)/2-α) * Real.sqrt h)) := by
  obtain ⟨A,hA⟩ := pair_L2_generic hd
  let B := rowC d A Cw Me M1
  refine ⟨2 * (M * Real.sqrt B),by positivity,?_⟩
  intro Pd r h t W ctl hprob hr hr1 F hF hpt z
  have hB : 0 ≤ B := by
    have := ctl.me
    have := ctl.m1
    have := ctl.cw
    unfold B rowC
    positivity
  have hocc : occBnd d r h Cw Me M1 A ≤ ENNReal.ofReal (B * r ^ (d+1) * h) :=
    occBnd_le hd A hr.le W.pos.le ctl.cw ctl.me ctl.m1
  let D := M * r^(-(1+s))
  have hs : ENNReal.ofReal D * occBnd d r h Cw Me M1 A ^ ((1:ℝ)/2) ≤
      ENNReal.ofReal ((M * Real.sqrt B) * (r ^ (((d:ℝ)+1)/2-α) * Real.sqrt h)) :=
    (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hocc (by norm_num : (0:ℝ) ≤ 1/2))
      (bot_le : 0 ≤ ENNReal.ofReal D)).trans (rowScale hr hr1 W.pos hm hB hα)
  obtain ⟨wt,m,hwt,hg,hmeas,hmi,hmM,hm1,henv,hdom⟩ := ctl.env
  have hp : IsProbabilityMeasure (volume.withDensity fun z => ENNReal.ofReal (f t z)) := hprob
  have hdr := fun (u : ℝ) (hu : u ∈ Icc (start t h) (t:ℝ)) =>
    ctl.drift u ⟨(le_max_right _ _).trans hu.1,hu.2⟩
  let G := fun u zz => ENNReal.ofReal D * ind Z t r u zz
  have h2 := hA W.cut W.path W.force (zero_lip W.cut K) (le_refl 2) W.pos
    (start_le t W.pos) (width t h) W.small hr (G := G) (M := D) (S := fun _ => 1)
    (fun _ _ _ => by simp [G,ind,rel]) hwt hg hmeas hmi hmM hm1 henv hdr ctl.cw hdom
    (by simpa using hdom) (C₂ := 1) (by simp)
    (fun z => ‖F z.1 z.2‖) hF.norm (fun z => by
      rw [enorm_norm, show G = fun u zz => ENNReal.ofReal D * ind Z t r u zz from rfl,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact hpt z)
  have h1 : eLpNorm (F z) 2 (densMeas (f t)) ≤
      ENNReal.ofReal D * occBnd d r h Cw Me M1 A ^ ((1:ℝ)/2) := by
    have hx : Measurable (F z) := hF.comp (f := fun z' => (z,z')) (measurable_const.prodMk measurable_id)
    rw [← eLpNorm_norm _ hx.aestronglyMeasurable]
    simpa only [densMeas,ENNReal.ofReal_one,mul_one] using h2.1 z
  have h1' : eLpNorm (fun z' => F z' z) 2 (densMeas (f t)) ≤
      ENNReal.ofReal D * occBnd d r h Cw Me M1 A ^ ((1:ℝ)/2) := by
    have hx : Measurable (fun z' => F z' z) := hF.comp (f := fun z' => (z',z)) (measurable_id.prodMk measurable_const)
    rw [← eLpNorm_norm _ hx.aestronglyMeasurable]
    exact h2.2.1 z
  refine (add_le_add (h1.trans hs) (h1'.trans hs)).trans_eq ?_
  have ht := W.pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

#print axioms rowScale
#print axioms row_estimate
end KineticRiesz.Pro.SF
