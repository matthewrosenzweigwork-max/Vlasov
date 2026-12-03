import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.Characteristics
import TerminalFieldCoulomb.Glassey.Classical.FlowDeriv

/-!
# The prescribed flow, pathwise (graph nodes `pres_flow_volume`, `pres_first_variation`)

Manuscript the corresponding source passage, the corresponding source passage, the corresponding source passage. The prescribed process
`dY = U dr`, `dU = E(r, Y) dr + √(2ν) dW`, `(Y_s, U_s) = (y, v)`, has additive noise. For a fixed
noise path `w` (in the source `w = √(2ν) W`), subtracting the noise increment `w r - w s` from `U`
gives the random ODE `Y' = V + (w r - w s)`, `V' = E(r, Y)`, whose phase field `shiftField E w s`
is (for an `IsLipSpaceField` `E`) globally Lipschitz and (for a `C¹` field `E`) divergence free.
The prescribed process is `presFlow E w s z t = (Y_t, V_t + (w t - w s))`.

* `presFlow_integral`, `eq_presFlow_of_integral`: `presFlow` is the unique continuous solution of
  the prescribed equation in integral form (pathwise strong solution).
* `pres_flow_volume` (the corresponding source passage): `z ↦ presFlow E w s z t` preserves Lebesgue measure on `ℝ⁶`
  (Liouville for the divergence-free random ODE, reviewed `IsC1Field.measurePreserving_flow`,
  composed with the terminal velocity translation), and the velocity displacement is at most
  `|t - s| ‖E‖_∞ + |w t - w s|`.
* `pres_first_variation` (the corresponding source passage): with `A_r = D_v Y_r`, `D_r = D_v U_r` (the variational
  equation `A' = D`, `D' = DE(r, Y_r) A`, `A_s = 0`, `D_s = I`), `‖D_t‖ ≤ exp((1 + B)(t - s))` and
  `‖A_t‖ ≤ (t - s) exp((1 + B)(t - s))` whenever `‖DE‖ ≤ B`.

The field `E` is arbitrary here; the source applies the statements to the VP field (time-clamped
outside `[0, T]`) and to its spatial mollifications `E_j` ("The bounds are unchanged for spatial
mollifications of the prescribed field").
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} {w : ℝ → Space}

theorem phase_ext' {a b : Phase} (h1 : a.pos = b.pos) (h2 : a.vel = b.vel) : a = b :=
  calc a = phase a.pos a.vel := rfl
    _ = phase b.pos b.vel := by rw [h1, h2]
    _ = b := rfl

theorem add_pos'' (a b : Phase) : (a + b).pos = a.pos + b.pos := rfl

theorem add_vel'' (a b : Phase) : (a + b).vel = a.vel + b.vel := rfl

/-- The noise-shifted characteristic field `(y, v) ↦ (v + (w r - w s), E(r, y))`. -/
noncomputable def shiftField (E : ℝ → Space → Space) (w : ℝ → Space) (s : ℝ) :
    ℝ → Phase → Phase :=
  fun r z => phase (z.vel + (w r - w s)) (E r z.pos)

theorem shiftField_eq (s r : ℝ) (z : Phase) :
    shiftField E w s r z = charField E r z + phase (w r - w s) 0 := by
  simp only [shiftField, charField, phase_add_phase, add_zero]

theorem isLipField_shiftField (hE : IsLipSpaceField E) (hw : Continuous w) (s : ℝ) :
    IsLipField (shiftField E w s) := by
  have hc := hE.isLipField
  refine ⟨?_, fun T => ?_⟩
  · have : uncurry (shiftField E w s) =
        fun p : ℝ × Phase => uncurry (charField E) p + phase (w p.1 - w s) 0 :=
      funext fun p => shiftField_eq s p.1 p.2
    rw [this]
    exact hc.continuous.add (phaseL.continuous.comp
      (((hw.comp continuous_fst).sub continuous_const).prodMk continuous_const))
  · obtain ⟨K, hK⟩ := hc.lipschitz T
    refine ⟨K, fun t ht => ?_⟩
    have : shiftField E w s t = fun z => charField E t z + phase (w t - w s) 0 :=
      funext (shiftField_eq s t)
    rw [this]
    simpa using (hK t ht).add (LipschitzWith.const (phase (w t - w s) 0))

theorem isC1Field_shiftField (hE : IsC1SpaceField E DE) (hw : Continuous w) (s : ℝ) :
    IsC1Field (shiftField E w s) (charDeriv DE) := by
  refine ⟨isLipField_shiftField hE.toIsLipSpaceField hw s, fun t z => ?_,
    hE.isC1Field.continuous_deriv⟩
  have : shiftField E w s t = fun z => charField E t z + phase (w t - w s) 0 :=
    funext (shiftField_eq s t)
  rw [this]
  exact (hE.isC1Field.hasFDerivAt t z).add_const _

open Classical in
/-- **The prescribed process, pathwise**: started at `z` at time `s`, driven by the field `E` and
the noise path `w` (in the source `w = √(2ν) W`). Junk value `z` unless `E` is a Lipschitz
space field and `w` is continuous (an event of full probability for Brownian `w`). -/
noncomputable def presFlow (E : ℝ → Space → Space) (w : ℝ → Space) (s : ℝ) (z : Phase)
    (t : ℝ) : Phase :=
  if h : IsLipSpaceField E ∧ Continuous w then
    (isLipField_shiftField h.1 h.2 s).flow s z t + phase 0 (w t - w s)
  else z

theorem presFlow_eq (hE : IsLipSpaceField E) (hw : Continuous w) (s : ℝ) (z : Phase) (t : ℝ) :
    presFlow E w s z t = (isLipField_shiftField hE hw s).flow s z t + phase 0 (w t - w s) := by
  rw [presFlow]
  split_ifs with h
  · rfl
  · exact absurd ⟨hE, hw⟩ h

theorem continuous_presFlow (hE : IsLipSpaceField E) (hw : Continuous w) (s : ℝ) (z : Phase) :
    Continuous (presFlow E w s z) := by
  have : presFlow E w s z = fun t => (isLipField_shiftField hE hw s).flow s z t +
      phase 0 (w t - w s) := funext (presFlow_eq hE hw s z)
  rw [this]
  exact ((isLipField_shiftField hE hw s).continuous_flow s z).add
    (phaseL.continuous.comp (continuous_const.prodMk (hw.sub continuous_const)))

theorem presFlow_self (hE : IsLipSpaceField E) (hw : Continuous w) (s : ℝ) (z : Phase) :
    presFlow E w s z s = z := by
  rw [presFlow_eq hE hw, IsLipField.flow_self, sub_self]
  exact add_zero z

/-- **The prescribed equation in integral form** (manuscript the corresponding source passage, pathwise):
`Y_t = y + ∫ₛᵗ U`, `U_t = v + ∫ₛᵗ E(r, Y_r) dr + (w t - w s)`. -/
theorem presFlow_integral (hE : IsLipSpaceField E) (hw : Continuous w) (s : ℝ) (z : Phase)
    (t : ℝ) :
    (presFlow E w s z t).pos = z.pos + ∫ r in s..t, (presFlow E w s z r).vel ∧
    (presFlow E w s z t).vel = z.vel + (∫ r in s..t, E r (presFlow E w s z r).pos) +
      (w t - w s) := by
  set hb := isLipField_shiftField hE hw s
  set ζ := hb.flow s z
  have hp : ∀ r, (presFlow E w s z r).pos = (ζ r).pos := fun r => by
    rw [presFlow_eq hE hw, add_pos'']; exact add_zero _
  have hv : ∀ r, (presFlow E w s z r).vel = (ζ r).vel + (w r - w s) := fun r => by
    rw [presFlow_eq hE hw, add_vel'']; rfl
  have hζ : ∀ r, HasDerivAt ζ (shiftField E w s r (ζ r)) r := hb.hasDerivAt_flow s z
  have hζc : Continuous ζ := hb.continuous_flow s z
  have hζ0 : ζ s = z := hb.flow_self s z
  have hX : ∀ r, HasDerivAt (fun r => (ζ r).pos) ((ζ r).vel + (w r - w s)) r := fun r =>
    posL.hasFDerivAt.comp_hasDerivAt r (hζ r)
  have hV : ∀ r, HasDerivAt (fun r => (ζ r).vel) (E r (ζ r).pos) r := fun r =>
    velL.hasFDerivAt.comp_hasDerivAt r (hζ r)
  have hc1 : Continuous fun r => (ζ r).vel + (w r - w s) :=
    (continuous_vel.comp hζc).add (hw.sub continuous_const)
  have hc2 : Continuous fun r => E r (ζ r).pos :=
    hE.continuous.comp (continuous_id.prodMk (continuous_pos.comp hζc))
  constructor
  · simp only [hp, hv]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hX r)
      (hc1.intervalIntegrable s t), hζ0]
    abel
  · simp only [hp, hv]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hV r)
      (hc2.intervalIntegrable s t), hζ0]
    abel

/-- **Uniqueness**: any continuous solution of the prescribed equation in integral form is
`presFlow`. -/
theorem eq_presFlow_of_integral (hE : IsLipSpaceField E) (hw : Continuous w) {s : ℝ} {z : Phase}
    {Z : ℝ → Phase} (hZ : Continuous Z)
    (hint : ∀ t, (Z t).pos = z.pos + (∫ r in s..t, (Z r).vel) ∧
      (Z t).vel = z.vel + (∫ r in s..t, E r (Z r).pos) + (w t - w s)) :
    Z = presFlow E w s z := by
  set hb := isLipField_shiftField hE hw s
  set ζ : ℝ → Phase := fun r => Z r - phase 0 (w r - w s) with hζdef
  have hcv : Continuous fun r => (Z r).vel := continuous_vel.comp hZ
  have hcE : Continuous fun r => E r (Z r).pos :=
    hE.continuous.comp (continuous_id.prodMk (continuous_pos.comp hZ))
  have hζ : ∀ r, HasDerivAt ζ (shiftField E w s r (ζ r)) r := by
    intro r
    have hX : HasDerivAt (fun r => (Z r).pos) (Z r).vel r := by
      have := (hcv.integral_hasStrictDerivAt s r).hasDerivAt.const_add z.pos
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => (hint t).1)
    have hV : HasDerivAt (fun r => (Z r).vel - (w r - w s)) (E r (Z r).pos) r := by
      have := (hcE.integral_hasStrictDerivAt s r).hasDerivAt.const_add z.vel
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [(hint t).2]; abel
    have h2 := (phaseL : (Space × Space) →L[ℝ] Phase).hasFDerivAt.comp_hasDerivAt r (hX.prodMk hV)
    have e : ∀ t, ζ t = (phaseL : (Space × Space) →L[ℝ] Phase) ((Z t).pos, (Z t).vel - (w t - w s)) :=
      fun t => phase_ext' (by rw [hζdef, pos_sub]; exact sub_zero _) (by rw [hζdef, vel_sub]; rfl)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall e)).congr_deriv ?_
    refine phase_ext' ?_ ?_
    · show (Z r).vel = (ζ r).vel + (w r - w s)
      rw [hζdef, vel_sub]; exact (sub_add_cancel _ _).symm
    · show E r (Z r).pos = E r (ζ r).pos
      rw [hζdef, pos_sub]; exact congrArg _ (sub_zero _).symm
  have h0 : ζ s = z := by
    simp only [hζdef, sub_self]
    refine phase_ext' ?_ ?_
    · rw [pos_sub, (hint s).1, intervalIntegral.integral_same, add_zero]; exact sub_zero _
    · rw [vel_sub, (hint s).2, intervalIntegral.integral_same, add_zero, sub_self, add_zero]
      exact sub_zero _
  have hflow := hb.eq_flow_of_hasDerivAt hζ h0
  funext t
  rw [presFlow_eq hE hw, ← hflow]
  simp only [hζdef, sub_add_cancel]

/-! ### `pres_flow_volume` -/

/-- **Volume preservation** (supporting estimate `pres_flow_volume`, the corresponding source passage): for a `C¹` field, the
prescribed phase flow `z ↦ (Y_t, U_t)` preserves Lebesgue measure on `ℝ⁶`. -/
theorem measurePreserving_presFlow (hE : IsC1SpaceField E DE) (hw : Continuous w) (s t : ℝ) :
    MeasurePreserving (fun z => presFlow E w s z t) volume volume := by
  have hC := isC1Field_shiftField hE hw s
  have h1 := hC.measurePreserving_flow (trace_charDeriv DE) volume s t
  have h2 := measurePreserving_add_right (volume : Measure Phase) (phase 0 (w t - w s))
  have h3 := h2.comp h1
  have e : (fun z => presFlow E w s z t) =
      (fun z => z + phase 0 (w t - w s)) ∘ fun z => hC.lip.flow s z t :=
    funext fun z => presFlow_eq hE.toIsLipSpaceField hw s z t
  rw [e]; exact h3

/-- The inverse of the prescribed flow map (backward integration of the random ODE). -/
theorem presFlow_bijective (hE : IsLipSpaceField E) (hw : Continuous w) (s t : ℝ) :
    ∃ G : Phase → Phase, Continuous G ∧ (∀ z, G (presFlow E w s z t) = z) ∧
      ∀ z', presFlow E w s (G z') t = z' := by
  set hb := isLipField_shiftField hE hw s
  refine ⟨fun z' => hb.flow t (z' - phase 0 (w t - w s)) s,
    (hb.continuous_flow_apply t s).comp (continuous_id.sub continuous_const), fun z => ?_,
    fun z' => ?_⟩
  · simp only [presFlow_eq hE hw, add_sub_cancel_right, hb.flow_flow_self]
  · rw [presFlow_eq hE hw, hb.flow_flow, hb.flow_self, sub_add_cancel]

/-- **Velocity displacement** (the corresponding source passage): `|U_t - v| ≤ |t - s| ‖E‖_∞ + |w t - w s|`. -/
theorem norm_presFlow_vel_sub_le (hE : IsLipSpaceField E) (hw : Continuous w) {M : ℝ}
    (hM : ∀ r x, ‖E r x‖ ≤ M) (s : ℝ) (z : Phase) (t : ℝ) :
    ‖(presFlow E w s z t).vel - z.vel‖ ≤ |t - s| * M + ‖w t - w s‖ := by
  rw [(presFlow_integral hE hw s z t).2]
  have h1 : ‖∫ r in s..t, E r (presFlow E w s z r).pos‖ ≤ M * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hM r _
  calc ‖z.vel + (∫ r in s..t, E r (presFlow E w s z r).pos) + (w t - w s) - z.vel‖
      = ‖(∫ r in s..t, E r (presFlow E w s z r).pos) + (w t - w s)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ |t - s| * M + ‖w t - w s‖ := by rw [mul_comm]; gcongr

/-! ### `pres_first_variation` -/

/-- The velocity injection `v ↦ (0, v)`. -/
noncomputable def velIn : Space →L[ℝ] Phase :=
  (phaseL : (Space × Space) →L[ℝ] Phase).comp (ContinuousLinearMap.inr ℝ Space Space)

@[simp] theorem velIn_apply (v : Space) : velIn v = phase 0 v := rfl

theorem norm_velIn_le : ‖velIn‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [velIn_apply, one_mul]
    exact (norm_phase_le 0 v).trans (by simp)

theorem norm_velL_le : ‖velL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact norm_vel_le z

theorem charDeriv_apply (s : ℝ) (z w : Phase) :
    charDeriv DE s z w = phase w.vel (DE s z.pos w.pos) := rfl

theorem norm_charDeriv_le {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (s : ℝ) (z : Phase) :
    ‖charDeriv DE s z‖ ≤ 1 + B :=
  ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w => by
    rw [charDeriv_apply]
    refine (norm_phase_le _ _).trans ?_
    have h1 := norm_vel_le w
    have h2 : ‖DE s z.pos w.pos‖ ≤ B * ‖w‖ :=
      ((DE s z.pos).le_opNorm _).trans
        (mul_le_mul (hDE _ _) (norm_pos_le w) (norm_nonneg _) hB)
    linarith

theorem posL_comp_charDeriv (s : ℝ) (z : Phase) : posL.comp (charDeriv DE s z) = velL := by
  ext w; rfl

/-- **First variation** (supporting estimate `pres_first_variation`, the corresponding source passage). For a `C¹` field with
`‖DE‖ ≤ B` and `s ≤ t`, the prescribed flow map is differentiable in the initial point, and its
velocity-direction derivatives `D_t = D_v U_t`, `A_t = D_v Y_t` satisfy
`‖D_t‖ ≤ exp((1 + B)(t - s))` and `‖A_t‖ ≤ (t - s) exp((1 + B)(t - s))`. -/
theorem pres_first_variation (hE : IsC1SpaceField E DE) (hw : Continuous w) {B : ℝ}
    (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) {s t : ℝ} (hst : s ≤ t) (z : Phase) :
    ∃ J : Phase →L[ℝ] Phase, HasFDerivAt (fun z => presFlow E w s z t) J z ∧
      ‖velL.comp (J.comp velIn)‖ ≤ Real.exp ((1 + B) * (t - s)) ∧
      ‖posL.comp (J.comp velIn)‖ ≤ (t - s) * Real.exp ((1 + B) * (t - s)) := by
  set hC := isC1Field_shiftField hE hw s
  set J := hC.jac s z
  refine ⟨J t, ?_, ?_⟩
  · have e : (fun z => presFlow E w s z t) = fun z => hC.lip.flow s z t + phase 0 (w t - w s) :=
      funext fun z => presFlow_eq hE.toIsLipSpaceField hw s z t
    rw [e]
    exact (hC.hasFDerivAt_flow s z t).add_const _
  -- Grönwall for the Jacobian
  have hJd : ∀ r, HasDerivAt J ((charDeriv DE r (hC.lip.flow s z r)).comp (J r)) r :=
    hC.hasDerivAt_jac s z
  have hJ : ∀ r ∈ Icc s t, ‖J r‖ ≤ Real.exp ((1 + B) * (r - s)) := by
    intro r hr
    have := norm_le_gronwallBound_Icc (γ := J)
      (γ' := fun r => (charDeriv DE r (hC.lip.flow s z r)).comp (J r)) (δ := 1) (K := 1 + B)
      (ε := 0) (⟨le_rfl, hst⟩ : s ∈ Icc s t) (fun r _ => (hJd r).hasDerivWithinAt)
      (by rw [show J s = ContinuousLinearMap.id ℝ Phase from hC.jac_self s z]
          exact ContinuousLinearMap.norm_id_le)
      (fun r _ => by
        rw [add_zero]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_charDeriv_le hB hDE _ _) (norm_nonneg _)))
      r hr
    rwa [gronwallBound_ε0, one_mul, abs_of_nonneg (by linarith [hr.1])] at this
  have hexp : ∀ r ∈ Icc s t, Real.exp ((1 + B) * (r - s)) ≤ Real.exp ((1 + B) * (t - s)) :=
    fun r hr => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by linarith))
  have hD : ∀ r ∈ Icc s t, ‖velL.comp ((J r).comp velIn)‖ ≤ Real.exp ((1 + B) * (t - s)) := by
    intro r hr
    calc ‖velL.comp ((J r).comp velIn)‖ ≤ ‖velL‖ * (‖J r‖ * ‖velIn‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (Real.exp ((1 + B) * (r - s)) * 1) := by
          gcongr
          · exact norm_velL_le
          · exact hJ r hr
          · exact norm_velIn_le
      _ ≤ Real.exp ((1 + B) * (t - s)) := by rw [one_mul, mul_one]; exact hexp r hr
  refine ⟨hD t ⟨hst, le_rfl⟩, ?_⟩
  -- `A' = D`, `A_s = 0`
  set Φ : (Phase →L[ℝ] Phase) →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.compL ℝ Space Phase Space posL).comp
      ((ContinuousLinearMap.compL ℝ Space Phase Phase).flip velIn) with hΦ
  have hΦapp : ∀ L : Phase →L[ℝ] Phase, Φ L = posL.comp (L.comp velIn) := fun L => rfl
  have hA : ∀ r, HasDerivAt (fun r => Φ (J r)) (velL.comp ((J r).comp velIn)) r := by
    intro r
    refine (Φ.hasFDerivAt.comp_hasDerivAt r (hJd r)).congr_deriv ?_
    rw [hΦapp, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
      posL_comp_charDeriv]
    rfl
  have hA0 : Φ (J s) = 0 := by
    rw [hΦapp, show J s = ContinuousLinearMap.id ℝ Phase from hC.jac_self s z]
    ext v; rfl
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => Φ (J r))
    (fun r _ => (hA r).hasDerivWithinAt) (fun r hr => hD r (Ico_subset_Icc_self hr)) t
    ⟨hst, le_rfl⟩
  rw [hA0, sub_zero, hΦapp] at this
  rw [mul_comm]; exact this

end TerminalFieldCoulomb.Prescribed
