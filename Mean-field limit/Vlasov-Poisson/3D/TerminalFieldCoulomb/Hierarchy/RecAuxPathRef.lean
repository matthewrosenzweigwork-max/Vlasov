import Mathlib
import HRS.Stochastic.BDG
import TerminalFieldCoulomb.Hierarchy.RecAuxPathCalc
import TerminalFieldCoulomb.Comparison.Instances

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential

/-!
# Reference characteristics and measurability for `rec_aux_path` (the corresponding source passage)

* `measurable_auxDrift`: the drift of `eq:aux` (the corresponding source passage) is jointly Borel in `(s, y)` (input to the
  progressive measurability of `s ↦ b(s, Y_s)`, hence to joint `(s, ω)` measurability and Fubini).
* `recRefPath`, `recRefDrift`: the deterministic Vlasov characteristics `Z_j^0` from the same
  initial positions and velocities (the corresponding source passage), as the flow of `(x, v) ↦ (v, E(s, x))`, for all labels.
  `recRefPath_eq_integral` (integral form), `norm_flow_vel_le` (bounded speed of `Z^0`, the corresponding source passage).
* `drift_quad_le`: the pointwise drift inequality of the corresponding source passage (Lipschitz `E`, `|c_i| ≤ 2b(T)`).
-/

namespace TerminalFieldCoulomb.Hierarchy

variable {N : ℕ}

theorem measurable_localPairForce {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a)
    (i : Fin N) : Measurable fun x : Cfg N => localPairForce ψ a N x i := by
  have hK := (Comparison.kernelLocal_hyp hψ ha).1
  unfold localPairForce
  have : Measurable fun x : Cfg N => ∑ j ∈ Finset.univ.erase i, kernelLocal ψ a (x i - x j) :=
    Finset.measurable_sum _ fun j _ => hK.comp (by fun_prop)
  exact this.const_smul ((N : ℝ)⁻¹)

theorem measurable_auxDrift {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ξ : ℝ → ℝ}
    (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b)
    {E : ℝ → Space → Space} (hE : Continuous (Function.uncurry E)) :
    Measurable fun p : ℝ × PS N => auxDrift ψ ξ a b E N p.1 p.2 := by
  have hS : Continuous (kernelSmooth ψ a) := (hψ.contDiff_kernelSmooth ha).continuous
  have hξc : Continuous ξ := hξ.smooth.continuous
  have hEm : Measurable fun q : ℝ × Space => E q.1 q.2 := hE.measurable
  refine Measurable.prodMk (measurable_snd.snd) (measurable_pi_iff.2 fun i => ?_)
  unfold auxForce
  refine ((measurable_localPairForce hψ ha i).comp measurable_snd.fst |>.add ?_).add ?_
  · exact hEm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst))
  · unfold clipTerm clip empSmoothField
    have h1 : Measurable fun p : ℝ × PS N =>
        (N : ℝ)⁻¹ • ∑ j, kernelSmooth ψ a (p.2.1 i - p.2.1 j) - E p.1 (p.2.1 i) := by
      refine Measurable.sub ?_ (hEm.comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd.fst)))
      exact (Continuous.measurable (by fun_prop))
    have h2 : Measurable fun p : ℝ × PS N => ξ (‖(N : ℝ)⁻¹ • ∑ j, kernelSmooth ψ a (p.2.1 i - p.2.1 j)
        - E p.1 (p.2.1 i)‖ ^ 2 / b p.1 ^ 2) :=
      hξc.measurable.comp ((h1.norm.pow_const 2).div ((hb.measurable.comp measurable_fst).pow_const 2))
    exact h2.smul h1

/-- The drift inequality behind the source's `dD_i ≤ [C_T D_i + C b(T)² + 6ν + C_T(1+|V_i|)|B_i|]ds`. -/
theorem drift_quad_le {dX dV B dE c V : Space} {LE bT Vm : ℝ} (hLE : 0 ≤ LE) (hVm : 0 ≤ Vm)
    (hdE : ‖dE‖ ≤ LE * ‖dX‖) (hc : ‖c‖ ≤ 2 * bT) (hdV : ‖dV‖ ≤ ‖V‖ + Vm) :
    2 * ⟪dX, dV⟫ + 2 * ⟪dV, B + dE + c⟫ ≤
      (2 + LE) * (‖dX‖ ^ 2 + ‖dV‖ ^ 2) + 4 * bT ^ 2 + 2 * (1 + Vm) * (1 + ‖V‖) * ‖B‖ := by
  have h1 : ⟪dX, dV⟫ ≤ ‖dX‖ * ‖dV‖ := real_inner_le_norm _ _
  have h2 : ⟪dV, B⟫ ≤ ‖dV‖ * ‖B‖ := real_inner_le_norm _ _
  have h3 : ⟪dV, dE⟫ ≤ ‖dV‖ * ‖dE‖ := real_inner_le_norm _ _
  have h4 : ⟪dV, c⟫ ≤ ‖dV‖ * ‖c‖ := real_inner_le_norm _ _
  rw [inner_add_right, inner_add_right]
  have nX := norm_nonneg dX; have nV := norm_nonneg dV; have nB := norm_nonneg B
  have nc := norm_nonneg c; have nVV := norm_nonneg V
  have e1 : ‖dV‖ * ‖dE‖ ≤ LE * (‖dV‖ * ‖dX‖) := by nlinarith
  have e2 : ‖dV‖ * ‖B‖ ≤ (1 + Vm) * (1 + ‖V‖) * ‖B‖ := by
    apply mul_le_mul_of_nonneg_right _ nB; nlinarith
  have e3 : 2 * (‖dV‖ * ‖c‖) ≤ ‖dV‖ ^ 2 + 4 * bT ^ 2 := by
    nlinarith [sq_nonneg (‖dV‖ - ‖c‖), sq_nonneg ‖c‖]
  have e4 : 2 * (‖dV‖ * ‖dX‖) ≤ ‖dX‖ ^ 2 + ‖dV‖ ^ 2 := by nlinarith [sq_nonneg (‖dV‖ - ‖dX‖)]
  nlinarith

section Ref

variable {E : ℝ → Space → Space}

/-- The deterministic Vlasov characteristics `Z_j^0(s)` from the initial state `y`, all labels at
once (flow of `(x, v) ↦ (v, E(s, x))` started at time `0`). -/
noncomputable def recRefPath (hE : IsLipSpaceField E) (s : ℝ) (y : PS N) : PS N :=
  (fun j => (hE.isLipField.flow 0 (phase (y.1 j) (y.2 j)) s).pos,
    fun j => (hE.isLipField.flow 0 (phase (y.1 j) (y.2 j)) s).vel)

/-- Its velocity field `(V_j^0, E(s, X_j^0))`. -/
noncomputable def recRefDrift (hE : IsLipSpaceField E) (s : ℝ) (y : PS N) : PS N :=
  (fun j => (hE.isLipField.flow 0 (phase (y.1 j) (y.2 j)) s).vel,
    fun j => E s (hE.isLipField.flow 0 (phase (y.1 j) (y.2 j)) s).pos)

theorem hasDerivAt_lipFlow_pos (hE : IsLipSpaceField E) (z : Phase) (s : ℝ) :
    HasDerivAt (fun s => (hE.isLipField.flow 0 z s).pos) (hE.isLipField.flow 0 z s).vel s := by
  have h := posL.hasFDerivAt.comp_hasDerivAt s (hE.isLipField.hasDerivAt_flow 0 z s)
  simp only [charField] at h
  exact h

theorem hasDerivAt_lipFlow_vel (hE : IsLipSpaceField E) (z : Phase) (s : ℝ) :
    HasDerivAt (fun s => (hE.isLipField.flow 0 z s).vel) (E s (hE.isLipField.flow 0 z s).pos) s := by
  have h := velL.hasFDerivAt.comp_hasDerivAt s (hE.isLipField.hasDerivAt_flow 0 z s)
  simp only [charField] at h
  exact h

theorem hasDerivAt_recRefPath (hE : IsLipSpaceField E) (y : PS N) (s : ℝ) :
    HasDerivAt (fun s => recRefPath hE s y) (recRefDrift hE s y) s :=
  (hasDerivAt_pi.2 fun _ => hasDerivAt_lipFlow_pos hE _ s).prodMk
    (hasDerivAt_pi.2 fun _ => hasDerivAt_lipFlow_vel hE _ s)

theorem recRefPath_zero (hE : IsLipSpaceField E) (y : PS N) : recRefPath hE 0 y = y := by
  simp [recRefPath, IsLipField.flow_self]

theorem continuous_recRefPath (hE : IsLipSpaceField E) :
    Continuous fun p : ℝ × PS N => recRefPath hE p.1 p.2 := by
  have hf := hE.isLipField.continuous_flow_uncurry 0
  have hz : ∀ j, Continuous fun p : ℝ × PS N =>
      hE.isLipField.flow 0 (phase (p.2.1 j) (p.2.2 j)) p.1 := fun j =>
    hf.comp ((phaseL.continuous.comp (by fun_prop : Continuous fun p : ℝ × PS N =>
      (p.2.1 j, p.2.2 j))).prodMk continuous_fst)
  exact (continuous_pi fun j => continuous_pos.comp (hz j)).prodMk
    (continuous_pi fun j => continuous_vel.comp (hz j))

theorem continuous_recRefDrift (hE : IsLipSpaceField E) :
    Continuous fun p : ℝ × PS N => recRefDrift hE p.1 p.2 := by
  have hf := hE.isLipField.continuous_flow_uncurry 0
  have hz : ∀ j, Continuous fun p : ℝ × PS N =>
      hE.isLipField.flow 0 (phase (p.2.1 j) (p.2.2 j)) p.1 := fun j =>
    hf.comp ((phaseL.continuous.comp (by fun_prop : Continuous fun p : ℝ × PS N =>
      (p.2.1 j, p.2.2 j))).prodMk continuous_fst)
  exact (continuous_pi fun j => continuous_vel.comp (hz j)).prodMk
    (continuous_pi fun j => hE.continuous.comp (continuous_fst.prodMk (continuous_pos.comp (hz j))))

theorem recRefPath_eq_integral (hE : IsLipSpaceField E) (y : PS N) {t : ℝ} (ht : 0 ≤ t) :
    recRefPath hE t y = y + ∫ s in Icc 0 t, recRefDrift hE s y := by
  have hc : Continuous fun s => recRefDrift hE s y :=
    (continuous_recRefDrift hE).comp (continuous_id.prodMk continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_recRefPath hE y s) (hc.intervalIntegrable 0 t)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht, h, recRefPath_zero]
  abel

theorem norm_flow_vel_le (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    (z : Phase) {s : ℝ} (hs : 0 ≤ s) :
    ‖(hE.isLipField.flow 0 z s).vel‖ ≤ ‖z.vel‖ + ME * s := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (f := fun s => (hE.isLipField.flow 0 z s).vel)
    (fun r _ => (hasDerivAt_lipFlow_vel hE z r).hasDerivWithinAt) (fun r _ => hEM _ _) s
    ⟨hs, le_rfl⟩
  simp only [IsLipField.flow_self, sub_zero] at h
  have := norm_le_insert' (hE.isLipField.flow 0 z s).vel z.vel
  linarith

end Ref

end TerminalFieldCoulomb.Hierarchy
