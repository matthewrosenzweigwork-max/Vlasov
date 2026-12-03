import Mathlib
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Prescribed.PresFlow
import TerminalFieldCoulomb.Potential.PresKernelIntegrals

/-!
# Terminal electric-field tests (supporting estimate `pres_test_def`, manuscript the corresponding source passage)

* `presTransition P B ν E s t φ z = E[φ(Y_t, U_t)]` for the prescribed process started at
  `(Y_s, U_s) = z`, driven by the field `E` and the noise `√(2ν) B` (`B` a three-dimensional
  Brownian motion on `(Ω, P)`): the transition operator `P_{s,t}` (the corresponding source passage). The process is
  `presFlow` (pathwise unique strong solution, `eq_presFlow_of_integral`).
* `testH ψ a x ℓ z = K_a^ℓ(x - y)` for `z = (y, v)` (the corresponding source passage; `K_a = K * ψ_a`, the Potential lane's
  `kernelComponent`).
* `testZ = ∫ f₀ P_{0,t} e^{d h}`, `testW s z = P_{s,t} e^{d h}(z) / testZ` (the corresponding source passage).
* `integral_testW_zero`: `∫ f₀ w(0) = 1` (the corresponding source passage), for every terminal time, center and component.

Well-definedness. For a Brownian `B` (measurable coordinates, a.s. continuous paths), the
integrand `ω ↦ φ(presFlow …)` is a.e. strongly measurable: on a measurable full-measure set the
noise path is an element of `C(ℝ, ℝ³)`, measurable by `ContinuousMap.measurable_iff_eval`, and the
prescribed flow depends continuously on the path in the compact-open topology
(`continuous_presFlow_path`, Grönwall `dist_presFlow_le`). This gives `testZ > 0`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

variable {E : ℝ → Space → Space}

/-! ### Continuity of the prescribed flow in the noise path -/

/-- Grönwall stability of the prescribed flow in the noise path, on the window `[s, t]`. -/
theorem dist_presFlow_le (hE : IsLipSpaceField E) {w w' : ℝ → Space} (hw : Continuous w)
    (hw' : Continuous w') {s t : ℝ} {K : ℝ≥0} (hK : ∀ r ∈ uIcc s t, LipschitzWith K (charField E r))
    {δ : ℝ} (hδ : ∀ r ∈ uIcc s t, dist (w r) (w' r) ≤ δ) (z : Phase) :
    dist (presFlow E w s z t) (presFlow E w' s z t) ≤
      2 * δ * |t - s| * Real.exp (K * |t - s|) + 2 * δ := by
  set hb := isLipField_shiftField hE hw s
  set hb' := isLipField_shiftField hE hw' s
  set ζ := hb.flow s z
  set ζ' := hb'.flow s z
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have hδ0 : 0 ≤ δ := dist_nonneg.trans (hδ s hs)
  have hinc : ∀ r ∈ uIcc s t, ‖(w r - w s) - (w' r - w' s)‖ ≤ 2 * δ := by
    intro r hr
    have h1 := hδ r hr; have h2 := hδ s hs
    rw [dist_eq_norm] at h1 h2
    calc ‖(w r - w s) - (w' r - w' s)‖ = ‖(w r - w' r) - (w s - w' s)‖ := by congr 1; abel
      _ ≤ ‖w r - w' r‖ + ‖w s - w' s‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  have hg := norm_le_gronwallBound_Icc (γ := fun r => ζ r - ζ' r)
    (γ' := fun r => shiftField E w s r (ζ r) - shiftField E w' s r (ζ' r)) (δ := 0) (K := K)
    (ε := 2 * δ) (a := min s t) (b := max s t) ⟨min_le_left _ _, le_max_left _ _⟩
    (fun r _ => ((hb.hasDerivAt_flow s z r).sub (hb'.hasDerivAt_flow s z r)).hasDerivWithinAt)
    (by simp [ζ, ζ'])
    (fun r hr => by
      rw [shiftField_eq, shiftField_eq]
      have e : charField E r (ζ r) + phase (w r - w s) 0 - (charField E r (ζ' r) +
          phase (w' r - w' s) 0) = (charField E r (ζ r) - charField E r (ζ' r)) +
          phase ((w r - w s) - (w' r - w' s)) 0 := by
        rw [show phase ((w r - w s) - (w' r - w' s)) (0 : Space) =
          phase (w r - w s) 0 - phase (w' r - w' s) 0 by rw [phase_sub, sub_zero]]
        abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have := (hK r hr).dist_le_mul (ζ r) (ζ' r)
        rwa [dist_eq_norm, dist_eq_norm] at this
      · rw [norm_phase_zero]; exact hinc r hr)
    t ⟨min_le_right _ _, le_max_right _ _⟩
  have hg' : ‖ζ t - ζ' t‖ ≤ 2 * δ * |t - s| * Real.exp (K * |t - s|) := by
    refine hg.trans ((gronwallBound_le_mul_exp (by positivity) K.coe_nonneg).trans ?_)
    rw [zero_add]
  rw [presFlow_eq hE hw, presFlow_eq hE hw', dist_eq_norm]
  have e : ζ t + phase 0 (w t - w s) - (ζ' t + phase 0 (w' t - w' s)) =
      (ζ t - ζ' t) + phase 0 ((w t - w s) - (w' t - w' s)) := by
    rw [show phase (0 : Space) ((w t - w s) - (w' t - w' s)) =
      phase 0 (w t - w s) - phase 0 (w' t - w' s) by rw [phase_sub, sub_zero]]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add hg' ?_)
  exact (norm_phase_le _ _).trans (by rw [norm_zero, zero_add]; exact hinc t right_mem_uIcc)

/-- The prescribed flow is continuous in the noise path for the compact-open topology. -/
theorem continuous_presFlow_path (hE : IsLipSpaceField E) (s t : ℝ) (z : Phase) :
    Continuous fun w : C(ℝ, Space) => presFlow E w s z t := by
  obtain ⟨K, hK⟩ := hE.isLipField.lipschitz (max |s| |t|)
  have hK' : ∀ r ∈ uIcc s t, LipschitzWith K (charField E r) := fun r hr => by
    refine hK r ⟨?_, ?_⟩
    · rcases le_total s t with h | h
      · rw [uIcc_of_le h] at hr
        linarith [neg_abs_le s, le_max_left |s| |t|, hr.1]
      · rw [uIcc_of_ge h] at hr
        linarith [neg_abs_le t, le_max_right |s| |t|, hr.1]
    · rcases le_total s t with h | h
      · rw [uIcc_of_le h] at hr
        linarith [le_abs_self t, le_max_right |s| |t|, hr.2]
      · rw [uIcc_of_ge h] at hr
        linarith [le_abs_self s, le_max_left |s| |t|, hr.2]
  refine continuous_iff_continuousAt.2 fun w₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  set A := 2 * |t - s| * Real.exp (K * |t - s|) + 2 with hA
  have hA0 : 0 < A := by positivity
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w₀))) (uIcc s t) isCompact_uIcc
  rw [Metric.tendstoUniformlyOn_iff] at hu
  filter_upwards [hu (ε / (2 * A)) (by positivity)] with w hw
  have := dist_presFlow_le hE w.continuous w₀.continuous hK' (δ := ε / (2 * A))
    (fun r hr => by rw [dist_comm]; exact (hw r hr).le) z
  calc dist (presFlow E w s z t) (presFlow E w₀ s z t)
      ≤ 2 * (ε / (2 * A)) * |t - s| * Real.exp (K * |t - s|) + 2 * (ε / (2 * A)) := this
    _ = ε / 2 := by rw [hA]; field_simp
    _ < ε := by linarith

/-- The prescribed flow map is continuous in the initial point (for every noise path). -/
theorem continuous_presFlow_initial (w : ℝ → Space) (s t : ℝ) :
    Continuous fun z => presFlow E w s z t := by
  by_cases h : IsLipSpaceField E ∧ Continuous w
  · have e : (fun z => presFlow E w s z t) = fun z =>
        (isLipField_shiftField h.1 h.2 s).flow s z t + phase 0 (w t - w s) :=
      funext fun z => presFlow_eq h.1 h.2 s z t
    rw [e]
    exact ((isLipField_shiftField h.1 h.2 s).continuous_flow_apply s t).add continuous_const
  · have e : (fun z => presFlow E w s z t) = id := funext fun z => by
      rw [presFlow]; exact dif_neg h
    rw [e]; exact continuous_id

/-! ### The transition operator and the tests -/

/-- The noise path `r ↦ √(2ν) B(r⁺)(ω)` (Brownian motion indexed by `ℝ≥0`, extended constantly
to negative times; only `r ≥ 0` matters). -/
noncomputable def noisePath {Ω : Type*} (B : ℝ≥0 → Ω → Space) (ν : ℝ) (ω : Ω) : ℝ → Space :=
  fun r => Real.sqrt (2 * ν) • B r.toNNReal ω

/-- **The transition operator `P_{s,t}`** of the prescribed process (the corresponding source passage):
`P_{s,t} φ (z) = E[φ(Y_t, U_t)]`, `(Y_s, U_s) = z`. -/
noncomputable def presTransition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → Space) (ν : ℝ) (E : ℝ → Space → Space) (s t : ℝ) (φ : Phase → ℝ)
    (z : Phase) : ℝ :=
  ∫ ω, φ (presFlow E (noisePath B ν ω) s z t) ∂P

/-- The terminal test `h(y) = K_a^ℓ(x - y)` (the corresponding source passage), as a function of the phase point `(y, v)`. -/
noncomputable def testH (ψ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (z : Phase) : ℝ :=
  kernelComponent ψ a x ℓ z.pos

/-- The normalizer `Z = ∫ f₀ P_{0,t} e^{d h}` (the corresponding source passage). -/
noncomputable def testZ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → Space)
    (ν : ℝ) (E : ℝ → Space → Space) (f₀ : Phase → ℝ) (ψ : Space → ℝ) (a : ℝ) (x : Space)
    (ℓ : Fin 3) (d t : ℝ) : ℝ :=
  ∫ z, f₀ z * presTransition P B ν E 0 t (fun z => Real.exp (d * testH ψ a x ℓ z)) z

/-- The normalized test `w(s, y, v) = P_{s,t} e^{d h}(y, v) / Z` (the corresponding source passage). -/
noncomputable def testW {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → Space)
    (ν : ℝ) (E : ℝ → Space → Space) (f₀ : Phase → ℝ) (ψ : Space → ℝ) (a : ℝ) (x : Space)
    (ℓ : Fin 3) (d t s : ℝ) (z : Phase) : ℝ :=
  presTransition P B ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) z /
    testZ P B ν E f₀ ψ a x ℓ d t

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space} {ν : ℝ}

/-- For a Brownian `B` (measurable, a.s. continuous paths), `ω ↦ φ(Y_t, U_t)` is a.e. strongly
measurable, for every continuous `φ`. -/
theorem aestronglyMeasurable_presFlow (hE : IsLipSpaceField E) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) {φ : Phase → ℝ} (hφ : Continuous φ)
    (s t : ℝ) (z : Phase) :
    AEStronglyMeasurable (fun ω => φ (presFlow E (noisePath B ν ω) s z t)) P := by
  classical
  set S := toMeasurable P {ω | ¬ Continuous fun r => B r ω}
  have hS0 : P S = 0 := by
    rw [measure_toMeasurable]; exact hBc
  have hA : MeasurableSet Sᶜ := (measurableSet_toMeasurable _ _).compl
  have hcont : ∀ ω ∈ Sᶜ, Continuous (noisePath B ν ω) := by
    intro ω hω
    have : Continuous fun r => B r ω := by
      by_contra hne; exact hω (subset_toMeasurable _ _ hne)
    exact (this.comp continuous_real_toNNReal).const_smul (Real.sqrt (2 * ν))
  set g : Ω → C(ℝ, Space) := fun ω =>
    if h : ω ∈ Sᶜ then ⟨noisePath B ν ω, hcont ω h⟩ else 0 with hgdef
  have hg : Measurable g := by
    rw [ContinuousMap.measurable_iff_eval]
    intro r
    have e : (fun ω => g ω r) = Sᶜ.indicator fun ω => Real.sqrt (2 * ν) • B r.toNNReal ω := by
      funext ω
      by_cases h : ω ∈ Sᶜ
      · simp only [hgdef, dif_pos h, indicator_of_mem h]; rfl
      · simp only [hgdef, dif_neg h, indicator_of_notMem h]; rfl
    rw [e]
    exact Measurable.indicator (by exact (hBm r.toNNReal).const_smul (Real.sqrt (2 * ν))) hA
  have hm : Measurable fun ω => φ (presFlow E (g ω) s z t) :=
    (hφ.comp (continuous_presFlow_path hE s t z)).measurable.comp hg
  refine hm.aestronglyMeasurable.congr ?_
  have : ∀ᵐ ω ∂P, ω ∈ Sᶜ := by
    rw [ae_iff]; simpa using hS0
  filter_upwards [this] with ω hω
  simp only [hgdef, dif_pos hω]
  rfl

end Measurability

/-- **Normalization** (supporting estimate `pres_test_def`, the corresponding source passage): for a Brownian `B` on a probability
space, a Lipschitz field `E`, an admissible datum `f₀`, a radial mollifier `ψ` and `a > 0`, the
normalizer is positive and `∫ f₀ w(0) = 1`, for every terminal time `t`, center `x`, component
`ℓ` and `d`. -/
theorem integral_testW_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Space} (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) (ν : ℝ) (hE : IsLipSpaceField E)
    {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ)
    {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) (d t : ℝ) :
    0 < testZ P B ν E f₀ ψ a x ℓ d t ∧
      ∫ z, f₀ z * testW P B ν E f₀ ψ a x ℓ d t 0 z = 1 := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_kernelSmooth_zero
  set φ : Phase → ℝ := fun z => Real.exp (d * testH ψ a x ℓ z) with hφdef
  set c₀ := |d| * (C * (a ^ 2)⁻¹) with hc₀
  have hh : ∀ z, |testH ψ a x ℓ z| ≤ C * (a ^ 2)⁻¹ := by
    intro z
    have h1 : |testH ψ a x ℓ z| ≤ ‖kernelSmooth ψ a (x - z.pos)‖ := by
      simpa [testH, kernelComponent, Real.norm_eq_abs] using
        PiLp.norm_apply_le (kernelSmooth ψ a (x - z.pos)) ℓ
    refine h1.trans ((hC a ha _).trans (mul_le_mul_of_nonneg_left ?_ hC0))
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (le_max_right _ _) 2)
  have hφc : Continuous φ := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    exact (hψ.contDiff_kernelComponent ha x ℓ).continuous.comp continuous_pos
  have hφlo : ∀ z, Real.exp (-c₀) ≤ φ z := fun z => by
    refine Real.exp_le_exp.2 ?_
    have := abs_mul d (testH ψ a x ℓ z)
    have h2 : |d| * |testH ψ a x ℓ z| ≤ c₀ := mul_le_mul_of_nonneg_left (hh z) (abs_nonneg d)
    linarith [neg_abs_le (d * testH ψ a x ℓ z)]
  have hφhi : ∀ z, φ z ≤ Real.exp c₀ := fun z => by
    refine Real.exp_le_exp.2 ?_
    have h2 : |d| * |testH ψ a x ℓ z| ≤ c₀ := mul_le_mul_of_nonneg_left (hh z) (abs_nonneg d)
    linarith [le_abs_self (d * testH ψ a x ℓ z), abs_mul d (testH ψ a x ℓ z)]
  -- the transition operator is bounded below and continuous
  have hint : ∀ z, Integrable (fun ω => φ (presFlow E (noisePath B ν ω) 0 z t)) P := fun z =>
    Integrable.mono' (integrable_const (Real.exp c₀))
      (aestronglyMeasurable_presFlow hE hBm hBc hφc 0 t z)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hφhi _)
  have hPlo : ∀ z, Real.exp (-c₀) ≤ presTransition P B ν E 0 t φ z := fun z => by
    have := integral_mono (integrable_const (Real.exp (-c₀))) (hint z) fun ω => hφlo _
    simpa [presTransition] using this
  have hPc : Continuous (presTransition P B ν E 0 t φ) := by
    refine continuous_of_dominated (bound := fun _ => Real.exp c₀)
      (fun z => aestronglyMeasurable_presFlow hE hBm hBc hφc 0 t z)
      (fun z => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hφhi _)
      (integrable_const _) (Eventually.of_forall fun ω => ?_)
    exact hφc.comp (continuous_presFlow_initial _ 0 t)
  have hZint : Integrable fun z => f₀ z * presTransition P B ν E 0 t φ z :=
    (hf₀.2.1.continuous.mul hPc).integrable_of_hasCompactSupport (hf₀.2.2.1.mul_right)
  have hZpos : 0 < testZ P B ν E f₀ ψ a x ℓ d t := by
    have h1 : Real.exp (-c₀) * ∫ z, f₀ z ≤ testZ P B ν E f₀ ψ a x ℓ d t := by
      rw [← integral_const_mul]
      refine integral_mono ((hf₀.2.1.continuous.integrable_of_hasCompactSupport
        hf₀.2.2.1).const_mul _) hZint fun z => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hPlo z) (hf₀.1 z)
    rw [hf₀.2.2.2, mul_one] at h1
    exact (Real.exp_pos _).trans_le h1
  refine ⟨hZpos, ?_⟩
  simp only [testW, mul_div_assoc']
  rw [integral_div]
  exact div_self hZpos.ne'

end TerminalFieldCoulomb.Prescribed
