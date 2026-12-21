module

public import KineticRiesz.Impl.LaneC.PropGradientFineCov
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# prop:gradient G7-L part 3 (generic, author E, reviewer C): a.e. mean value along a Lipschitz-small shift

Needed for `|p - J p∘φ| ≤ |p - p∘φ| + |1 - J||p∘φ|` in G7c, where `p = f_u · regScore` is only Lipschitz with an a.e. derivative
bound (`scorebounds`), so the pointwise mean-value inequality is replaced by: for a.e. `y`, the segment `s ↦ y + s η y` meets
the bad set of `p` in a null set of times (each `id + s η` maps null sets to null sets, `exists_eps_preimage`; Tonelli), and the
FTC for absolutely continuous functions applies. Route of PRD-69 (no statement change).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lipschitz_smul_of_le_one {η : E → E} {ε : ℝ≥0} (hη : LipschitzWith ε η) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : LipschitzWith ε (fun y => s • η y) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.1]
  calc s * ‖η x - η y‖ ≤ 1 * ‖η x - η y‖ := by gcongr; exact hs.2
    _ = ‖η x - η y‖ := one_mul _
    _ ≤ ε * ‖x - y‖ := by rw [← dist_eq_norm, ← dist_eq_norm]; exact hη.dist_le_mul x y

/-- **A.e. mean value along a Lipschitz-small shift** (G7-L part 3). For `p` Lipschitz on bounded sets,
a.e. differentiable with `‖Dp‖ ≤ m` a.e., and `η` `ε`-Lipschitz with `ε ≤ ε₀`: for a.e. `y`,
`‖p(y + η y) - p y‖ ≤ ∫_0^1 m(y + s η y) ‖η y‖ ds`. (The segments avoid the bad set for a.e. `y`,
because each `id + s η` maps null sets to null sets.) -/
theorem exists_eps_ae_mean_value :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ (η : E → E) (ε : ℝ≥0), LipschitzWith ε η → ε ≤ ε₀ →
      ∀ (p : E → F) (m : E → ℝ), (∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K p (closedBall 0 R)) →
        Measurable m → (∀ᵐ x ∂μ, DifferentiableAt ℝ p x) → (∀ᵐ x ∂μ, ‖fderiv ℝ p x‖ ≤ m x) →
        ∀ᵐ y ∂μ, ENNReal.ofReal ‖p (y + η y) - p y‖ ≤
          ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (m (y + s • η y) * ‖η y‖) := by
  obtain ⟨ε₀, h0, -, hpre⟩ := exists_eps_preimage μ (E := E)
  refine ⟨ε₀, h0, fun η ε hη hε p m hpL hm hpd hpm => ?_⟩
  have hηc : Continuous η := hη.continuous
  -- the bad set
  set B : Set E := {x | ¬ (DifferentiableAt ℝ p x ∧ ‖fderiv ℝ p x‖ ≤ m x)} with hBdef
  have hBm : MeasurableSet B := by
    refine (MeasurableSet.inter (measurableSet_of_differentiableAt ℝ p) ?_).compl
    exact measurableSet_le (measurable_fderiv ℝ p).norm hm
  have hB0 : μ B = 0 := by
    have : ∀ᵐ x ∂μ, x ∉ B := by
      filter_upwards [hpd, hpm] with x h1 h2
      simp only [hBdef, mem_ofPred_eq, not_not]; exact ⟨h1, h2⟩
    exact measure_eq_zero_iff_ae_notMem.2 this
  -- each shifted preimage is null
  have hslice : ∀ s ∈ Icc (0 : ℝ) 1, μ ((fun y => y + s • η y) ⁻¹' B) = 0 := fun s hs => by
    have := (hpre (fun y => s • η y) ε (lipschitz_smul_of_le_one hη hs) hε B).1
    rw [hB0, mul_zero] at this
    exact le_antisymm this bot_le
  set S : Set (E × ℝ) := {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 + q.2 • η q.1 ∈ B} with hSdef
  have hSm : MeasurableSet S := by
    refine (measurableSet_Icc.preimage measurable_snd).inter (hBm.preimage ?_)
    exact (continuous_fst.add (continuous_snd.smul (hηc.comp continuous_fst))).measurable
  have hS0 : (μ.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    have h : ∀ s : ℝ, μ ((fun x => (x, s)) ⁻¹' S) = 0 := fun s => by
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · have e : (fun x => (x, s)) ⁻¹' S = (fun y => y + s • η y) ⁻¹' B := by
          ext x; simp only [hSdef, mem_preimage, mem_ofPred_eq]; exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
        rw [e]; exact hslice s hs
      · have e : (fun x => (x, s)) ⁻¹' S = ∅ := by
          ext x; simp only [hSdef, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => hs h.1
        rw [e, measure_empty]
    simp only [h, lintegral_const, zero_mul]
  have hae := (Measure.measure_prod_null hSm).1 hS0
  filter_upwards [hae] with y hy
  have hy' : volume (Prod.mk y ⁻¹' S) = 0 := hy
  have hgood : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc (0 : ℝ) 1 → y + s • η y ∉ B := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy'] with s hs hsI hsB
    exact hs ⟨hsI, hsB⟩
  set D := p (y + η y) - p y with hD
  by_cases hD0 : D = 0
  · rw [hD0, norm_zero, ENNReal.ofReal_zero]; exact bot_le
  have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD0
  set u : F := ‖D‖⁻¹ • D with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hDn.le), inv_mul_cancel₀ hDn.ne']
  set c : ℝ → E := fun s => y + s • η y with hc
  set g : ℝ → ℝ := fun s => innerSL ℝ u (p (c s)) with hg
  have hg1 : g 1 - g 0 = ‖D‖ := by
    simp only [hg, hc, innerSL_apply_apply, one_smul, zero_smul, add_zero]
    rw [← inner_sub_right, ← hD, hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨K, hK⟩ := hpL (‖y‖ + ‖η y‖)
  have hcL : LipschitzWith ‖η y‖₊ c := LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm]
    simp only [hc]
    rw [show y + a • η y - (y + b • η y) = (a - b) • η y by rw [sub_smul]; abel, norm_smul,
      Real.norm_eq_abs, coe_nnnorm, mul_comm]
  have hmaps : MapsTo c (uIcc (0 : ℝ) 1) (closedBall 0 (‖y‖ + ‖η y‖)) := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    rw [mem_closedBall_zero_iff]
    calc ‖y + s • η y‖ ≤ ‖y‖ + ‖s • η y‖ := norm_add_le _ _
      _ = ‖y‖ + s * ‖η y‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
      _ ≤ ‖y‖ + 1 * ‖η y‖ := by gcongr; exact hs.2
      _ = ‖y‖ + ‖η y‖ := by ring
  have hgL : LipschitzOnWith (‖innerSL ℝ u‖₊ * (K * ‖η y‖₊)) g (uIcc (0 : ℝ) 1) :=
    (innerSL ℝ u).lipschitzWith.comp_lipschitzOnWith (hK.comp hcL.lipschitzOnWith hmaps)
  have hAC := hgL.absolutelyContinuousOnInterval
  have hFTC := hAC.integral_deriv_eq_sub
  have hI := hAC.intervalIntegrable_deriv
  have hderiv : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) 1 →
      ENNReal.ofReal |deriv g s| ≤ ENNReal.ofReal (m (y + s • η y) * ‖η y‖) := by
    filter_upwards [hgood] with s hs hsI
    have hnb := hs (Ioc_subset_Icc_self hsI)
    simp only [hBdef, mem_ofPred_eq, not_not] at hnb
    obtain ⟨hdiff, hbd⟩ := hnb
    have hcd : HasDerivAt c (η y) s := by
      have := ((hasDerivAt_id s).smul_const (η y)).const_add y
      simpa [hc] using this
    have hgd : HasDerivAt g (innerSL ℝ u (fderiv ℝ p (c s) (η y))) s :=
      HasFDerivAt.comp_hasDerivAt s (innerSL ℝ u).hasFDerivAt
        (HasFDerivAt.comp_hasDerivAt s hdiff.hasFDerivAt hcd)
    rw [hgd.deriv]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [innerSL_apply_apply]
    calc |⟪u, fderiv ℝ p (c s) (η y)⟫_ℝ| ≤ ‖u‖ * ‖fderiv ℝ p (c s) (η y)‖ := abs_real_inner_le_norm _ _
      _ = ‖fderiv ℝ p (c s) (η y)‖ := by rw [hu1, one_mul]
      _ ≤ ‖fderiv ℝ p (c s)‖ * ‖η y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ m (y + s • η y) * ‖η y‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  calc ENNReal.ofReal ‖p (y + η y) - p y‖ = ENNReal.ofReal (∫ s in (0 : ℝ)..1, deriv g s) := by
        rw [hFTC, hg1]
    _ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..1, |deriv g s|) :=
        ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_on zero_le_one hI hI.abs
          fun s _ => le_abs_self _)
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal |deriv g s| := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact ofReal_integral_eq_lintegral_ofReal hI.1.abs (Eventually.of_forall fun _ => abs_nonneg _)
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (m (y + s • η y) * ‖η y‖) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 hderiv)
    _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (m (y + s • η y) * ‖η y‖) :=
        lintegral_mono_set Ioc_subset_Icc_self

end KineticRiesz.Impl.LaneC.PropGradientAux
