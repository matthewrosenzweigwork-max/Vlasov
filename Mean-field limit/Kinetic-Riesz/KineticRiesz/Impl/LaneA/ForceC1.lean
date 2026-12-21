module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight

/-!
# A:forceC1 (S3.A.forceC1), proof by lane D

Statement: `Workers/A/shared/candidates_linBackward.lean.txt` (sha256 38a0cca6…), theorem `forceC1`, verbatim.
Route (source l.8629-8644, eq:conv "with spatial derivatives transferred to `g`"):
`F(x) = ∫ f(x - y, v) K(y) d(y,v)`; the derivatives fall on `f`, dominated by `C w_t(x - y, v) |K(y)|`,
whose integral is bounded uniformly in `x, t` by eq:conv (`|K| ≲ |y|^{-1-s} 1_{|y|<1} + 1`, `1 + s < d`,
and `w(a, v) ≤ e^{C} ⨍_{B(a,1)} w(·, v)` from `|∇w| ≤ C w`).
The Lipschitz bound on `∇F` uses the a.e. Hessian bound of `IsWeightedCharSol.weighted` via
Rademacher + absolutely continuous FTC on almost every segment (`norm_sub_le_of_ae_fderiv_le`).
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneA.ForceC1

/-! ### 1. A.e. derivative bounds along segments -/

section Segment

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Rademacher's theorem for locally Lipschitz maps. -/
theorem ae_differentiableAt_of_locallyLipschitz {G : E → F} (hG : LocallyLipschitz G) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ G x := by
  have h : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ ball (0 : E) n → DifferentiableAt ℝ G x := by
    intro n
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : E) n) hG.locallyLipschitzOn
    filter_upwards [(hK.mono ball_subset_closedBall).ae_differentiableWithinAt_of_mem (μ := μ)]
      with x hx hxb
    exact (hx hxb).differentiableAt (isOpen_ball.mem_nhds hxb)
  rw [← ae_all_iff] at h
  filter_upwards [h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa using hn)

/-- A null set meets almost every line `θ ↦ a + θ h` in a null set. -/
theorem ae_ae_line {N : Set E} (hN : μ N = 0) (h : E) :
    ∀ᵐ a ∂μ, ∀ᵐ θ ∂(volume : Measure ℝ), a + θ • h ∉ N := by
  set N' := toMeasurable μ N
  have hN' : μ N' = 0 := by rw [measure_toMeasurable]; exact hN
  have hmeas : MeasurableSet {x : E × ℝ | x.1 + x.2 • h ∉ N'} :=
    ((measurableSet_toMeasurable μ N).preimage
      (by fun_prop : Measurable fun x : E × ℝ => x.1 + x.2 • h)).compl
  have key : ∀ᵐ a ∂μ, ∀ᵐ θ ∂(volume : Measure ℝ), a + θ • h ∉ N' := by
    rw [Measure.ae_ae_comm hmeas]
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [ae_iff]
    have : {a : E | ¬a + θ • h ∉ N'} = (fun a => a + θ • h) ⁻¹' N' := by ext; simp
    rw [this, measure_preimage_add_right]
    exact hN'
  filter_upwards [key] with a ha
  filter_upwards [ha] with θ hθ
  exact fun hmem => hθ (subset_toMeasurable μ N hmem)

/-- If `G` is locally Lipschitz and `‖DG‖ ≤ Ψ` a.e., then for every increment `h` and almost every `a`,
`‖G(a + h) - G(a)‖ ≤ M ‖h‖` whenever `Ψ ≤ M` on the segment `[a, a + h]`. -/
theorem norm_sub_le_of_ae_fderiv_le {G : E → F} (hG : LocallyLipschitz G) {Ψ : E → ℝ}
    (hΨ : ∀ᵐ z ∂μ, ‖fderiv ℝ G z‖ ≤ Ψ z) (h : E) :
    ∀ᵐ a ∂μ, ∀ M : ℝ, (∀ θ ∈ Icc (0 : ℝ) 1, Ψ (a + θ • h) ≤ M) → ‖G (a + h) - G a‖ ≤ M * ‖h‖ := by
  have hP : ∀ᵐ z ∂μ, DifferentiableAt ℝ G z ∧ ‖fderiv ℝ G z‖ ≤ Ψ z :=
    (ae_differentiableAt_of_locallyLipschitz μ hG).and hΨ
  filter_upwards [ae_ae_line μ (ae_iff.1 hP) h] with a ha M hM
  obtain ⟨ℓ, hℓ1, hℓ⟩ := exists_dual_vector'' ℝ (G (a + h) - G a)
  set g : ℝ → ℝ := fun θ => ℓ (G (a + θ • h)) with hg
  have hseg : IsCompact ((fun θ : ℝ => a + θ • h) '' Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hseg hG.locallyLipschitzOn
  have hlin : LipschitzWith ‖h‖₊ (fun θ : ℝ => a + θ • h) :=
    LipschitzWith.of_dist_le_mul fun θ θ' => by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, coe_nnnorm, mul_comm]
  have hgL : LipschitzOnWith (‖ℓ‖₊ * (L * ‖h‖₊)) g (uIcc 0 1) := by
    have h1 : LipschitzOnWith (L * ‖h‖₊) (fun θ : ℝ => G (a + θ • h)) (Icc 0 1) :=
      hL.comp (hlin.lipschitzOnWith) (fun θ hθ => mem_image_of_mem _ hθ)
    rw [uIcc_of_le zero_le_one]
    exact ℓ.lipschitzWith.comp_lipschitzOnWith h1
  have hFTC := hgL.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hg10 : g 1 - g 0 = ‖G (a + h) - G a‖ := by
    simp only [hg, one_smul, zero_smul, add_zero, ← map_sub, hℓ]
    rfl
  have hbound : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Ioc (0 : ℝ) 1 → ‖deriv g θ‖ ≤ M * ‖h‖ := by
    filter_upwards [ha] with θ hθ hθI
    have hPθ : DifferentiableAt ℝ G (a + θ • h) ∧ ‖fderiv ℝ G (a + θ • h)‖ ≤ Ψ (a + θ • h) := by
      by_contra hc; exact hθ hc
    have hl : HasDerivAt (fun θ : ℝ => a + θ • h) h θ := by
      simpa using ((hasDerivAt_id θ).smul_const h).const_add a
    have hd : HasDerivAt g (ℓ (fderiv ℝ G (a + θ • h) h)) θ :=
      ℓ.hasFDerivAt.comp_hasDerivAt θ (hPθ.1.hasFDerivAt.comp_hasDerivAt θ hl)
    rw [hd.deriv]
    calc ‖ℓ (fderiv ℝ G (a + θ • h) h)‖ ≤ ‖ℓ‖ * ‖fderiv ℝ G (a + θ • h) h‖ := ℓ.le_opNorm _
      _ ≤ 1 * (‖fderiv ℝ G (a + θ • h)‖ * ‖h‖) :=
          mul_le_mul hℓ1 ((fderiv ℝ G _).le_opNorm h) (norm_nonneg _) zero_le_one
      _ ≤ M * ‖h‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (hPθ.2.trans (hM θ ⟨hθI.1.le, hθI.2⟩)) (norm_nonneg _)
  have hI := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
    (intervalIntegrable_const)
  rw [hFTC, hg10, intervalIntegral.integral_const, sub_zero, one_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at hI
  exact hI

end Segment

/-! ### 2. Harnack bound for admissible weights -/

section Harnack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `|∇w| ≤ C w` with `w > 0` gives `w(z + h) ≤ e^{C |h|} w(z)`. -/
theorem harnack {w : E → ℝ} (hpos : ∀ z, 0 < w z) (hdiff : Differentiable ℝ w) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ w z‖ ≤ C * w z) (z h : E) :
    w (z + h) ≤ Real.exp (C * ‖h‖) * w z := by
  have hder : ∀ x ∈ (univ : Set E), HasFDerivWithinAt (fun y => Real.log (w y))
      ((w x)⁻¹ • fderiv ℝ w x) univ x := fun x _ =>
    ((hdiff x).hasFDerivAt.log (hpos x).ne').hasFDerivWithinAt
  have hbd : ∀ x ∈ (univ : Set E), ‖(w x)⁻¹ • fderiv ℝ w x‖ ≤ C := fun x _ => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos x).le), inv_mul_le_iff₀ (hpos x),
      mul_comm]
    exact hC x
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd (mem_univ z)
    (mem_univ (z + h))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  have hlog : Real.log (w (z + h)) ≤ C * ‖h‖ + Real.log (w z) := by
    linarith [le_abs_self (Real.log (w (z + h)) - Real.log (w z))]
  calc w (z + h) = Real.exp (Real.log (w (z + h))) := (Real.exp_log (hpos _)).symm
    _ ≤ Real.exp (C * ‖h‖ + Real.log (w z)) := Real.exp_le_exp.2 hlog
    _ = Real.exp (C * ‖h‖) * w z := by rw [Real.exp_add, Real.exp_log (hpos z)]

end Harnack

/-! ### 3. The eq:conv integral bound -/

section Conv

variable {d : ℕ}

theorem norm_mk_zero (h : Pos d) : ‖((h, 0) : Phase d)‖ = ‖h‖ := by
  simp [Prod.norm_def]

theorem one_add_lt_of_eqRange {s : ℝ} (hr : EqRange d s) : 1 + s < d := by
  rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h5, h⟩
  · have : (4 : ℝ) < Real.sqrt 22 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    push_cast; linarith
  · push_cast; norm_num at h ⊢; linarith
  · push_cast; norm_num at h ⊢; linarith
  · have : (5 : ℝ) ≤ d := by exact_mod_cast h5
    linarith

theorem weight_harnack {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ z h : Phase d, w (z + h) ≤ Real.exp (Cw * ‖h‖) * w z := by
  obtain ⟨hpos, hC2, ⟨C, hC⟩, -⟩ := hw
  refine ⟨max C 0, le_max_right _ _, fun z h => harnack hpos (hC2.differentiable (by norm_num))
    (fun z => ?_) z h⟩
  exact (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hC z)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos z).le)

theorem shear_add_mk_zero (w : Phase d → ℝ) (t : ℝ) (z : Phase d) (h : Pos d) :
    shearWeight w t (z + (h, 0)) = w ((z.1 - t • z.2, z.2) + (h, 0)) := by
  simp only [shearWeight, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk]
  congr 2
  abel

theorem enorm_kernel_le {K : Pos d → Pos d} {s CK : ℝ} (hKb : KernelBounds s CK K) {y : Pos d}
    (hy : y ≠ 0) :
    ‖K y‖ₑ ≤ (ball (0 : Pos d) 1).indicator (fun y => ENNReal.ofReal (CK * ‖y‖ ^ (-(1 + s)))) y +
      ENNReal.ofReal CK := by
  have h0 := hKb 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] at h0
  rw [← ofReal_norm]
  by_cases hb : y ∈ ball (0 : Pos d) 1
  · rw [indicator_of_mem hb]
    have hy1 : ‖y‖ ≤ 1 := by rw [mem_ball_zero_iff] at hb; exact hb.le
    exact (ENNReal.ofReal_le_ofReal (h0.1 y (norm_pos_iff.2 hy) hy1)).trans le_self_add
  · rw [indicator_of_notMem hb, zero_add]
    have hy1 : 1 ≤ ‖y‖ := by rw [mem_ball_zero_iff, not_lt] at hb; exact hb
    exact ENNReal.ofReal_le_ofReal (h0.2 y hy1)

/-- eq:conv: `∫ w_t(x - y, v) |K(y)| d(y,v)` is bounded uniformly in `t` and `x`. -/
theorem kernel_weight_lintegral (hd : 2 ≤ d) {K : Pos d → Pos d} {s CK : ℝ}
    (hKb : KernelBounds s CK K) (hsd : 1 + s < d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ Mₑ : ℝ≥0∞, Mₑ < ∞ ∧ ∀ (t : ℝ) (x : Pos d),
      ∫⁻ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ‖K q.1‖ₑ ≤ Mₑ := by
  have hfin : Module.finrank ℝ (Pos d) = d := finrank_euclideanSpace_fin
  haveI : Nontrivial (Pos d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨Cw, hCw0, hH⟩ := weight_harnack hw
  obtain ⟨hpos, hC2, -, hint⟩ := hw
  have hwc : Continuous w := hC2.continuous
  have hwm : Measurable fun p : Phase d => ENNReal.ofReal (w p) :=
    ENNReal.measurable_ofReal.comp hwc.measurable
  set ρ : Pos d → ℝ≥0∞ :=
    (ball (0 : Pos d) 1).indicator (fun y => ENNReal.ofReal (CK * ‖y‖ ^ (-(1 + s)))) with hρ
  have hρm : Measurable ρ :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_norm.pow_const _))).indicator measurableSet_ball
  set B : ℝ≥0∞ := volume (ball (0 : Pos d) 1) with hB
  have hB0 : B ≠ 0 := (measure_ball_pos volume (0 : Pos d) one_pos).ne'
  have hBt : B ≠ ∞ := measure_ball_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp Cw) with hc
  set S : Pos d → ℝ≥0∞ := fun v => c * B⁻¹ * ∫⁻ a, ENNReal.ofReal (w (a, v)) with hS
  -- `w(a, v) ≤ S v`
  have hsup : ∀ a v, ENNReal.ofReal (w (a, v)) ≤ S v := by
    intro a v
    have hm : Measurable fun a' : Pos d => ENNReal.ofReal (w (a', v)) :=
      hwm.comp (measurable_id.prodMk measurable_const)
    have key : ENNReal.ofReal (w (a, v)) * B ≤ c * ∫⁻ a', ENNReal.ofReal (w (a', v)) := by
      have e1 : ENNReal.ofReal (w (a, v)) * B =
          ∫⁻ _ in ball a 1, ENNReal.ofReal (w (a, v)) := by
        rw [setLIntegral_const]
        congr 1
        exact (Measure.addHaar_ball_center volume a 1).symm
      rw [e1]
      calc ∫⁻ _ in ball a 1, ENNReal.ofReal (w (a, v))
          ≤ ∫⁻ a' in ball a 1, c * ENNReal.ofReal (w (a', v)) := by
            refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2
              (Filter.Eventually.of_forall fun a' ha' => ?_))
            have h1 := hH (a', v) (a - a', 0)
            have e : (a', v) + (a - a', (0 : Pos d)) = (a, v) := by
              simp only [Prod.mk_add_mk, add_zero, add_sub_cancel]
            rw [e, norm_mk_zero] at h1
            have h2 : Real.exp (Cw * ‖a - a'‖) ≤ Real.exp Cw := by
              apply Real.exp_le_exp.2
              have : ‖a - a'‖ ≤ 1 := by
                rw [mem_ball, dist_comm, dist_eq_norm] at ha'; exact ha'.le
              nlinarith
            rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal
              (h1.trans (mul_le_mul_of_nonneg_right h2 (hpos _).le))
        _ = c * ∫⁻ a' in ball a 1, ENNReal.ofReal (w (a', v)) := lintegral_const_mul _ hm
        _ ≤ c * ∫⁻ a', ENNReal.ofReal (w (a', v)) := by
            gcongr; exact Measure.restrict_le_self
    show ENNReal.ofReal (w (a, v)) ≤ c * B⁻¹ * ∫⁻ a, ENNReal.ofReal (w (a, v))
    rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBt)]
    exact key
  -- far part: translation and shear invariance
  have hfar : ∀ (t : ℝ) (x : Pos d), ∫⁻ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) =
      ∫⁻ p : Phase d, ENNReal.ofReal (w p) := by
    intro t x
    have hm : Measurable fun q : Phase d => ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) := by
      simp only [shearWeight]
      exact hwm.comp (by fun_prop)
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable,
      lintegral_prod_symm _ hwm.aemeasurable]
    congr 1
    funext v
    simp only [shearWeight]
    have e : ∀ y : Pos d, x - y - t • v = (x - t • v) - y := fun y => by abel
    simp only [e]
    exact lintegral_sub_left_eq_self (fun a => ENNReal.ofReal (w (a, v))) (x - t • v)
  -- finiteness
  have hwint : Integrable w := by
    refine hint.mono' hwc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hpos z).le]
    nlinarith [hpos z, sq_nonneg ‖z.2‖]
  have hW : ∫⁻ p : Phase d, ENNReal.ofReal (w p) < ∞ := hwint.lintegral_lt_top
  have hρfin : ∫⁻ y, ρ y < ∞ := by
    rw [hρ, lintegral_indicator measurableSet_ball]
    have hI : IntegrableOn (fun y : Pos d => CK * ‖y‖ ^ (-(1 + s))) (ball 0 1) := by
      refine integrableOn_ball_of_norm_le_rpow (C := |CK|) (by omega) (by rw [hfin]; exact hsd)
        (Filter.Eventually.of_forall fun y => ?_)
        (measurable_const.mul (measurable_norm.pow_const _)).aestronglyMeasurable
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ∫⁻ y in ball (0 : Pos d) 1, ENNReal.ofReal (CK * ‖y‖ ^ (-(1 + s)))
        ≤ ∫⁻ y in ball (0 : Pos d) 1, ‖CK * ‖y‖ ^ (-(1 + s))‖ₑ := by
          refine lintegral_mono fun y => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
      _ < ∞ := hI.2
  have hSfin : ∫⁻ v, S v < ∞ := by
    have hm : Measurable fun v : Pos d => ∫⁻ a, ENNReal.ofReal (w (a, v)) :=
      hwm.lintegral_prod_left'
    rw [hS, lintegral_const_mul _ hm]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hB0))) ?_
    rw [← lintegral_prod_symm _ hwm.aemeasurable, ← Measure.volume_eq_prod]
    exact hW
  refine ⟨(∫⁻ y, ρ y) * (∫⁻ v, S v) + ENNReal.ofReal CK * ∫⁻ p : Phase d, ENNReal.ofReal (w p),
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hρfin hSfin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW⟩,
    fun t x => ?_⟩
  have hne : ∀ᵐ q ∂(volume : Measure (Phase d)), q.1 ≠ 0 := by
    have h0 : ∀ᵐ y ∂(volume : Measure (Pos d)), y ≠ 0 := by
      rw [ae_iff]; simp
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h0
  have hWm : Measurable fun q : Phase d => ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) := by
    simp only [shearWeight]
    exact hwm.comp (by fun_prop)
  calc ∫⁻ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ‖K q.1‖ₑ
      ≤ ∫⁻ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ρ q.1 +
          ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ENNReal.ofReal CK := by
        refine lintegral_mono_ae ?_
        filter_upwards [hne] with q hq
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (enorm_kernel_le hKb hq) bot_le
    _ = (∫⁻ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ρ q.1) +
          ∫⁻ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ENNReal.ofReal CK :=
        lintegral_add_left (by exact hWm.mul (hρm.comp measurable_fst) : Measurable fun q : Phase d =>
          ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ρ q.1) _
    _ ≤ (∫⁻ y, ρ y) * (∫⁻ v, S v) + ENNReal.ofReal CK * ∫⁻ p : Phase d, ENNReal.ofReal (w p) := by
        refine add_le_add ?_ (le_of_eq ?_)
        · calc ∫⁻ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ρ q.1
              ≤ ∫⁻ q : Phase d, ρ q.1 * S q.2 := by
                refine lintegral_mono fun q => ?_
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hsup _ _) bot_le
            _ = (∫⁻ y, ρ y) * (∫⁻ v, S v) := by
                rw [Measure.volume_eq_prod]
                exact lintegral_prod_mul hρm.aemeasurable (by
                  simp only [hS]; exact (hwm.lintegral_prod_left'.const_mul _).aemeasurable)
        · rw [lintegral_mul_const _ hWm, hfar, mul_comm]

end Conv

/-! ### 4. Real-valued form of eq:conv -/

section Main

variable {d : ℕ}

theorem kernel_aestronglyMeasurable (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) :
    AEStronglyMeasurable (fun q : Phase d => K q.1) volume := by
  haveI : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have h := hK2.continuousOn.aestronglyMeasurable (μ := (volume : Measure (Pos d)))
    isOpen_compl_singleton.measurableSet
  rw [restrict_compl_singleton] at h
  rw [Measure.volume_eq_prod]
  exact h.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst

theorem kernel_weight_integral (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hsd : 1 + s < d) {w : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (x : Pos d),
      Integrable (fun q : Phase d => shearWeight w t (x - q.1, q.2) * ‖K q.1‖) ∧
      ∫ q : Phase d, shearWeight w t (x - q.1, q.2) * ‖K q.1‖ ≤ M := by
  obtain ⟨Mₑ, hMₑ, hJ⟩ := kernel_weight_lintegral hd hKb hsd hw
  have hKm := kernel_aestronglyMeasurable hd hK2
  refine ⟨Mₑ.toReal, ENNReal.toReal_nonneg, fun t x => ?_⟩
  have hWc : Continuous fun q : Phase d => shearWeight w t (x - q.1, q.2) := by
    simp only [shearWeight]; exact hw.2.1.continuous.comp (by fun_prop)
  have hW0 : ∀ q : Phase d, 0 ≤ shearWeight w t (x - q.1, q.2) := fun q => (hw.1 _).le
  have hm : AEStronglyMeasurable (fun q : Phase d => shearWeight w t (x - q.1, q.2) * ‖K q.1‖)
      volume := hWc.aestronglyMeasurable.mul hKm.norm
  have e : ∀ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2) * ‖K q.1‖) =
      ENNReal.ofReal (shearWeight w t (x - q.1, q.2)) * ‖K q.1‖ₑ := fun q => by
    rw [ENNReal.ofReal_mul (hW0 q), ofReal_norm]
  have hfin : ∫⁻ q : Phase d, ENNReal.ofReal (shearWeight w t (x - q.1, q.2) * ‖K q.1‖) < ∞ := by
    simp only [e]; exact (hJ t x).trans_lt hMₑ
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun q => ?_)) hfin
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hW0 q) (norm_nonneg _))]
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun q => mul_nonneg (hW0 q) (norm_nonneg _)) hm]
    simp only [e]
    exact ENNReal.toReal_mono hMₑ.ne (hJ t x)

theorem smulRight_sub_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c₁ c₂ : E →L[ℝ] ℝ) (k : F) :
    ‖c₁.smulRight k - c₂.smulRight k‖ ≤ ‖c₁ - c₂‖ * ‖k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ← sub_smul,
    norm_smul, Real.norm_eq_abs]
  calc |c₁ v - c₂ v| * ‖k‖ = ‖(c₁ - c₂) v‖ * ‖k‖ := by
        rw [sub_apply, Real.norm_eq_abs]
    _ ≤ ‖c₁ - c₂‖ * ‖v‖ * ‖k‖ := mul_le_mul_of_nonneg_right ((c₁ - c₂).le_opNorm v) (norm_nonneg _)
    _ = ‖c₁ - c₂‖ * ‖k‖ * ‖v‖ := by ring

theorem norm_comp_inl_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E × F →L[ℝ] G) : ‖A.comp (ContinuousLinearMap.inl ℝ E F)‖ ≤ ‖A‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one (𝕜 := ℝ) (E := E)
      (F := F)) (norm_nonneg A))

/-- **A:forceC1** (statement verbatim from `Workers/A/shared/candidates_linBackward.lean.txt`). -/
theorem forceC1 {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ≥0, ∀ u ∈ Icc (0 : ℝ) T,
      ContDiff ℝ 1 (vlasovForce K (f u)) ∧
      (∀ x, ‖vlasovForce K (f u) x‖ ≤ C ∧ ‖fderiv ℝ (vlasovForce K (f u)) x‖ ≤ C) ∧
      LipschitzWith C (fderiv ℝ (vlasovForce K (f u))) := by
  haveI : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨M, hM0, hMint⟩ := kernel_weight_integral hd hK2 hKb (one_add_lt_of_eqRange hr) hw
  obtain ⟨Cw, hCw0, hH⟩ := weight_harnack hw
  obtain ⟨C0, hC0⟩ := hsol.weighted
  set C : ℝ := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  set E : ℝ := Real.exp Cw with hEdef
  have hE : 0 < E := Real.exp_pos _
  set Cfin : ℝ := C * E * M + 2 * C * M + C * M with hCfin
  have hCM : 0 ≤ C * M := mul_nonneg hC hM0
  have hCEM : 0 ≤ C * E * M := mul_nonneg (mul_nonneg hC hE.le) hM0
  have hCfin0 : 0 ≤ Cfin := by positivity
  refine ⟨Cfin.toNNReal, fun u hu => ?_⟩
  rw [Real.coe_toNNReal _ hCfin0]
  have hKm := kernel_aestronglyMeasurable hd hK2
  set g : Phase d → ℝ := f u with hgdef
  obtain ⟨hgC1, hgLip⟩ := hsol.regular u hu
  obtain ⟨hb0, hb1, hb2⟩ := hC0 u hu
  set W : Phase d → ℝ := shearWeight w u with hWdef
  have hWpos : ∀ z, 0 < W z := fun z => hw.1 _
  have hCW : ∀ z, C0 * W z ≤ C * W z := fun z =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hWpos z).le
  have hb0' : ∀ z, ‖g z‖ ≤ C * W z := fun z => by
    rw [Real.norm_of_nonneg (hsol.nonneg u hu z)]; exact (hb0 z).trans (hCW z)
  have hb1' : ∀ z, ‖fderiv ℝ g z‖ ≤ C * W z := fun z => (hb1 z).trans (hCW z)
  have hb2' : ∀ᵐ z ∂(volume : Measure (Phase d)), ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C * W z := by
    filter_upwards [hb2] with z hz using hz.trans (hCW z)
  have hWH : ∀ (z : Phase d) (h : Pos d), ‖h‖ ≤ 1 → W (z + (h, 0)) ≤ E * W z := by
    intro z h hh
    have h1 := hH (z.1 - u • z.2, z.2) (h, 0)
    rw [norm_mk_zero] at h1
    have h2 : Real.exp (Cw * ‖h‖) ≤ E := Real.exp_le_exp.2 (by nlinarith [norm_nonneg h])
    calc W (z + (h, 0)) = w ((z.1 - u • z.2, z.2) + (h, 0)) := shear_add_mk_zero w u z h
      _ ≤ Real.exp (Cw * ‖h‖) * w (z.1 - u • z.2, z.2) := h1
      _ ≤ E * W z := mul_le_mul_of_nonneg_right h2 (hw.1 _).le
  have hshift : ∀ (x x' : Pos d) (q : Phase d),
      ((x' - q.1, q.2) : Phase d) = (x - q.1, q.2) + (x' - x, 0) := fun x x' q => by
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]; abel
  -- change of variables `p = (x - y, v)`
  have hmp : ∀ x : Pos d, MeasurePreserving (fun q : Phase d => ((x - q.1, q.2) : Phase d))
      volume volume := fun x => by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id volume)
  have hemb : ∀ x : Pos d, MeasurableEmbedding (fun q : Phase d => ((x - q.1, q.2) : Phase d)) :=
    fun x => by
      have e : (fun q : Phase d => ((x - q.1, q.2) : Phase d)) =
          ⇑((Homeomorph.subLeft x).prodCongr (Homeomorph.refl (Pos d))) := by funext q; rfl
      rw [e]; exact Homeomorph.measurableEmbedding _
  set Fi : Pos d → Phase d → Pos d := fun x q => g (x - q.1, q.2) • K q.1 with hFi
  set Fd : Pos d → Phase d → (Pos d →L[ℝ] Pos d) := fun x q =>
    ((fderiv ℝ g (x - q.1, q.2)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).smulRight
      (K q.1) with hFd
  have hF : vlasovForce K g = fun x => ∫ q : Phase d, Fi x q := by
    funext x
    rw [vlasovForce, ← (hmp x).integral_comp (hemb x)]
    simp only [hFi, sub_sub_cancel]
  have hgc : Continuous g := hgC1.continuous
  have hDgc : Continuous (fderiv ℝ g) := hgC1.continuous_fderiv (by norm_num)
  have hFim : ∀ x, AEStronglyMeasurable (Fi x) volume := fun x =>
    (hgc.comp (by fun_prop)).aestronglyMeasurable.smul hKm
  have hFdm : ∀ x, AEStronglyMeasurable (Fd x) volume := fun x =>
    (ContinuousLinearMap.smulRightL ℝ (Pos d) (Pos d)).continuous₂.comp_aestronglyMeasurable₂
      ((hDgc.comp (by fun_prop : Continuous fun q : Phase d => ((x - q.1, q.2) : Phase d))).clm_comp
        continuous_const).aestronglyMeasurable hKm
  have hnFi : ∀ x q, ‖Fi x q‖ ≤ C * (W (x - q.1, q.2) * ‖K q.1‖) := fun x q => by
    simp only [hFi, norm_smul]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb0' _) (norm_nonneg _)
  have hnFd : ∀ x q, ‖Fd x q‖ ≤ C * (W (x - q.1, q.2) * ‖K q.1‖) := fun x q => by
    simp only [hFd, ContinuousLinearMap.norm_smulRight_apply]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((norm_comp_inl_le _).trans (hb1' _)) (norm_nonneg _)
  have hFiint : ∀ x, Integrable (Fi x) := fun x =>
    ((hMint u x).1.const_mul C).mono' (hFim x) (Filter.Eventually.of_forall (hnFi x))
  have hFdint : ∀ x, Integrable (Fd x) := fun x =>
    ((hMint u x).1.const_mul C).mono' (hFdm x) (Filter.Eventually.of_forall (hnFd x))
  have hdiff : ∀ (q : Phase d) (x' : Pos d), HasFDerivAt (fun x => Fi x q) (Fd x' q) x' := by
    intro q x'
    have h1 : HasFDerivAt (fun x : Pos d => ((x - q.1, q.2) : Phase d))
        (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) x' :=
      ((hasFDerivAt_id x').sub_const q.1).prodMk (hasFDerivAt_const q.2 x')
    exact (((hgC1.differentiable (by norm_num)) _).hasFDerivAt.comp x' h1).smul_const (K q.1)
  have hDer : ∀ x, HasFDerivAt (vlasovForce K g) (∫ q : Phase d, Fd x q) x := by
    intro x
    rw [hF]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x one_pos)
      (Filter.Eventually.of_forall hFim) (hFiint x) (hFdm x) ?_
      ((hMint u x).1.const_mul (C * E)) (Filter.Eventually.of_forall fun q x' _ => hdiff q x')
    filter_upwards with q x' hx'
    have hx1 : ‖x' - x‖ ≤ 1 := by rw [mem_ball, dist_eq_norm] at hx'; exact hx'.le
    calc ‖Fd x' q‖ ≤ C * (W (x' - q.1, q.2) * ‖K q.1‖) := hnFd x' q
      _ ≤ C * (E * W (x - q.1, q.2) * ‖K q.1‖) := by
          rw [hshift x x' q]
          gcongr
          exact hWH _ _ hx1
      _ = C * E * (W (x - q.1, q.2) * ‖K q.1‖) := by ring
  have hfd : fderiv ℝ (vlasovForce K g) = fun x => ∫ q : Phase d, Fd x q :=
    funext fun x => (hDer x).fderiv
  have hint_le : ∀ x, ∫ q : Phase d, C * (W (x - q.1, q.2) * ‖K q.1‖) ≤ C * M := fun x => by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hMint u x).2 hC
  have hFb : ∀ x, ‖vlasovForce K g x‖ ≤ C * M := fun x => by
    rw [hF]
    exact (norm_integral_le_of_norm_le ((hMint u x).1.const_mul C)
      (Filter.Eventually.of_forall (hnFi x))).trans (hint_le x)
  have hDFb : ∀ x, ‖∫ q : Phase d, Fd x q‖ ≤ C * M := fun x =>
    (norm_integral_le_of_norm_le ((hMint u x).1.const_mul C)
      (Filter.Eventually.of_forall (hnFd x))).trans (hint_le x)
  -- Lipschitz bound on `∇F`
  have hLip : ∀ x x' : Pos d, dist (∫ q : Phase d, Fd x' q) (∫ q : Phase d, Fd x q) ≤ Cfin * dist x' x := by
    intro x x'
    rw [dist_eq_norm, ← integral_sub (hFdint x') (hFdint x)]
    by_cases hxx : dist x' x ≤ 1
    · have hx1 : ‖x' - x‖ ≤ 1 := by rwa [dist_eq_norm] at hxx
      set h : Phase d := (x' - x, 0) with hh
      have hseg := norm_sub_le_of_ae_fderiv_le volume hgLip (Ψ := fun z => C * W z) hb2' h
      have hq := (hmp x).quasiMeasurePreserving.ae hseg
      have hbd : ∀ᵐ q ∂(volume : Measure (Phase d)), ‖Fd x' q - Fd x q‖ ≤
          C * E * dist x' x * (W (x - q.1, q.2) * ‖K q.1‖) := by
        filter_upwards [hq] with q hqq
        set z : Phase d := (x - q.1, q.2) with hz
        have hM' : ∀ θ ∈ Icc (0 : ℝ) 1, C * W (z + θ • h) ≤ C * E * W z := by
          intro θ hθ
          have e : θ • h = (θ • (x' - x), 0) := by simp [hh]
          have hn : ‖θ • (x' - x)‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg hθ.1]
            nlinarith [hθ.2, norm_nonneg (x' - x)]
          rw [e, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hWH z _ hn) hC
        have hG := hqq (C * E * W z) hM'
        have ezh : z + h = (x' - q.1, q.2) := by rw [hz, hh, ← hshift]
        rw [ezh, hh, norm_mk_zero, show ‖x' - x‖ = dist x' x from (dist_eq_norm x' x).symm] at hG
        have e2 : Fd x' q - Fd x q =
            ((fderiv ℝ g (x' - q.1, q.2)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).smulRight
              (K q.1) -
            ((fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).smulRight (K q.1) := rfl
        rw [e2]
        refine (smulRight_sub_norm_le _ _ _).trans ?_
        rw [← ContinuousLinearMap.sub_comp]
        calc ‖(fderiv ℝ g (x' - q.1, q.2) - fderiv ℝ g z).comp
                (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ * ‖K q.1‖
            ≤ ‖fderiv ℝ g (x' - q.1, q.2) - fderiv ℝ g z‖ * ‖K q.1‖ :=
              mul_le_mul_of_nonneg_right (norm_comp_inl_le _) (norm_nonneg _)
          _ ≤ C * E * W z * dist x' x * ‖K q.1‖ :=
              mul_le_mul_of_nonneg_right hG (norm_nonneg _)
          _ = C * E * dist x' x * (W z * ‖K q.1‖) := by ring
      calc ‖∫ q : Phase d, (Fd x' q - Fd x q)‖
          ≤ ∫ q : Phase d, C * E * dist x' x * (W (x - q.1, q.2) * ‖K q.1‖) :=
            norm_integral_le_of_norm_le ((hMint u x).1.const_mul _) hbd
        _ = C * E * dist x' x * ∫ q : Phase d, W (x - q.1, q.2) * ‖K q.1‖ := integral_const_mul _ _
        _ ≤ C * E * dist x' x * M :=
            mul_le_mul_of_nonneg_left (hMint u x).2 (by positivity)
        _ ≤ Cfin * dist x' x := by
            have : C * E * dist x' x * M = (C * E * M) * dist x' x := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    · have hxx' : 1 < dist x' x := lt_of_not_ge hxx
      calc ‖∫ q : Phase d, (Fd x' q - Fd x q)‖ = ‖(∫ q : Phase d, Fd x' q) - ∫ q : Phase d, Fd x q‖ := by
            rw [integral_sub (hFdint x') (hFdint x)]
        _ ≤ ‖∫ q : Phase d, Fd x' q‖ + ‖∫ q : Phase d, Fd x q‖ := norm_sub_le _ _
        _ ≤ 2 * C * M := by linarith [hDFb x', hDFb x]
        _ ≤ 2 * C * M * dist x' x := le_mul_of_one_le_right (by positivity) hxx'.le
        _ ≤ Cfin * dist x' x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have hLipW : LipschitzWith Cfin.toNNReal (fderiv ℝ (vlasovForce K g)) := by
    rw [hfd]
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [Real.coe_toNNReal _ hCfin0]
    exact hLip x' x
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun x => (hDer x).differentiableAt, hLipW.continuous⟩,
    fun x => ⟨(hFb x).trans (by linarith), ?_⟩, ?_⟩
  · rw [hfd]; exact (hDFb x).trans (by linarith)
  · exact hLipW

end Main

end KineticRiesz.Impl.LaneA.ForceC1
