module

public import KineticRiesz.Impl.LaneB.Glaeser
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# sec:vacuum, node thm:main#score-truncation (eq:regscore, eq:scorebounds, eq:scoretail, l.932-948):
proofs by lane D (reviewer: lane B)

Statements: `Workers/D/candidates_vacuum_v2.lean.txt` (6b603196…), B PASS (EXCESS 0).
Route (l.932-948): all three facts follow from `glaeser` (the transported eq:length witness for
`(f_t, a_t)` with uniform constants and a uniformly Lipschitz `a_t`) together with the class bounds
of `IsWeightedCharSol`:
* `|ℓ| ≤ C/a` on `{f > 0}` (first variation), `ψ(a/b) = 0` on `{a ≤ b}`, `1 - ψ(a/b) = 0` on `{a ≥ 2b}`;
* moments and tails: `σ[b] ≤ min(σ, 1/b)` and `∫ f σ^{5/2} ≤ C`, `∫ f = 1`;
* derivative bounds: product rule where `a > 0` (`ψ` smooth on `(0,∞)`), local vanishing where
  `a < b`; Lipschitz continuity from local Lipschitz continuity and the a.e. derivative bound.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter Topology
open KineticRiesz.LaneC.Sec2 (velScore IsScoreCutoff aAt densAt)
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.Vacuum

variable {d : ℕ}

namespace ScoreBounds

/-! ### 1. Pointwise facts -/

theorem psi_mem {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ψ x ∧ ψ x ≤ 1 := by
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = ψ 0 := (hψ.2.2.1 0 ⟨le_rfl, zero_le_one⟩).symm
      _ ≤ ψ x := hψ.2.1 (mem_Ici.2 le_rfl) hx hx
  · calc ψ x ≤ ψ (max x 2) := hψ.2.1 hx (hx.trans (le_max_left _ _)) (le_max_left x 2)
      _ = 1 := hψ.2.2.2 _ (le_max_right _ _)

theorem sigmaOf_nonneg {a f : Phase d → ℝ} (ha : ∀ z, 0 ≤ a z) (z : Phase d) :
    0 ≤ sigmaOf a f z := by
  unfold sigmaOf
  split_ifs
  · exact inv_nonneg.2 (ha z)
  · exact le_rfl

theorem norm_gradient_le {f : Phase d → ℝ} (hf : Differentiable ℝ f) (z : Phase d) :
    ‖gradient (fun v : Pos d => f (z.1, v)) z.2‖ ≤ ‖fderiv ℝ f z‖ := by
  have h : HasFDerivAt (fun v : Pos d => f (z.1, v))
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) z.2 :=
    (hf z).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  rw [gradient, h.fderiv, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  refine ((fderiv ℝ f z).le_opNorm _).trans (le_of_eq ?_)
  simp [Prod.norm_def]

variable {w f a : Phase d → ℝ} {C : ℝ}

/-- `a |ℓ| ≤ C` on `{f > 0}`. -/
theorem norm_velScore_le (hf : ContDiff ℝ 1 f) (ha : IsLengthWitness w f a C) {z : Phase d}
    (hz : 0 < f z) : a z * ‖velScore f z‖ ≤ C := by
  have h1 := Glaeser.first_variation_le hf ha z hz
  have h2 := norm_gradient_le (hf.differentiable one_ne_zero) z
  have ha0 : 0 ≤ a z := (ha.2.1 z).1
  unfold velScore
  simp only [hz, ↓reduceIte]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz.le)]
  calc a z * ((f z)⁻¹ * ‖gradient (fun v : Pos d => f (z.1, v)) z.2‖)
      ≤ a z * ((f z)⁻¹ * ‖fderiv ℝ f z‖) := by gcongr
    _ = (a z * ‖fderiv ℝ f z‖) / f z := by rw [div_eq_mul_inv]; ring
    _ ≤ C * f z / f z := div_le_div_of_nonneg_right h1 hz.le
    _ = C := by field_simp

/-- `σ[b]^j ≤ (1 + σ^{5/2}) b^{-(j - 5/2)_+}` for `a > 0`, `b > 0`, `j ≥ 0`. -/
theorem rpow_regSigma_le {α b j : ℝ} (hα : 0 < α) (hb : 0 < b) (hj : 0 ≤ j) :
    ((α + b)⁻¹) ^ j ≤ (1 + α⁻¹ ^ (5 / 2 : ℝ)) * b ^ (-(max (j - 5 / 2) 0)) := by
  set x := (α + b)⁻¹ with hxdef
  have hx : 0 < x := inv_pos.2 (by linarith)
  have hxa : x ≤ α⁻¹ := inv_anti₀ hα (by linarith)
  have hxb : x ≤ b⁻¹ := inv_anti₀ hb (by linarith)
  set m := max (j - 5 / 2) 0 with hm
  set n := min j (5 / 2) with hn
  have hjnm : j = n + m := by
    rcases le_total j (5 / 2) with h | h
    · rw [hn, hm, min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [hn, hm, min_eq_right h, max_eq_left (by linarith)]; ring
  have hn0 : 0 ≤ n := le_min hj (by norm_num)
  rw [hjnm, Real.rpow_add hx]
  have h1 : x ^ n ≤ 1 + α⁻¹ ^ (5 / 2 : ℝ) := by
    have hp : 0 ≤ α⁻¹ ^ (5 / 2 : ℝ) := Real.rpow_nonneg (inv_nonneg.2 hα.le) _
    rcases le_total x 1 with h | h
    · linarith [Real.rpow_le_one hx.le h hn0]
    · have e1 : x ^ n ≤ x ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (min_le_right _ _)
      have e2 : x ^ (5 / 2 : ℝ) ≤ α⁻¹ ^ (5 / 2 : ℝ) := Real.rpow_le_rpow hx.le hxa (by norm_num)
      linarith
  have h2 : x ^ m ≤ b ^ (-m) := by
    rw [Real.rpow_neg hb.le, ← Real.inv_rpow hb.le]
    exact Real.rpow_le_rpow hx.le hxb (le_max_right _ _)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hx.le _) (by positivity)

/-- The tail estimate: `y^j ≤ 4 (1+c)² b^{5/2-j} a^{-5/2}` when `a y ≤ c`, `a < 2b`, `j ∈ {1, 2}`. -/
theorem tail_pow_le {α b y c : ℝ} (hα : 0 < α) (hb : 0 < b) (hab : α < 2 * b) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (hay : α * y ≤ c) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    y ^ j ≤ 4 * (1 + c) ^ 2 * b ^ ((5 / 2 : ℝ) - j) * α⁻¹ ^ (5 / 2 : ℝ) := by
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2' : (j : ℝ) ≤ 2 := by exact_mod_cast hj2
  have hyα : y ≤ c * α⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hα]; linarith [mul_comm α y]
  have e1 : y ^ j ≤ (c * α⁻¹) ^ j := pow_le_pow_left₀ hy hyα j
  rw [mul_pow] at e1
  have e2 : c ^ j ≤ (1 + c) ^ 2 :=
    (pow_le_pow_left₀ hc (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj2)
  have e3 : α⁻¹ ^ j = α⁻¹ ^ (5 / 2 : ℝ) * α ^ ((5 / 2 : ℝ) - j) := by
    rw [← Real.rpow_natCast, Real.inv_rpow hα.le, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le,
      ← Real.rpow_neg hα.le, ← Real.rpow_add hα]
    congr 1; ring
  have hexp : 0 ≤ (5 / 2 : ℝ) - j := by linarith
  have e4 : α ^ ((5 / 2 : ℝ) - j) ≤ 4 * b ^ ((5 / 2 : ℝ) - j) := by
    have h22 : (2 : ℝ) ^ ((5 / 2 : ℝ) - j) ≤ 4 := by
      calc (2 : ℝ) ^ ((5 / 2 : ℝ) - j) ≤ 2 ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    calc α ^ ((5 / 2 : ℝ) - j) ≤ (2 * b) ^ ((5 / 2 : ℝ) - j) :=
          Real.rpow_le_rpow hα.le hab.le hexp
      _ = 2 ^ ((5 / 2 : ℝ) - j) * b ^ ((5 / 2 : ℝ) - j) := Real.mul_rpow (by norm_num) hb.le
      _ ≤ 4 * b ^ ((5 / 2 : ℝ) - j) :=
          mul_le_mul_of_nonneg_right h22 (Real.rpow_nonneg hb.le _)
  have hai : 0 ≤ α⁻¹ ^ (5 / 2 : ℝ) := Real.rpow_nonneg (inv_nonneg.2 hα.le) _
  calc y ^ j ≤ c ^ j * α⁻¹ ^ j := e1
    _ ≤ (1 + c) ^ 2 * (α⁻¹ ^ (5 / 2 : ℝ) * (4 * b ^ ((5 / 2 : ℝ) - j))) := by
        rw [e3]
        exact mul_le_mul e2 (mul_le_mul_of_nonneg_left e4 hai) (by positivity) (by positivity)
    _ = _ := by ring

/-! ### 2. Mass -/

theorem lintegral_mass {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ z, ENNReal.ofReal (f t z) = 1 := by
  have h := congrArg (fun μ : Measure (Phase d) => μ univ) (hsol.pushforward t ht)
  have hm : Measurable (Φ t) := (hsol.flow_continuous t ht).measurable
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  refine h.symm.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hf.1.2.1 (ae_of_all _ hf.1.1), hf.1.2.2,
    ENNReal.ofReal_one]

/-! ### 3. The cutoff `ψ` -/

theorem psi_contDiffAt {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 ψ x :=
  (hψ.1.contDiffAt (Ici_mem_nhds hx)).of_le (by simp)

theorem psi_hasDerivAt {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt ψ (deriv ψ x) x :=
  ((psi_contDiffAt hψ hx).differentiableAt one_ne_zero).hasDerivAt

/-- `|ψ'(x)| x ≤ M` on `(0, ∞)`: `ψ' = 0` off `[1, 2]`. -/
theorem psi_deriv_bound {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 < x → |deriv ψ x| * x ≤ M := by
  have hc : ContinuousOn (deriv ψ) (Ioi 0) :=
    (hψ.1.mono Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono fun x (hx : x ∈ Icc (1 : ℝ) 2) => lt_of_lt_of_le one_pos hx.1)
  refine ⟨2 * max M 0, by positivity, fun x hx => ?_⟩
  rcases lt_or_ge x 1 with h1 | h1
  · have he : ψ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hx h1] with y hy
      exact hψ.2.2.1 y ⟨hy.1.le, hy.2.le⟩
    rw [he.deriv_eq, deriv_const, abs_zero, zero_mul]; positivity
  rcases le_or_gt x 2 with h2 | h2
  · have := hM x ⟨h1, h2⟩
    rw [Real.norm_eq_abs] at this
    calc |deriv ψ x| * x ≤ max M 0 * 2 :=
          mul_le_mul (this.trans (le_max_left _ _)) h2 hx.le (le_max_right _ _)
      _ = _ := by ring
  · have he : ψ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h2] with y hy
      exact hψ.2.2.2 y hy.le
    rw [he.deriv_eq, deriv_const, abs_zero, zero_mul]; positivity

theorem psi_deriv_div_le {ψ : ℝ → ℝ} {M : ℝ} (hM : ∀ x, 0 < x → |deriv ψ x| * x ≤ M)
    {α b : ℝ} (hα : 0 < α) (hb : 0 < b) : |deriv ψ (α / b)| * b⁻¹ ≤ M * α⁻¹ := by
  have := hM (α / b) (div_pos hα hb)
  calc |deriv ψ (α / b)| * b⁻¹ = (|deriv ψ (α / b)| * (α / b)) * α⁻¹ := by
        field_simp
    _ ≤ M * α⁻¹ := mul_le_mul_of_nonneg_right this (inv_nonneg.2 hα.le)

/-! ### 4. Lipschitz continuity from an a.e. derivative bound -/

theorem lipschitzWith_of_ae_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Phase d → F} (hG : LocallyLipschitz G) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ z, ‖fderiv ℝ G z‖ ≤ M) : LipschitzWith (Real.toNNReal M) G := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ hM, dist_eq_norm, dist_eq_norm]
  have hae := KineticRiesz.Impl.LaneA.ForceC1.norm_sub_le_of_ae_fderiv_le volume hG
    (Ψ := fun _ => M) h (x - y)
  have hS : ∀ᵐ p ∂(volume : Measure (Phase d)), ‖G (p + (x - y)) - G p‖ ≤ M * ‖x - y‖ := by
    filter_upwards [hae] with p hp
    exact hp M fun _ _ => le_rfl
  have hcont : Continuous fun p => ‖G (p + (x - y)) - G p‖ :=
    ((hG.continuous.comp (continuous_id.add continuous_const)).sub hG.continuous).norm
  have hall : ∀ p, ‖G (p + (x - y)) - G p‖ ≤ M * ‖x - y‖ := by
    intro p
    by_contra hc
    push Not at hc
    have hU : IsOpen {p | M * ‖x - y‖ < ‖G (p + (x - y)) - G p‖} := isOpen_lt continuous_const hcont
    have hpos := hU.measure_pos volume ⟨p, hc⟩
    have hnull : volume {p | M * ‖x - y‖ < ‖G (p + (x - y)) - G p‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hS] with q hq hqU
      exact absurd hq (not_le.2 hqU)
    exact hpos.ne' hnull
  simpa using hall y

/-! ### 5. The regularized score -/

/-- `p ↦ ∇_v` part of a phase-space covector, as a vector (`gradient` of the `v`-section). -/
@[expose] noncomputable def velGradCLM (d : ℕ) : (Phase d →L[ℝ] ℝ) →L[ℝ] Pos d :=
  (InnerProductSpace.toDual ℝ (Pos d)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

theorem velGradCLM_apply (φ : Phase d →L[ℝ] ℝ) :
    velGradCLM d φ = (InnerProductSpace.toDual ℝ (Pos d)).symm
      (φ.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) := rfl

theorem norm_velGradCLM_le : ‖velGradCLM d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
  rw [one_mul, velGradCLM_apply, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  refine (φ.le_opNorm _).trans (le_of_eq ?_)
  simp [Prod.norm_def]

theorem norm_velGradCLM_apply_le (φ : Phase d →L[ℝ] ℝ) : ‖velGradCLM d φ‖ ≤ ‖φ‖ := by
  simpa using (velGradCLM d).le_of_opNorm_le norm_velGradCLM_le φ

theorem gradient_eq_velGradCLM {u : Phase d → ℝ} (hu : Differentiable ℝ u) (z : Phase d) :
    gradient (fun v : Pos d => u (z.1, v)) z.2 = velGradCLM d (fderiv ℝ u z) := by
  have h : HasFDerivAt (fun v : Pos d => u (z.1, v))
      ((fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) z.2 :=
    (hu z).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  rw [gradient, h.fderiv, velGradCLM_apply]

variable {u : Phase d → ℝ} {ψ : ℝ → ℝ} {b : ℝ}

theorem regSigma_pos (ha0 : ∀ z, 0 ≤ a z) (hb : 0 < b) (z : Phase d) : 0 < regSigma b a z :=
  inv_pos.2 (by linarith [ha0 z])

theorem regScore_eq_zero (hψ : IsScoreCutoff ψ) (hb : 0 < b) (ha0 : ∀ z, 0 ≤ a z) {z : Phase d}
    (h : a z < b) : regScore ψ b a u z = 0 := by
  unfold regScore
  rw [hψ.2.2.1 _ ⟨div_nonneg (ha0 z) hb.le, (div_le_one hb).2 h.le⟩, zero_smul]

theorem regScore_eventually_zero (hψ : IsScoreCutoff ψ) (hb : 0 < b) (ha0 : ∀ z, 0 ≤ a z)
    (haC : Continuous a) {z : Phase d} (h : a z < b) :
    regScore ψ b a u =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(isOpen_lt haC continuous_const).mem_nhds h] with y hy
  exact regScore_eq_zero hψ hb ha0 hy

theorem regScore_eq_of_pos (hu : Differentiable ℝ u) {y : Phase d} (hy : 0 < u y) :
    regScore ψ b a u y = (ψ (a y / b) * (u y)⁻¹) • velGradCLM d (fderiv ℝ u y) := by
  unfold regScore velScore
  simp only [hy, ↓reduceIte]
  rw [gradient_eq_velGradCLM hu, smul_smul]

theorem smul_regScore_eq (hu : Differentiable ℝ u) (hnn : ∀ z, 0 ≤ u z) :
    (fun z => u z • regScore ψ b a u z) =
      fun z => ψ (a z / b) • velGradCLM d (fderiv ℝ u z) := by
  funext z
  unfold regScore
  rw [smul_comm, Glaeser.smul_velScore hnn, gradient_eq_velGradCLM hu]

/-- The derivative of `y ↦ ψ(a(y)/b)` where `a z > 0`. -/
theorem hasFDerivAt_psi_comp (hψ : IsScoreCutoff ψ) (hb : 0 < b) {z : Phase d}
    (hz : DifferentiableAt ℝ a z) (hapos : 0 < a z) :
    HasFDerivAt (fun y => ψ (a y / b)) (deriv ψ (a z / b) • (b⁻¹ • fderiv ℝ a z)) z := by
  have h1 : HasFDerivAt (fun y => a y / b) (b⁻¹ • fderiv ℝ a z) z := by
    have := hz.hasFDerivAt.const_mul b⁻¹
    convert this using 2 with y
    rw [div_eq_inv_mul]
  exact (psi_hasDerivAt hψ (div_pos hapos hb)).comp_hasFDerivAt z h1

theorem norm_psi_comp_deriv_le {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, 0 < x → |deriv ψ x| * x ≤ M) (hb : 0 < b)
    {L : ℝ≥0} (haL : LipschitzWith L a) {z : Phase d} (hapos : 0 < a z) :
    ‖deriv ψ (a z / b) • (b⁻¹ • fderiv ℝ a z)‖ ≤ M * (a z)⁻¹ * L := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 hb.le), ← mul_assoc]
  exact mul_le_mul (psi_deriv_div_le hM hapos hb) (norm_fderiv_le_of_lipschitz ℝ haL)
    (norm_nonneg _) (mul_nonneg hM0 (inv_nonneg.2 hapos.le))

/-! ### 6. Algebra for the derivative bounds -/

theorem norm_smul_add_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (X : E →L[ℝ] F) (c' : E →L[ℝ] ℝ) (G : F) :
    ‖c • X + c'.smulRight G‖ ≤ ‖c‖ * ‖X‖ + ‖c'‖ * ‖G‖ :=
  (norm_add_le _ _).trans (le_of_eq (by rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]))

theorem alg4 {α b u n1 n2 r ψv Cg M L : ℝ} (hα : 0 < α) (hb : 0 < b) (hba : b ≤ α) (hu : 0 < u)
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hψ1 : ψv ≤ 1)
    (hr : r ≤ M * α⁻¹ * L) (hCg : 0 ≤ Cg) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hw : α * n1 + α ^ 2 * n2 ≤ Cg * u) :
    ψv * u⁻¹ * n2 + (ψv * ((u ^ 2)⁻¹ * n1) + u⁻¹ * r) * n1 ≤
      4 * (Cg + M * L * Cg + Cg ^ 2) * ((α + b)⁻¹) ^ 2 := by
  have hX : n1 * u⁻¹ ≤ Cg * α⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hu hα]
    nlinarith [mul_nonneg (sq_nonneg α) hn2]
  have hY : n2 * u⁻¹ ≤ Cg * α⁻¹ ^ 2 := by
    rw [← div_eq_mul_inv, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hu (by positivity)]
    nlinarith [mul_nonneg hα.le hn1]
  have hX0 : 0 ≤ n1 * u⁻¹ := mul_nonneg hn1 (inv_nonneg.2 hu.le)
  have hY0 : 0 ≤ n2 * u⁻¹ := mul_nonneg hn2 (inv_nonneg.2 hu.le)
  have hai : α⁻¹ ≤ 2 * (α + b)⁻¹ := by
    have h1 : (2 * α)⁻¹ ≤ (α + b)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    rw [mul_inv] at h1
    linarith
  have hMa : 0 ≤ M * α⁻¹ * L := mul_nonneg (mul_nonneg hM0 (inv_nonneg.2 hα.le)) hL0
  have hK : 0 ≤ Cg + Cg ^ 2 + M * L * Cg := by
    have := mul_nonneg (mul_nonneg hM0 hL0) hCg; nlinarith [sq_nonneg Cg]
  calc ψv * u⁻¹ * n2 + (ψv * ((u ^ 2)⁻¹ * n1) + u⁻¹ * r) * n1
      = ψv * (n2 * u⁻¹) + ψv * (n1 * u⁻¹) ^ 2 + r * (n1 * u⁻¹) := by ring
    _ ≤ 1 * (Cg * α⁻¹ ^ 2) + 1 * (Cg * α⁻¹) ^ 2 + (M * α⁻¹ * L) * (Cg * α⁻¹) :=
        add_le_add (add_le_add (mul_le_mul hψ1 hY hY0 zero_le_one)
          (mul_le_mul hψ1 (pow_le_pow_left₀ hX0 hX 2) (sq_nonneg _) zero_le_one))
          (mul_le_mul hr hX hX0 hMa)
    _ = (Cg + Cg ^ 2 + M * L * Cg) * α⁻¹ ^ 2 := by ring
    _ ≤ (Cg + Cg ^ 2 + M * L * Cg) * (2 * (α + b)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hα.le) hai 2) hK
    _ = _ := by ring

theorem alg6 {α u n1 n2 r ψv Cg Cw M L w : ℝ} (hα : 0 < α) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (hψ1 : ψv ≤ 1) (hr : r ≤ M * α⁻¹ * L) (hn2w : n2 ≤ Cw * w) (h1 : α * n1 ≤ Cg * u)
    (h2 : u ≤ Cg * w * α ^ 2) (hCg : 0 ≤ Cg) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) :
    ψv * n2 + r * n1 ≤ (Cw + M * L * Cg ^ 2) * w := by
  have hn1' : α⁻¹ * n1 ≤ Cg ^ 2 * w := by
    have h3 : n1 ≤ Cg * u / α := by rw [le_div_iff₀ hα]; linarith
    calc α⁻¹ * n1 ≤ α⁻¹ * (Cg * u / α) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hα.le)
      _ = Cg * u / α ^ 2 := by field_simp
      _ ≤ Cg * (Cg * w * α ^ 2) / α ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCg) (sq_nonneg α)
      _ = Cg ^ 2 * w := by field_simp
  have hML : 0 ≤ M * L := mul_nonneg hM0 hL0
  calc ψv * n2 + r * n1 ≤ 1 * (Cw * w) + (M * α⁻¹ * L) * n1 :=
        add_le_add (mul_le_mul hψ1 hn2w hn2 zero_le_one) (mul_le_mul_of_nonneg_right hr hn1)
    _ = Cw * w + M * L * (α⁻¹ * n1) := by ring
    _ ≤ Cw * w + M * L * (Cg ^ 2 * w) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hn1' hML)
    _ = _ := by ring

/-! ### 7. The six clauses of eq:scorebounds -/

variable {w' : Phase d → ℝ} {Cg Cw M : ℝ} {L : ℝ≥0}

theorem clause_norm (hψ : IsScoreCutoff ψ) (hb : 0 < b) (hu : ContDiff ℝ 1 u) (hCg : 0 ≤ Cg)
    (hwit : IsLengthWitness w' u a Cg) (z : Phase d) :
    ‖regScore ψ b a u z‖ ≤ 2 * Cg * regSigma b a z := by
  have ha0 : ∀ z, 0 ≤ a z := fun z => (hwit.2.1 z).1
  have hσ := (regSigma_pos ha0 hb z).le
  by_cases hpos : 0 < u z
  · have hapos : 0 < a z := (hwit.2.2.1 z).2 hpos
    rcases lt_or_ge (a z) b with h | h
    · rw [regScore_eq_zero hψ hb ha0 h, norm_zero]; positivity
    · obtain ⟨h0, h1⟩ := psi_mem hψ (div_nonneg hapos.le hb.le)
      have hv := norm_velScore_le hu hwit hpos
      have hn := norm_nonneg (velScore u z)
      have : ‖velScore u z‖ ≤ 2 * Cg * (a z + b)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
        nlinarith
      unfold regScore
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left hn h1).trans this
  · have : velScore u z = 0 := by unfold velScore; simp only [hpos, ↓reduceIte]
    unfold regScore
    rw [this, smul_zero, norm_zero]; positivity

theorem clause_log (hb : 0 < b) (haL : LipschitzWith L a) (ha0 : ∀ z, 0 ≤ a z) :
    ∀ᵐ z, ‖fderiv ℝ (fun z => Real.log (regSigma b a z)) z‖ ≤ L * regSigma b a z := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have e : (fun z => Real.log (regSigma b a z)) = fun z => -Real.log (a z + b) := by
    funext y; unfold regSigma; rw [Real.log_inv]
  rw [e]
  filter_upwards [haL.ae_differentiableAt (μ := volume)] with z hz
  have hpos : 0 < a z + b := by linarith [ha0 z]
  have hd : HasFDerivAt (fun z => -Real.log (a z + b)) _ z :=
    (((hasFDerivAt_add_const_iff b).2 hz.hasFDerivAt).log hpos.ne').neg
  rw [hd.fderiv, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  unfold regSigma
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ haL) (inv_nonneg.2 hpos.le)

theorem clause_smul_norm (hψ : IsScoreCutoff ψ) (hb : 0 < b) (hu : ContDiff ℝ 1 u)
    (hnn : ∀ z, 0 ≤ u z) (ha0 : ∀ z, 0 ≤ a z) (hDu : ∀ z, ‖fderiv ℝ u z‖ ≤ Cw * w' z)
    (z : Phase d) : ‖u z • regScore ψ b a u z‖ ≤ Cw * w' z := by
  have := congrFun (smul_regScore_eq (ψ := ψ) (b := b) (a := a) (hu.differentiable one_ne_zero) hnn) z
  rw [this, norm_smul, Real.norm_of_nonneg (psi_mem hψ (div_nonneg (ha0 z) hb.le)).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (psi_mem hψ (div_nonneg (ha0 z) hb.le)).2).trans
    ((norm_velGradCLM_apply_le _).trans (hDu z))

theorem norm_velGradCLM_comp_le (A : Phase d →L[ℝ] (Phase d →L[ℝ] ℝ)) :
    ‖(velGradCLM d).comp A‖ ≤ ‖A‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right norm_velGradCLM_le (norm_nonneg A))

theorem clause_deriv (hψ : IsScoreCutoff ψ) (hb : 0 < b) (hM0 : 0 ≤ M)
    (hM : ∀ x, 0 < x → |deriv ψ x| * x ≤ M) (hu : ContDiff ℝ 1 u)
    (huL : LocallyLipschitz (fderiv ℝ u)) (haL : LipschitzWith L a) (hCg : 0 ≤ Cg)
    (hwit : IsLengthWitness w' u a Cg) :
    ∀ᵐ z, ‖fderiv ℝ (regScore ψ b a u) z‖ ≤ 4 * (Cg + M * L * Cg + Cg ^ 2) * regSigma b a z ^ 2 := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hu' := hu.differentiable one_ne_zero
  have ha0 : ∀ z, 0 ≤ a z := fun z => (hwit.2.1 z).1
  have hK : 0 ≤ 4 * (Cg + M * L * Cg + Cg ^ 2) := mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg hCg (mul_nonneg (mul_nonneg hM0 L.2) hCg)) (sq_nonneg Cg))
  filter_upwards [haL.ae_differentiableAt (μ := volume),
    KineticRiesz.Impl.LaneA.ForceC1.ae_differentiableAt_of_locallyLipschitz volume huL,
    hwit.2.2.2.2.1] with z hz1 hz2 hz3
  rcases lt_or_ge (a z) b with h | h
  · rw [(regScore_eventually_zero hψ hb ha0 haL.continuous h).fderiv_eq, fderiv_const_apply,
      norm_zero]
    exact mul_nonneg hK (sq_nonneg _)
  · have hapos : 0 < a z := lt_of_lt_of_le hb h
    have hupos : 0 < u z := (hwit.2.2.1 z).1 hapos
    have hw := hz3 hupos
    have hψa := hasFDerivAt_psi_comp hψ hb hz1 hapos
    have hinv := (hasDerivAt_inv hupos.ne').comp_hasFDerivAt z (hu' z).hasFDerivAt
    have hG : HasFDerivAt (fun y => velGradCLM d (fderiv ℝ u y))
        ((velGradCLM d).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
      (velGradCLM d).hasFDerivAt.comp z hz2.hasFDerivAt
    have hall := (hψa.mul hinv).smul hG
    have heq : regScore ψ b a u =ᶠ[𝓝 z]
        ((fun y => ψ (a y / b)) * ((fun y => y⁻¹) ∘ u)) • fun y => velGradCLM d (fderiv ℝ u y) := by
      filter_upwards [(isOpen_lt continuous_const hu.continuous).mem_nhds hupos] with y hy
      exact regScore_eq_of_pos hu' hy
    rw [heq.fderiv_eq, hall.fderiv]
    refine (norm_smul_add_smulRight_le _ _ _ _).trans ?_
    try simp only [Pi.mul_apply, Function.comp_apply]
    obtain ⟨hψ0, hψ1⟩ := psi_mem hψ (div_nonneg hapos.le hb.le)
    have hr := norm_psi_comp_deriv_le hM0 hM hb haL hapos
    have hX := norm_velGradCLM_comp_le (fderiv ℝ (fderiv ℝ u) z)
    have hGz := norm_velGradCLM_apply_le (fderiv ℝ u z)
    have hu2 : 0 ≤ (u z ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
    have hui : 0 ≤ (u z)⁻¹ := inv_nonneg.2 hupos.le
    have e1 : ‖ψ (a z / b) * (u z)⁻¹‖ = ψ (a z / b) * (u z)⁻¹ :=
      Real.norm_of_nonneg (mul_nonneg hψ0 hui)
    have e2 : ‖ψ (a z / b) • (-(u z ^ 2)⁻¹ • fderiv ℝ u z) +
        (u z)⁻¹ • (deriv ψ (a z / b) • (b⁻¹ • fderiv ℝ a z))‖ ≤
        ψ (a z / b) * ((u z ^ 2)⁻¹ * ‖fderiv ℝ u z‖) +
          (u z)⁻¹ * ‖deriv ψ (a z / b) • (b⁻¹ • fderiv ℝ a z)‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hψ0,
        Real.norm_of_nonneg hu2, Real.norm_of_nonneg hui]
    rw [e1]
    have hR0 : 0 ≤ ψ (a z / b) * ((u z ^ 2)⁻¹ * ‖fderiv ℝ u z‖) +
        (u z)⁻¹ * ‖deriv ψ (a z / b) • (b⁻¹ • fderiv ℝ a z)‖ :=
      add_nonneg (mul_nonneg hψ0 (mul_nonneg hu2 (norm_nonneg _))) (mul_nonneg hui (norm_nonneg _))
    refine (add_le_add (mul_le_mul_of_nonneg_left hX (mul_nonneg hψ0 hui))
      (mul_le_mul e2 hGz (norm_nonneg _) hR0)).trans ?_
    unfold regSigma
    exact alg4 hapos hb h hupos (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ u) z)) hψ1 hr hCg hM0
      L.2 hw

theorem clause_smul_deriv (hψ : IsScoreCutoff ψ) (hb : 0 < b) (hM0 : 0 ≤ M)
    (hM : ∀ x, 0 < x → |deriv ψ x| * x ≤ M) (hu : ContDiff ℝ 1 u) (hnn : ∀ z, 0 ≤ u z)
    (huL : LocallyLipschitz (fderiv ℝ u)) (haL : LipschitzWith L a) (hCg : 0 ≤ Cg) (hCw : 0 ≤ Cw)
    (hwpos : ∀ z, 0 < w' z) (hwit : IsLengthWitness w' u a Cg)
    (hD2u : ∀ᵐ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ Cw * w' z) :
    ∀ᵐ z, ‖fderiv ℝ (fun z => u z • regScore ψ b a u z) z‖ ≤ (Cw + M * L * Cg ^ 2) * w' z := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hu' := hu.differentiable one_ne_zero
  have ha0 : ∀ z, 0 ≤ a z := fun z => (hwit.2.1 z).1
  have hK : 0 ≤ Cw + M * L * Cg ^ 2 :=
    add_nonneg hCw (mul_nonneg (mul_nonneg hM0 L.2) (sq_nonneg Cg))
  rw [smul_regScore_eq hu' hnn]
  filter_upwards [haL.ae_differentiableAt (μ := volume),
    KineticRiesz.Impl.LaneA.ForceC1.ae_differentiableAt_of_locallyLipschitz volume huL,
    hD2u] with z hz1 hz2 hz3
  rcases lt_or_ge (a z) b with h | h
  · have he : (fun y => ψ (a y / b) • velGradCLM d (fderiv ℝ u y)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt haL.continuous continuous_const).mem_nhds h] with y hy
      have hy' : a y < b := hy
      rw [hψ.2.2.1 _ ⟨div_nonneg (ha0 y) hb.le, (div_le_one hb).2 hy'.le⟩, zero_smul]
    rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
    exact mul_nonneg hK (hwpos z).le
  · have hapos : 0 < a z := lt_of_lt_of_le hb h
    have hupos : 0 < u z := (hwit.2.2.1 z).1 hapos
    have hψa := hasFDerivAt_psi_comp hψ hb hz1 hapos
    have hG : HasFDerivAt (fun y => velGradCLM d (fderiv ℝ u y))
        ((velGradCLM d).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
      (velGradCLM d).hasFDerivAt.comp z hz2.hasFDerivAt
    have hall : HasFDerivAt (fun y => ψ (a y / b) • velGradCLM d (fderiv ℝ u y)) _ z := hψa.smul hG
    rw [hall.fderiv]
    refine (norm_smul_add_smulRight_le _ _ _ _).trans ?_
    obtain ⟨hψ0, hψ1⟩ := psi_mem hψ (div_nonneg hapos.le hb.le)
    have hr := norm_psi_comp_deriv_le hM0 hM hb haL hapos
    have hX := norm_velGradCLM_comp_le (fderiv ℝ (fderiv ℝ u) z)
    have hGz := norm_velGradCLM_apply_le (fderiv ℝ u z)
    rw [Real.norm_of_nonneg hψ0]
    refine (add_le_add (mul_le_mul_of_nonneg_left hX hψ0)
      (mul_le_mul_of_nonneg_left hGz (norm_nonneg _))).trans ?_
    exact alg6 hapos (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ u) z)) hψ1 hr hz3
      (Glaeser.first_variation_le hu hwit z hupos) (hwit.2.2.2.1 z hupos) hCg hM0 L.2

theorem regScore_locallyLipschitz (hψ : IsScoreCutoff ψ) (hb : 0 < b) (hu : ContDiff ℝ 1 u)
    (huL : LocallyLipschitz (fderiv ℝ u)) (haL : LipschitzWith L a)
    (hwit : IsLengthWitness w' u a Cg) : LocallyLipschitz (regScore ψ b a u) := by
  have hu' := hu.differentiable one_ne_zero
  have ha0 : ∀ z, 0 ≤ a z := fun z => (hwit.2.1 z).1
  have hul : LocallyLipschitz u := fun x => hu.contDiffAt.exists_lipschitzOnWith
  set T3 : Phase d → ℝ × ℝ × (Phase d →L[ℝ] ℝ) := fun y => (a y, u y, fderiv ℝ u y) with hT3def
  have hT3 : LocallyLipschitz T3 := haL.locallyLipschitz.prodMk (hul.prodMk huL)
  intro z
  rcases lt_or_ge (a z) b with h | h
  · refine ⟨0, {y | a y < b}, (isOpen_lt haL.continuous continuous_const).mem_nhds h, ?_⟩
    intro x hx y hy
    rw [regScore_eq_zero hψ hb ha0 hx, regScore_eq_zero hψ hb ha0 hy, edist_self]
    exact zero_le
  · have hapos : 0 < a z := lt_of_lt_of_le hb h
    have hupos : 0 < u z := (hwit.2.2.1 z).1 hapos
    set Θ : ℝ × ℝ × (Phase d →L[ℝ] ℝ) → Pos d :=
      fun q => (ψ (q.1 / b) * q.2.1⁻¹) • velGradCLM d q.2.2 with hΘdef
    have hΘ : ContDiffAt ℝ 1 Θ (T3 z) := by
      have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × (Phase d →L[ℝ] ℝ) => ψ (q.1 / b)) (T3 z) :=
        (psi_contDiffAt hψ (div_pos hapos hb)).comp (T3 z) (contDiffAt_fst.div_const b)
      have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × (Phase d →L[ℝ] ℝ) => q.2.1⁻¹) (T3 z) :=
        contDiffAt_snd.fst.inv hupos.ne'
      have h3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × (Phase d →L[ℝ] ℝ) => velGradCLM d q.2.2) (T3 z) :=
        ((velGradCLM d).contDiff.comp contDiff_snd.snd).contDiffAt
      exact (h1.mul h2).smul h3
    obtain ⟨K1, s1, hs1, hL1⟩ := hΘ.exists_lipschitzOnWith
    obtain ⟨K2, s2, hs2, hL2⟩ := hT3 z
    refine ⟨K1 * K2, s2 ∩ T3 ⁻¹' s1 ∩ {y | 0 < u y}, ?_, ?_⟩
    · exact inter_mem (inter_mem hs2 (hT3.continuous.continuousAt.preimage_mem_nhds hs1))
        ((isOpen_lt continuous_const hu.continuous).mem_nhds hupos)
    · have hc := hL1.comp (hL2.mono fun y (hy : y ∈ s2 ∩ T3 ⁻¹' s1 ∩ {y | 0 < u y}) => hy.1.1)
        fun y (hy : y ∈ s2 ∩ T3 ⁻¹' s1 ∩ {y | 0 < u y}) => hy.1.2
      intro x hx y hy
      have ex : ∀ p ∈ s2 ∩ T3 ⁻¹' s1 ∩ {y | 0 < u y}, regScore ψ b a u p = (Θ ∘ T3) p :=
        fun p hp => regScore_eq_of_pos hu' hp.2
      rw [ex x hx, ex y hy]
      exact hc hx hy

end ScoreBounds

open ScoreBounds

/-! ### 8. eq:scorebounds (moment clause) -/

theorem scorebounds_moment (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : IsLengthWitness w f₀ a₀ C₀) {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) (j : ℝ) (hj : 0 ≤ j) :
    ∃ Cj : ℝ, ∀ b ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal (regSigma b (aAt a₀ Z t) z ^ j) ∂(densAt f t) ≤
        ENNReal.ofReal (Cj * b ^ (-(max (j - 5 / 2) 0))) := by
  obtain ⟨Cg, L, hG⟩ := glaeser hd hK2 hs hKb hr hw hf ha₀ hT hsol hZ
  refine ⟨1 + max Cg 0, fun b hb t ht => ?_⟩
  obtain ⟨-, hwit, -, -, -, hint, hle⟩ := hG t ht
  set a := aAt a₀ Z t with ha
  have hnn := hsol.nonneg t ht
  have hcont : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hmass := lintegral_mass hf hsol ht
  set m := max (j - 5 / 2) 0 with hm
  have hbm : 0 ≤ b ^ (-m) := Real.rpow_nonneg hb.1.le _
  have hsig : ∀ z, 0 ≤ f t z * sigmaOf a (f t) z ^ (5 / 2 : ℝ) := fun z =>
    mul_nonneg (hnn z) (Real.rpow_nonneg (sigmaOf_nonneg (fun z => (hwit.2.1 z).1) z) _)
  have hpt : ∀ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (regSigma b a z ^ j) ≤
      ENNReal.ofReal (b ^ (-m)) * (ENNReal.ofReal (f t z) +
        ENNReal.ofReal (f t z * sigmaOf a (f t) z ^ (5 / 2 : ℝ))) := by
    intro z
    rcases (hnn z).eq_or_lt with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    · have hapos : 0 < a z := (hwit.2.2.1 z).2 hpos
      rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_add hpos.le (hsig z),
        ← ENNReal.ofReal_mul hbm]
      apply ENNReal.ofReal_le_ofReal
      have := rpow_regSigma_le hapos hb.1 hj
      unfold regSigma sigmaOf
      simp only [hpos, ↓reduceIte]
      calc f t z * (a z + b)⁻¹ ^ j ≤ f t z * ((1 + (a z)⁻¹ ^ (5 / 2 : ℝ)) * b ^ (-m)) :=
            mul_le_mul_of_nonneg_left this hpos.le
        _ = _ := by ring
  have hmeas : Measurable fun z => ENNReal.ofReal (f t z) := hcont.measurable.ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (regSigma b a z ^ j) ∂(densAt f t)
      ≤ ∫⁻ z, ((fun z => ENNReal.ofReal (f t z)) * fun z => ENNReal.ofReal (regSigma b a z ^ j)) z :=
        lintegral_withDensity_le_lintegral_mul _ hmeas _
    _ ≤ ∫⁻ z, ENNReal.ofReal (b ^ (-m)) * (ENNReal.ofReal (f t z) +
        ENNReal.ofReal (f t z * sigmaOf a (f t) z ^ (5 / 2 : ℝ))) := lintegral_mono fun z => hpt z
    _ = ENNReal.ofReal (b ^ (-m)) * ((∫⁻ z, ENNReal.ofReal (f t z)) +
        ∫⁻ z, ENNReal.ofReal (f t z * sigmaOf a (f t) z ^ (5 / 2 : ℝ))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmeas]
    _ ≤ ENNReal.ofReal (b ^ (-m)) * (1 + ENNReal.ofReal (max Cg 0)) := by
        rw [hmass, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hsig)]
        gcongr
        exact hle.trans (le_max_left _ _)
    _ = ENNReal.ofReal ((1 + max Cg 0) * b ^ (-m)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (le_max_right _ _),
          ← ENNReal.ofReal_mul hbm, mul_comm]

/-! ### 9. eq:scoretail -/

theorem scoretail (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : IsLengthWitness w f₀ a₀ C₀) {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ C : ℝ, ∀ b ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ ({1, 2} : Set ℕ),
      ∫⁻ z, ENNReal.ofReal (‖velScore (f t) z - regScore ψ b (aAt a₀ Z t) (f t) z‖ ^ j)
          ∂(densAt f t) ≤ ENNReal.ofReal (C * b ^ ((5 / 2 : ℝ) - j)) := by
  obtain ⟨Cg, L, hG⟩ := glaeser hd hK2 hs hKb hr hw hf ha₀ hT hsol hZ
  set c := max Cg 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  refine ⟨4 * (1 + c) ^ 2 * c, fun b hb t ht j hj => ?_⟩
  have hj' : j = 1 ∨ j = 2 := by simpa using hj
  have hj1 : 1 ≤ j := by rcases hj' with rfl | rfl <;> norm_num
  have hj2 : j ≤ 2 := by rcases hj' with rfl | rfl <;> norm_num
  obtain ⟨-, hwit, -, -, -, hint, hle⟩ := hG t ht
  set a := aAt a₀ Z t with ha
  have hnn := hsol.nonneg t ht
  have hC1 : ContDiff ℝ 1 (f t) := (hsol.regular t ht).1
  set B := 4 * (1 + c) ^ 2 * b ^ ((5 / 2 : ℝ) - j) with hB
  have hB0 : 0 ≤ B := by have := Real.rpow_nonneg hb.1.le ((5 / 2 : ℝ) - j); positivity
  have hsig : ∀ z, 0 ≤ f t z * sigmaOf a (f t) z ^ (5 / 2 : ℝ) := fun z =>
    mul_nonneg (hnn z) (Real.rpow_nonneg (sigmaOf_nonneg (fun z => (hwit.2.1 z).1) z) _)
  have hpt : ∀ z, ENNReal.ofReal (f t z) *
      ENNReal.ofReal (‖velScore (f t) z - regScore ψ b a (f t) z‖ ^ j) ≤
      ENNReal.ofReal B * ENNReal.ofReal (f t z * sigmaOf a (f t) z ^ (5 / 2 : ℝ)) := by
    intro z
    rcases (hnn z).eq_or_lt with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    · have hapos : 0 < a z := (hwit.2.2.1 z).2 hpos
      rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul hB0]
      apply ENNReal.ofReal_le_ofReal
      have hdiff : velScore (f t) z - regScore ψ b a (f t) z =
          (1 - ψ (a z / b)) • velScore (f t) z := by
        unfold regScore; rw [sub_smul, one_smul]
      have hab0 : 0 ≤ a z / b := div_nonneg hapos.le hb.1.le
      obtain ⟨hψ0, hψ1⟩ := psi_mem hψ hab0
      rcases le_or_gt (2 * b) (a z) with h2 | h2
      · have : ψ (a z / b) = 1 := hψ.2.2.2 _ (by rw [le_div_iff₀ hb.1]; linarith)
        rw [hdiff, this, sub_self, zero_smul, norm_zero, zero_pow (by omega), mul_zero]
        exact mul_nonneg hB0 (hsig z)
      · have hy : ‖velScore (f t) z - regScore ψ b a (f t) z‖ ≤ ‖velScore (f t) z‖ := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        have hay : a z * ‖velScore (f t) z - regScore ψ b a (f t) z‖ ≤ c :=
          (mul_le_mul_of_nonneg_left hy hapos.le).trans
            ((norm_velScore_le hC1 hwit hpos).trans (le_max_left _ _))
        have := tail_pow_le hapos hb.1 h2 (norm_nonneg _) hc0 hay hj1 hj2
        unfold sigmaOf
        simp only [hpos, ↓reduceIte]
        calc f t z * ‖velScore (f t) z - regScore ψ b a (f t) z‖ ^ j
            ≤ f t z * (B * (a z)⁻¹ ^ (5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left this hpos.le
          _ = _ := by ring
  have hmeas : Measurable fun z => ENNReal.ofReal (f t z) := hC1.continuous.measurable.ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (‖velScore (f t) z - regScore ψ b a (f t) z‖ ^ j) ∂(densAt f t)
      ≤ ∫⁻ z, ((fun z => ENNReal.ofReal (f t z)) *
          fun z => ENNReal.ofReal (‖velScore (f t) z - regScore ψ b a (f t) z‖ ^ j)) z :=
        lintegral_withDensity_le_lintegral_mul _ hmeas _
    _ ≤ ∫⁻ z, ENNReal.ofReal B * ENNReal.ofReal (f t z * sigmaOf a (f t) z ^ (5 / 2 : ℝ)) :=
        lintegral_mono fun z => hpt z
    _ = ENNReal.ofReal B * ENNReal.ofReal (∫ z, f t z * sigmaOf a (f t) z ^ (5 / 2 : ℝ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hsig)]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal c := by
        gcongr
        exact hle.trans (le_max_left _ _)
    _ = ENNReal.ofReal (4 * (1 + c) ^ 2 * c * b ^ ((5 / 2 : ℝ) - j)) := by
        rw [← ENNReal.ofReal_mul hB0, hB]; ring_nf

/-! ### 10. eq:scorebounds -/

theorem scorebounds (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : IsLengthWitness w f₀ a₀ C₀) {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ C : ℝ, ∀ b ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      let a := aAt a₀ Z t
      (∃ Lb : ℝ≥0, LipschitzWith Lb (regScore ψ b a (f t))) ∧
      (∀ z, ‖regScore ψ b a (f t) z‖ ≤ C * regSigma b a z) ∧
      (∀ᵐ z, ‖fderiv ℝ (fun z => Real.log (regSigma b a z)) z‖ ≤ C * regSigma b a z) ∧
      (∀ᵐ z, ‖fderiv ℝ (regScore ψ b a (f t)) z‖ ≤ C * regSigma b a z ^ 2) ∧
      (∀ z, ‖f t z • regScore ψ b a (f t) z‖ ≤ C * shearWeight w t z) ∧
      (∀ᵐ z, ‖fderiv ℝ (fun z => f t z • regScore ψ b a (f t) z) z‖ ≤ C * shearWeight w t z) := by
  obtain ⟨Cg0, L, hG⟩ := glaeser hd hK2 hs hKb hr hw hf ha₀ hT hsol hZ
  obtain ⟨Cw0, hW⟩ := hsol.weighted
  obtain ⟨M, hM0, hM⟩ := psi_deriv_bound hψ
  set Cg := max Cg0 0 with hCgdef
  set Cw := max Cw0 0 with hCwdef
  have hCg : 0 ≤ Cg := le_max_right _ _
  have hCw : 0 ≤ Cw := le_max_right _ _
  have hL0 : (0 : ℝ) ≤ L := L.2
  have h1 : 0 ≤ M * L * Cg := mul_nonneg (mul_nonneg hM0 hL0) hCg
  have h2 : 0 ≤ M * L * Cg ^ 2 := mul_nonneg (mul_nonneg hM0 hL0) (sq_nonneg Cg)
  have h3 : 0 ≤ Cg ^ 2 := sq_nonneg Cg
  set C := 2 * Cg + L + 4 * (Cg + M * L * Cg + Cg ^ 2) + Cw + (Cw + M * L * Cg ^ 2) with hCdef
  refine ⟨C, fun b hb t ht => ?_⟩
  intro a
  have hb0 : 0 < b := hb.1
  obtain ⟨haL, hwit0, -⟩ := hG t ht
  have hwpos : ∀ z, 0 < shearWeight w t z := fun z => hw.1 _
  have hwit : IsLengthWitness (shearWeight w t) (f t) a Cg :=
    Glaeser.witness_mono hwpos (le_max_left _ _) hwit0
  obtain ⟨-, hWD, hWD2⟩ := hW t ht
  have hDu : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ Cw * shearWeight w t z := fun z =>
    (hWD z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hwpos z).le)
  have hD2u : ∀ᵐ z, ‖fderiv ℝ (fderiv ℝ (f t)) z‖ ≤ Cw * shearWeight w t z := by
    filter_upwards [hWD2] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hwpos z).le)
  obtain ⟨hu, huL⟩ := hsol.regular t ht
  have hnn := hsol.nonneg t ht
  have ha0 : ∀ z, 0 ≤ a z := fun z => (hwit.2.1 z).1
  have hσ : ∀ z, 0 ≤ regSigma b a z := fun z => (regSigma_pos ha0 hb0 z).le
  have hK4 := clause_deriv hψ hb0 hM0 hM hu huL haL hCg hwit
  have hK4' : 0 ≤ 4 * (Cg + M * L * Cg + Cg ^ 2) := by positivity
  refine ⟨?_, fun z => ?_, ?_, ?_, fun z => ?_, ?_⟩
  · -- Lipschitz: local Lipschitz continuity and `‖D ℓ[b]‖ ≤ C₄ σ[b]² ≤ C₄ b⁻²` a.e.
    refine ⟨_, lipschitzWith_of_ae_fderiv_le
      (regScore_locallyLipschitz hψ hb0 hu huL haL hwit)
      (mul_nonneg hK4' (sq_nonneg b⁻¹)) ?_⟩
    filter_upwards [hK4] with z hz
    refine hz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hσ z) ?_ 2) hK4')
    exact inv_anti₀ hb0 (by linarith [ha0 z])
  · exact (clause_norm hψ hb0 hu hCg hwit z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hσ z))
  · filter_upwards [clause_log hb0 haL ha0] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (by linarith) (hσ z))
  · filter_upwards [hK4] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · exact (clause_smul_norm hψ hb0 hu hnn ha0 hDu z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hwpos z).le)
  · filter_upwards [clause_smul_deriv hψ hb0 hM0 hM hu hnn huL haL hCg hCw hwpos hwit hD2u]
      with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (by linarith) (hwpos z).le)

end KineticRiesz.Impl.LaneB.Vacuum
