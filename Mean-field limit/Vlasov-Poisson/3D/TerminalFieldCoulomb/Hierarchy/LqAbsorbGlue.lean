import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierCompose
import TerminalFieldCoulomb.Hierarchy.LevelFluxBounds
import TerminalFieldCoulomb.Hierarchy.NormAbsorb
import TerminalFieldCoulomb.Hierarchy.LqFluxMeas

/-!
# Minkowski and integrability glue: `lq_rhs_le` to `LqAbsorbedData` (A43(b,c), A47(iii);
`cmp_norm_ineq`, the corresponding source passage, eq:allflux)

* `lqAbsorbedData_of_split`: abstract glue. For `F ≥ 0` in `L^q`, `Lᵢ = PJᵢ + PCᵢ` with
  `PJᵢ ∈ L^q`, `‖PCᵢ‖ ≤ 2bF` a.e., and `S = S₁ + S₂ + S₃` with `S_j ∈ L^q`, the right side `R` of
  the `L^q` identity gives `LqAbsorbedData` with `ℓᵢ = ‖PJᵢ + PCᵢ‖_q ≤ ‖PJᵢ‖_q + ‖PCᵢ‖_q`,
  `‖PCᵢ‖_q ≤ 2bM`, `σ = ‖S‖_q ≤ ∑ ‖S_j‖_q`.
* `lqAbsorbedData_of_split_weight`: the same with `c_β = (8(2 + M_E²) + 64ν)k`, `c_p = 64k`, and
  `C_d = 8(2 + M_E²) + 104` (`weight_consts_le`). At `k = 0` this is `c_β + c_p/2 ≤ 0` (A47(iii)).
* `memLp_fluxJ_level`, `memLp_srcS1_level`, `memLp_srcS2_level`, `memLp_srcS3_level`: the
  `L^q` membership behind the registered eq:allflux bounds (exported from the same `eLpNorm`
  chain as `lq_fluxJ_le`, …).
* `lqAbsorbedData_level`: the concrete per-time instantiation for the marked fluxes
  `J, C(u), S₁, S₂, S₃(u)` with `M_j = levelNormQ^{1/q}`.
* `integrable_sigmaW`, `velSupA1`, `velLpD`, `lintegral_velGrad_le_velLpD`: the time-dependent
  `A₁(u) = sup|∇_u w(u)|` and `D(u) = ‖∇_u w(u)‖_{L^p(σ)}` satisfying the eq:allflux hypotheses.
-/

namespace TerminalFieldCoulomb.Hierarchy

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

section Glue

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

theorem integrable_norm_rpow_of_memLp {E : Type*} [NormedAddCommGroup E] {f : α → E} {q : ℝ}
    (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) μ) : Integrable (fun x => ‖f x‖ ^ q) μ := by
  have := hf.integrable_norm_rpow (by simpa using hq) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hq.le] using this

theorem memLp_of_integrable_rpow {E : Type*} [NormedAddCommGroup E] {f : α → E} {q : ℝ}
    (hq : 0 < q) (hfm : AEStronglyMeasurable f μ) (hf : Integrable (fun x => ‖f x‖ ^ q) μ) :
    MemLp f (ENNReal.ofReal q) μ := by
  refine (integrable_norm_rpow_iff hfm (by simpa using hq) ENNReal.ofReal_ne_top).1 ?_
  rwa [ENNReal.toReal_ofReal hq.le]

theorem memLp_of_eLpNorm_le_mul {β E F : Type*} [MeasurableSpace β] {ν : Measure β}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : β → F} {q C : ℝ} (hq : 0 < q)
    (hgm : AEStronglyMeasurable g ν) (hg : Integrable (fun x => ‖g x‖ ^ q) ν)
    (h : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) ν) :
    MemLp f (ENNReal.ofReal q) μ := by
  have hgL : eLpNorm g (ENNReal.ofReal q) ν < ⊤ := memLp_of_integrable_rpow hq hgm hg
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgL)

theorem lqNorm_nonneg {E : Type*} [NormedAddCommGroup E] (f : α → E) (q : ℝ) :
    0 ≤ (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

/-- **From the `lq_rhs_le` instantiation to `LqAbsorbedData`** (the corresponding source passage). -/
theorem lqAbsorbedData_of_split {F : α → ℝ} {gF p PJ PC : Fin k → α → V} {β S1 S2 S3 : α → ℝ}
    {N : ℕ} {q ν κ Cd CJ CS1 CS2 cβ cp b A1 D M1 M2 : ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hFm : AEStronglyMeasurable F μ) (hq : 2 < q) (hν : 0 < ν)
    (hFq : Integrable (fun x => F x ^ q) μ) (hβ : ∀ x, β x ≤ cβ)
    (hcp : ∀ x, ∑ i, ‖p i x‖ ^ 2 ≤ cp)
    (hJ : ∀ i, MemLp (PJ i) (ENNReal.ofReal q) μ) (hCm : ∀ i, AEStronglyMeasurable (PC i) μ)
    (hC : ∀ i, ∀ᵐ x ∂μ, ‖PC i x‖ ≤ 2 * b * F x) (hb : 0 ≤ b)
    (hS1 : MemLp S1 (ENNReal.ofReal q) μ) (hS2 : MemLp S2 (ENNReal.ofReal q) μ)
    (hS3 : MemLp S3 (ENNReal.ofReal q) μ)
    (hI1 : Integrable (fun x => F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) μ)
    (hI2 : Integrable (fun x => F x ^ q * β x) μ)
    (hI3 : ∀ i, Integrable (fun x => (q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
      F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) μ)
    (hI4 : Integrable (fun x => F x ^ (q - 1) * (S1 x + S2 x + S3 x)) μ)
    (hcd : cβ + cp / 2 + 8 * k ≤ Cd * k)
    (hJb : ∀ i, (∫ x, ‖PJ i x‖ ^ q ∂μ) ^ (1 / q) ≤ CJ * κ * M1)
    (hS1b : (∫ x, ‖S1 x‖ ^ q ∂μ) ^ (1 / q) ≤ CS1 * k * κ * A1 * M1)
    (hS2b : (∫ x, ‖S2 x‖ ^ q ∂μ) ^ (1 / q) ≤ N * CS2 * κ * D * M2)
    (hS3b : (∫ x, ‖S3 x‖ ^ q ∂μ) ^ (1 / q) ≤ 2 * N * b * D * M1) :
    LqAbsorbedData k N q ν κ Cd CJ CS1 CS2 b A1 D
      (q * (-(ν * (q - 1)) * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ +
        ∫ x, F x ^ q * β x ∂μ +
        ∑ i, ∫ x, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
          F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) ∂μ +
        ∫ x, F x ^ (q - 1) * (S1 x + S2 x + S3 x) ∂μ))
      ((∫ x, F x ^ q ∂μ) ^ (1 / q)) M1 M2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  -- `F ∈ L^q` and the clipped fluxes
  have hFn : Integrable (fun x => ‖F x‖ ^ q) μ :=
    hFq.congr (ae_of_all _ fun x => by simp [Real.norm_eq_abs, abs_of_nonneg (hF0 x)])
  have hFL := memLp_of_integrable_rpow hq0 hFm hFn
  have hFeq : (∫ x, ‖F x‖ ^ q ∂μ) = ∫ x, F x ^ q ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => by simp [Real.norm_eq_abs, abs_of_nonneg (hF0 x)])
  have hCL : ∀ i, MemLp (PC i) (ENNReal.ofReal q) μ := fun i =>
    (hFL.const_mul (2 * b)).of_le (hCm i) (by
      filter_upwards [hC i] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b),
        abs_of_nonneg (hF0 x)]
      exact hx)
  have hLL : ∀ i, MemLp (fun x => PJ i x + PC i x) (ENNReal.ofReal q) μ := fun i =>
    (hJ i).add (hCL i)
  have hSL : MemLp (fun x => S1 x + S2 x + S3 x) (ENNReal.ofReal q) μ := (hS1.add hS2).add hS3
  have hR := lq_rhs_le (gF := gF) (p := p) (L := fun i x => PJ i x + PC i x)
    (S := fun x => S1 x + S2 x + S3 x) hF0 hFm hq hν hFq hβ hcp
    (fun i => (hLL i).aestronglyMeasurable.norm) (fun i => integrable_norm_rpow_of_memLp hq0 (hLL i))
    hSL.aestronglyMeasurable.norm (by simpa [Real.norm_eq_abs] using integrable_norm_rpow_of_memLp hq0 hSL)
    hI1 hI2 hI3 hI4
  set M := (∫ x, F x ^ q ∂μ) ^ (1 / q)
  -- the split `ℓᵢ ≤ aᵢ + 2bM`
  have hCb : ∀ i, (∫ x, ‖PC i x‖ ^ q ∂μ) ^ (1 / q) ≤ 2 * b * M := fun i => by
    have := lqNorm_le_of_ae_le_mul (c := 2 * b) hq0 (by positivity) (hCm i) hFm hFn
      (by filter_upwards [hC i] with x hx; rwa [Real.norm_of_nonneg (hF0 x)])
    rwa [hFeq] at this
  have hℓ : ∀ i, (∫ x, ‖PJ i x + PC i x‖ ^ q ∂μ) ^ (1 / q) ≤
      (∫ x, ‖PJ i x‖ ^ q ∂μ) ^ (1 / q) + 2 * b * M := fun i =>
    (lqNorm_add_le hq1 (hJ i).aestronglyMeasurable (hCm i) (integrable_norm_rpow_of_memLp hq0 (hJ i))
      (integrable_norm_rpow_of_memLp hq0 (hCL i))).trans (by linarith [hCb i])
  -- `σ ≤ ∑ ‖S_j‖_q`
  have hσ : (∫ x, |S1 x + S2 x + S3 x| ^ q ∂μ) ^ (1 / q) ≤
      CS1 * k * κ * A1 * M1 + N * CS2 * κ * D * M2 + 2 * N * b * D * M1 := by
    have e : (∫ x, |S1 x + S2 x + S3 x| ^ q ∂μ) = ∫ x, ‖(S1 x + S2 x) + S3 x‖ ^ q ∂μ := by
      simp [Real.norm_eq_abs]
    rw [e]
    have h12 := lqNorm_add_le hq1 hS1.aestronglyMeasurable hS2.aestronglyMeasurable (integrable_norm_rpow_of_memLp hq0 hS1)
      (integrable_norm_rpow_of_memLp hq0 hS2)
    have h123 := lqNorm_add_le hq1 (hS1.add hS2).aestronglyMeasurable hS3.aestronglyMeasurable
      (integrable_norm_rpow_of_memLp hq0 (hS1.add hS2)) (integrable_norm_rpow_of_memLp hq0 hS3)
    exact h123.trans (by simp only [Pi.add_apply] at h12 ⊢; linarith)
  refine ⟨_, cβ, cp, _, fun i => (∫ x, ‖PJ i x + PC i x‖ ^ q ∂μ) ^ (1 / q),
    fun i => (∫ x, ‖PJ i x‖ ^ q ∂μ) ^ (1 / q), rfl, hR, fun i => ⟨lqNorm_nonneg _ _, hℓ i⟩,
    fun i => ⟨lqNorm_nonneg _ _, hJb i⟩, hcd, hσ⟩

/-- The weight-calculus constants (`weightBracket_le`, `sum_norm_sq_velGrad_logWeight_le`) give
`c_β + c_p/2 + 8k ≤ C_d k` with `C_d = 8(2 + M_E²) + 104` for `ν ≤ 1`. -/
theorem weight_consts_le {ME ν : ℝ} (hν1 : ν ≤ 1) :
    (8 * (2 + ME ^ 2) + 64 * ν) * k + 64 * k / 2 + 8 * k ≤ (8 * (2 + ME ^ 2) + 104) * k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **The glue with the weight-calculus constants** (the corresponding source passage; A47(iii)): with
`β ≤ (8(2 + M_E²) + 64ν) k` (`weightBracket_le`) and `∑|∇_{vᵢ}φ|² ≤ 64k`
(`sum_norm_sq_velGrad_logWeight_le`), `ν ≤ 1`, the data hold with `C_d = 8(2 + M_E²) + 104`.
At `k = 0` (`φ = log P₀ = 0`) the constants are `c_β = c_p = 0`, so `c_β + c_p/2 ≤ 0` is
automatic. -/
theorem lqAbsorbedData_of_split_weight {F : α → ℝ} {gF p PJ PC : Fin k → α → V}
    {β S1 S2 S3 : α → ℝ} {N : ℕ} {q ν κ ME CJ CS1 CS2 b A1 D M1 M2 : ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hFm : AEStronglyMeasurable F μ) (hq : 2 < q) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hFq : Integrable (fun x => F x ^ q) μ)
    (hβ : ∀ x, β x ≤ (8 * (2 + ME ^ 2) + 64 * ν) * k)
    (hcp : ∀ x, ∑ i, ‖p i x‖ ^ 2 ≤ 64 * k)
    (hJ : ∀ i, MemLp (PJ i) (ENNReal.ofReal q) μ) (hCm : ∀ i, AEStronglyMeasurable (PC i) μ)
    (hC : ∀ i, ∀ᵐ x ∂μ, ‖PC i x‖ ≤ 2 * b * F x) (hb : 0 ≤ b)
    (hS1 : MemLp S1 (ENNReal.ofReal q) μ) (hS2 : MemLp S2 (ENNReal.ofReal q) μ)
    (hS3 : MemLp S3 (ENNReal.ofReal q) μ)
    (hI1 : Integrable (fun x => F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) μ)
    (hI2 : Integrable (fun x => F x ^ q * β x) μ)
    (hI3 : ∀ i, Integrable (fun x => (q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
      F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) μ)
    (hI4 : Integrable (fun x => F x ^ (q - 1) * (S1 x + S2 x + S3 x)) μ)
    (hJb : ∀ i, (∫ x, ‖PJ i x‖ ^ q ∂μ) ^ (1 / q) ≤ CJ * κ * M1)
    (hS1b : (∫ x, ‖S1 x‖ ^ q ∂μ) ^ (1 / q) ≤ CS1 * k * κ * A1 * M1)
    (hS2b : (∫ x, ‖S2 x‖ ^ q ∂μ) ^ (1 / q) ≤ N * CS2 * κ * D * M2)
    (hS3b : (∫ x, ‖S3 x‖ ^ q ∂μ) ^ (1 / q) ≤ 2 * N * b * D * M1) :
    LqAbsorbedData k N q ν κ (8 * (2 + ME ^ 2) + 104) CJ CS1 CS2 b A1 D
      (q * (-(ν * (q - 1)) * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ +
        ∫ x, F x ^ q * β x ∂μ +
        ∑ i, ∫ x, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
          F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) ∂μ +
        ∫ x, F x ^ (q - 1) * (S1 x + S2 x + S3 x) ∂μ))
      ((∫ x, F x ^ q ∂μ) ^ (1 / q)) M1 M2 :=
  lqAbsorbedData_of_split hF0 hFm hq hν hFq hβ hcp hJ hCm hC hb hS1 hS2 hS3 hI1 hI2 hI3 hI4
    (by have := weight_consts_le (k := k) (ME := ME) hν1; linarith) hJb hS1b hS2b hS3b

end Glue


/-! ### `MemLp` exports of the eq:allflux chain -/

section MemLpFlux

variable {ψ : Space → ℝ} {ζ a : ℝ} {k m : ℕ} {Gp : Space → ℝ} {p q : ℝ} {w : Phase1 → ℝ}

theorem memLp_fluxJ_succ (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + (m + 1)) → ℝ} (hG : Measurable G)
    (hwm : Measurable w) {Cw : ℝ} (hw : ∀ z, |w z| ≤ Cw)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 1)) Gp Z *
      markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) (i : Fin k) :
    MemLp (fun Z => retWeight (k + (m + 1)) Gp Z • fluxJ ψ ζ a k (m + 1) G w Z i)
      (ENNReal.ofReal q) volume := by
  have hKL := Comparison.zetaKernel_hyp hψ hζ hζa
  have hH1 := measurable_markedMarginalCast (k + 1) m (by omega) hG hwm
  have h := Comparison.flux_J_bound (N := k + (m + 1)) hGp0 hGpm (hζ.trans hζa) hpq hq
    (kLoc ψ ζ a) hKL.1 hKL.2 (fun x => w (WithLp.ofLp x)) (hwm.comp (WithLp.measurable_ofLp _ _))
    (fun z => hw _) (k := k) (by push_cast; linarith) _ (measurable_liftP hH1) i
  have hL : eLpNorm (fun Z : Fin k → Phase1 =>
      retWeight (k + (m + 1)) Gp Z • fluxJ ψ ζ a k (m + 1) G w Z i) (ENNReal.ofReal q) volume =
      eLpNorm (fun Z : Fin k → Phase => Comparison.weightP (k + (m + 1)) Gp Z •
        Comparison.fluxJ (k + (m + 1)) (kLoc ψ ζ a) (fun x => w (WithLp.ofLp x))
          (liftP (markedMarginalCast (k + 1) m (by omega) G w)) i Z) (ENNReal.ofReal q) volume := by
    rw [← eLpNorm_comp_toPhaseN]
    congr 1; funext Z; rw [fluxJ_eq_comparison]; rfl
  rw [← hL, eLpNorm_retWeight_mul] at h
  exact memLp_of_eLpNorm_le_mul (by linarith)
    ((measurable_retWeight hGpm).mul hH1).aestronglyMeasurable hM h

theorem memLp_srcS1_succ (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + (m + 1)) → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) {Cw A1 : ℝ}
    (hw : ∀ z, |w z| ≤ Cw) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 1)) Gp Z *
      markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) :
    MemLp (fun Z => retWeight (k + (m + 1)) Gp Z * srcS1 ψ ζ a k (m + 1) G w Z)
      (ENNReal.ofReal q) volume := by
  have hKL := Comparison.zetaKernel_hyp hψ hζ hζa
  obtain ⟨CK0, -, hCK⟩ := exists_bound_kernelSmooth_sub hψ
  have hKb : ∀ x, ‖kLoc ψ ζ a x‖ ≤ CK0 * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) :=
    fun x => hCK ζ a hζ (hζ.trans hζa) x
  have hH1 := measurable_markedMarginalCast (k + 1) m (by omega) hG hwm
  have hH1i := integrable_markedMarginalCast (k + 1) m (by omega) hG hGi hG0 hwm hw
  have h := Comparison.flux_S1_bound (N := k + (m + 1)) hGp0 hGpm (hζ.trans hζa) hpq hq
    (kLoc ψ ζ a) hKL.1 hKL.2 _ (measurable_velGradVec_ofLp w)
    (fun z => by rw [norm_velGradVec]; exact hDw _) (k := k) (by push_cast; linarith) _
    (measurable_liftP hH1)
  have hae : ∀ᵐ Z : Fin k → Phase1, srcS1 ψ ζ a k (m + 1) G w Z =
      Comparison.fluxS1 (k + (m + 1)) (kLoc ψ ζ a) (fun x => velGradVec w (WithLp.ofLp x))
        (liftP (markedMarginalCast (k + 1) m (by omega) G w)) (toPhaseN k Z) := by
    filter_upwards [ae_integrable_snoc hH1i] with Z hZ
    refine srcS1_eq_comparison G hKL.1 hKb hDw ?_
    simp_rw [markedMarginal1_eq_cast]; exact hZ
  have hL : eLpNorm (fun Z : Fin k → Phase1 =>
      retWeight (k + (m + 1)) Gp Z * srcS1 ψ ζ a k (m + 1) G w Z) (ENNReal.ofReal q) volume =
      eLpNorm (fun Z : Fin k → Phase => Comparison.weightP (k + (m + 1)) Gp Z *
        Comparison.fluxS1 (k + (m + 1)) (kLoc ψ ζ a) (fun x => velGradVec w (WithLp.ofLp x))
          (liftP (markedMarginalCast (k + 1) m (by omega) G w)) Z) (ENNReal.ofReal q) volume := by
    rw [← eLpNorm_comp_toPhaseN]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hae] with Z hZ
    rw [hZ]; rfl
  rw [← hL, eLpNorm_retWeight_mul] at h
  exact memLp_of_eLpNorm_le_mul (by linarith)
    ((measurable_retWeight hGpm).mul hH1).aestronglyMeasurable hM h

theorem memLp_srcS2_succ (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + (m + 2)) → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) {Cw A1 D : ℝ}
    (hw : ∀ z, |w z| ≤ Cw) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 2)) Gp Z *
      markedMarginalCast (k + 2) m (by omega) G w Z‖ ^ q) :
    MemLp (fun Z => retWeight (k + (m + 2)) Gp Z * srcS2 ψ ζ a k (m + 2) G w Z)
      (ENNReal.ofReal q) volume := by
  have hKL := Comparison.zetaKernel_hyp hψ hζ hζa
  obtain ⟨CK0, -, hCK⟩ := exists_bound_kernelSmooth_sub hψ
  have hKb : ∀ x, ‖kLoc ψ ζ a x‖ ≤ CK0 * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) :=
    fun x => hCK ζ a hζ (hζ.trans hζa) x
  have hH2 := measurable_markedMarginalCast (k + 2) m (by omega) hG hwm
  have hH2i := integrable_markedMarginalCast (k + 2) m (by omega) hG hGi hG0 hwm hw
  have h := Comparison.flux_S2_bound (N := k + (m + 2)) hGp0 hGpm (hζ.trans hζa) hpq hq
    (kLoc ψ ζ a) hKL.1 hKL.2 (fun x => w (WithLp.ofLp x)) (hwm.comp (WithLp.measurable_ofLp _ _))
    (fun z => hw _) _
    (measurable_velGradVec_ofLp w) hD (k := k) (by push_cast; linarith) _ (measurable_liftP hH2)
  have hae : ∀ᵐ Z : Fin k → Phase1, srcS2 ψ ζ a k (m + 2) G w Z =
      Comparison.fluxS2 (k + (m + 2)) (kLoc ψ ζ a) (fun x => w (WithLp.ofLp x))
        (fun x => velGradVec w (WithLp.ofLp x))
        (liftP (markedMarginalCast (k + 2) m (by omega) G w)) (toPhaseN k Z) := by
    filter_upwards [ae_integrable_snoc_two hH2i] with Z hZ
    refine srcS2_eq_comparison G hwm hKL.1 hKb hDw hw ?_
    simp_rw [markedMarginal2_eq_cast]; exact hZ
  have hL : eLpNorm (fun Z : Fin k → Phase1 =>
      retWeight (k + (m + 2)) Gp Z * srcS2 ψ ζ a k (m + 2) G w Z) (ENNReal.ofReal q) volume =
      eLpNorm (fun Z : Fin k → Phase => Comparison.weightP (k + (m + 2)) Gp Z *
        Comparison.fluxS2 (k + (m + 2)) (kLoc ψ ζ a) (fun x => w (WithLp.ofLp x))
          (fun x => velGradVec w (WithLp.ofLp x))
          (liftP (markedMarginalCast (k + 2) m (by omega) G w)) Z) (ENNReal.ofReal q) volume := by
    rw [← eLpNorm_comp_toPhaseN]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hae] with Z hZ
    rw [hZ]; rfl
  rw [← hL, eLpNorm_retWeight_mul] at h
  exact memLp_of_eLpNorm_le_mul (by linarith)
    ((measurable_retWeight hGpm).mul hH2).aestronglyMeasurable hM h

theorem memLp_srcS3_succ (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) {G : Existence.PS (k + (m + 1)) → ℝ}
    (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    {b D : ℝ} (hb : 0 ≤ b)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 1)) Gp Z *
      markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q)
    {S3 : (Fin k → Phase1) → ℝ} (hS3m : AEStronglyMeasurable S3)
    (hS3 : ∀ᵐ Z, |S3 Z| ≤ srcS3Bound k b (m + 1) G w Z) :
    MemLp (fun Z => retWeight (k + (m + 1)) Gp Z * S3 Z) (ENNReal.ofReal q) volume := by
  have hH1 := measurable_markedMarginalCast (k + 1) m (by omega) hG hwm
  have h := Comparison.flux_S3_bound (N := k + (m + 1)) hGp0 hGpm hpq hb _
    (measurable_velGradVec_ofLp w) hD (k := k) (by push_cast; linarith) _ (measurable_liftP hH1)
    (liftP (srcS3Bound k b (m + 1) G w)) (measurable_liftP (measurable_srcS3Bound b hG hwm))
    (fun Z => by
      show |srcS3Bound k b (m + 1) G w (fun i => WithLp.ofLp (Z i))| ≤ _
      rw [abs_of_nonneg (srcS3Bound_nonneg hb hG0 hw0 _), integral_fin_one_phase]
      simp only [srcS3Bound, markedMarginal1_eq_cast]
      have e : ∀ z : Phase1, Fin.append Z (fun _ : Fin 1 => WithLp.toLp 2 z) =
          toPhaseN (k + 1) (Fin.snoc (fun i => WithLp.ofLp (Z i)) z) :=
        fun z => append_toPhaseN_one (fun i => WithLp.ofLp (Z i)) z
      simp_rw [e, liftP_toPhaseN, smul_eq_mul, norm_velGradVec]
      refine le_of_eq ?_
      congr 1
      · push_cast; ring
      · exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _))
  rw [eLpNorm_retWeight_mul, eLpNorm_retWeight_mul] at h
  have hmono : eLpNorm (fun Z => retWeight (k + (m + 1)) Gp Z * S3 Z) (ENNReal.ofReal q) volume ≤
      eLpNorm (fun Z => retWeight (k + (m + 1)) Gp Z * srcS3Bound k b (m + 1) G w Z)
        (ENNReal.ofReal q) volume := by
    refine eLpNorm_mono_ae ((measurable_retWeight hGpm).aestronglyMeasurable.mul hS3m) ?_
    filter_upwards [hS3] with Z hZ
    have hP := (Comparison.weightP_pos (N := k + (m + 1)) hGp0 (toPhaseN k Z)).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, retWeight_eq_weightP,
      abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left (hZ.trans (le_abs_self _)) hP
  exact memLp_of_eLpNorm_le_mul (by linarith)
    ((measurable_retWeight hGpm).mul hH1).aestronglyMeasurable hM (hmono.trans h)

/-! Level versions (`G` on `PS (k + m)`, any `m`; zero at the edge levels). -/

theorem memLp_fluxJ_level (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + m) → ℝ} (hG : Measurable G) (hwm : Measurable w) {Cw : ℝ}
    (hw : ∀ z, |w z| ≤ Cw)
    (hM : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q) (i : Fin k) :
    MemLp (fun Z => retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i) (ENNReal.ofReal q)
      volume := by
  cases m with
  | zero => simp [fluxJ]
  | succ m => exact memLp_fluxJ_succ hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw (hM m (by omega)) i

theorem memLp_srcS1_level (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + m) → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) {Cw A1 : ℝ}
    (hw : ∀ z, |w z| ≤ Cw) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hM : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q) :
    MemLp (fun Z => retWeight (k + m) Gp Z * srcS1 ψ ζ a k m G w Z) (ENNReal.ofReal q)
      volume := by
  cases m with
  | zero => simp [srcS1]
  | succ m =>
    exact memLp_srcS1_succ hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw (hM m (by omega))

theorem memLp_srcS2_level (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + m) → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) {Cw A1 D : ℝ}
    (hw : ∀ z, |w z| ≤ Cw) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p)
    (hM : ∀ m' (h : k + 2 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 2) m' h G w Z‖ ^ q) :
    MemLp (fun Z => retWeight (k + m) Gp Z * srcS2 ψ ζ a k m G w Z) (ENNReal.ofReal q)
      volume := by
  match m, G, hG, hGi, hG0, hM with
  | 0, G, _, _, _, _ =>
    simp [srcS2]
  | 1, G, _, _, _, _ =>
    simp [srcS2]
  | m + 2, G, hG, hGi, hG0, hM =>
    exact memLp_srcS2_succ hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hD (hM m (by omega))

theorem memLp_srcS3_level (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) {G : Existence.PS (k + m) → ℝ} (hG : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {b D : ℝ} (hb : 0 ≤ b)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p)
    (hM : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q)
    {S3 : (Fin k → Phase1) → ℝ} (hS3m : AEStronglyMeasurable S3)
    (hS3 : ∀ᵐ Z, |S3 Z| ≤ srcS3Bound k b m G w Z) :
    MemLp (fun Z => retWeight (k + m) Gp Z * S3 Z) (ENNReal.ofReal q) volume := by
  cases m with
  | zero =>
    refine (MemLp.zero : MemLp (0 : (Fin k → Phase1) → ℝ) (ENNReal.ofReal q) volume).ae_eq ?_
    filter_upwards [hS3] with Z hZ
    have : S3 Z = 0 := abs_nonpos_iff.1 (by simpa [srcS3Bound] using hZ)
    simp [this]
  | succ m =>
    exact memLp_srcS3_succ hGp0 hGpm hpq hq hG hG0 hwm hw0 hb hD (hM m (by omega)) hS3m hS3

end MemLpFlux


/-! ### The concrete per-time instantiation -/

section Level

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- The right side `R` of the weighted `L^q` identity in the form of `lq_rhs_le`, with
`Lᵢ = PJᵢ + PCᵢ` and `S = S₁ + S₂ + S₃`. -/
noncomputable def lqRHS {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {k : ℕ} (μ : Measure α) (ν q : ℝ) (F : α → ℝ) (gF p PJ PC : Fin k → α → V)
    (β S1 S2 S3 : α → ℝ) : ℝ :=
  -(ν * (q - 1)) * ∫ x, F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2 ∂μ + ∫ x, F x ^ q * β x ∂μ +
    ∑ i, ∫ x, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
      F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) ∂μ +
    ∫ x, F x ^ (q - 1) * (S1 x + S2 x + S3 x) ∂μ

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {Gp : Space → ℝ} {p q ν ME : ℝ} {k m : ℕ}

/-- **`LqAbsorbedData` at level `k`, time `u`, for the concrete marked fluxes** (the corresponding source passage,
eq:allflux; A43(b,c), A47(iii)). For `G = G(u)` on `PS (k + m)` and the mark `w = w(u)` with
`|w|, ‖Dw‖ ≤ C_w`, `|∇_u w| ≤ A₁ = A₁(u)` and `∫|∇_u w|^p σ ≤ D^p` (`D = D(u)`):
with `F = P_k H_k`, `PJᵢ = P_k Jᵢ`, `PCᵢ = P_k Cᵢ(u)`, `S₁ = P_k S₁`, `S₂ = P_k S₂`,
`S₃ = P_k S₃(u)`, and any `∇F`, `∇_{vᵢ}φ`, bracket `β` with the weight-calculus bounds and the
integrability of the four integrands of `R`, the absorbed data hold with
`C_d = 8(2 + M_E²) + 104`, `C_J = C_flux C_w`, `C_{S1} = C_flux`, `C_{S2} = C_flux C_w`,
`κ = a^{1−3/q}`, `M_j = N_j^{1/q}` (`N_j = levelNormQ`). -/
theorem lqAbsorbedData_level (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (hζa : ζ < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hEc : Continuous (Function.uncurry E))
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : PS (k + m) → ℝ} (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z)
    {Cw A1 D : ℝ} (hw : ∀ z, |w z| ≤ Cw) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ Cw)
    (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D) (u : ℝ)
    (hMk : Integrable fun Z => ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q)
    (hM1 : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q)
    (hM2 : ∀ m' (h : k + 2 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 2) m' h G w Z‖ ^ q)
    {gF pφ : Fin k → (Fin k → Phase1) → Space} {β : (Fin k → Phase1) → ℝ}
    (hβ : ∀ Z, β Z ≤ (8 * (2 + ME ^ 2) + 64 * ν) * k)
    (hcp : ∀ Z, ∑ i, ‖pφ i Z‖ ^ 2 ≤ 64 * k)
    (hI1 : Integrable (fun Z => (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ (q - 2) *
      ∑ i, ‖gF i Z‖ ^ 2))
    (hI2 : Integrable (fun Z => (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q * β Z))
    (hI3 : ∀ i, Integrable (fun Z =>
      (q - 1) * (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ (q - 2) *
        ⟪gF i Z, retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i +
          retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i⟫ +
      (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ (q - 1) *
        ⟪pφ i Z, retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i +
          retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i⟫))
    (hI4 : Integrable (fun Z => (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ (q - 1) *
      (retWeight (k + m) Gp Z * srcS1 ψ ζ a k m G w Z +
        retWeight (k + m) Gp Z * srcS2 ψ ζ a k m G w Z +
        retWeight (k + m) Gp Z * omSource G w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z))) :
    LqAbsorbedData k (k + m) q ν (Comparison.kappa a q) (8 * (2 + ME ^ 2) + 104)
      (Comparison.fluxConst * Cw) Comparison.fluxConst (Comparison.fluxConst * Cw) (b u) A1 D
      (q * lqRHS volume ν q (fun Z => retWeight (k + m) Gp Z * markedMarginal k m G w Z) gF pφ
        (fun i Z => retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i)
        (fun i Z => retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i) β
        (fun Z => retWeight (k + m) Gp Z * srcS1 ψ ζ a k m G w Z)
        (fun Z => retWeight (k + m) Gp Z * srcS2 ψ ζ a k m G w Z)
        (fun Z => retWeight (k + m) Gp Z * omSource G w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z))
      (levelNormQ (k + m) Gp q G w k ^ (1 / q)) (levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q))
      (levelNormQ (k + m) Gp q G w (k + 2) ^ (1 / q)) := by
  have ha : 0 < a := hζ.trans hζa
  have hwm : Measurable w := hwc.measurable
  have hP0 : ∀ Z : Fin k → Phase1, 0 ≤ retWeight (k + m) Gp Z := fun Z =>
    (Comparison.weightP_pos (N := k + m) hGp0 _).le
  have hH0 : ∀ Z, 0 ≤ markedMarginal k m G w Z := markedMarginal_nonneg k m hG0 hw0
  have hF0 : ∀ Z, 0 ≤ retWeight (k + m) Gp Z * markedMarginal k m G w Z := fun Z =>
    mul_nonneg (hP0 Z) (hH0 Z)
  have hFm : Measurable fun Z => retWeight (k + m) Gp Z * markedMarginal k m G w Z :=
    (measurable_retWeight hGpm).mul (measurable_markedMarginal k m hG hwm)
  have hFq : Integrable fun Z => (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q :=
    hMk.congr (ae_of_all _ fun Z => by simp only [Real.norm_of_nonneg (hF0 Z)])
  -- measurability of the clipped terms at the time `u`
  have hpair : Measurable fun Z : Fin k → Phase1 => (u, Z) := measurable_const.prodMk measurable_id
  have hCm : ∀ i, AEStronglyMeasurable
      (fun Z => retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i) volume := fun i =>
    ((measurable_retWeight hGpm).smul ((measurable_fluxC_joint (Gc := fun _ => G)
      (wc := fun _ => w) (sc := fun _ => u) hξ hψ ha hb hbpos hEc continuous_const
      (hG.comp measurable_snd) (hwm.comp measurable_snd) i).comp hpair)).aestronglyMeasurable
  have hS3meas : Measurable fun Z => omSource G w
      (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z :=
    (measurable_omSource_joint (Gc := fun _ => G) (wc := fun _ => w) (sc := fun _ => u) hξ hψ
      ha hb hbpos hEc continuous_const (hG.comp measurable_snd) (hwm.comp measurable_snd)
      (hDwc.comp continuous_snd)).comp hpair
  have hC : ∀ i, ∀ᵐ Z, ‖retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i‖ ≤
      2 * b u * (retWeight (k + m) Gp Z * markedMarginal k m G w Z) := fun i => by
    filter_upwards [norm_fluxC_le_ae (ψ := ψ) (E := E) hξ hGi hG0 hwm hw0 hw (hbpos u) i]
      with Z hZ
    rw [norm_smul, Real.norm_of_nonneg (hP0 Z)]
    calc retWeight (k + m) Gp Z * ‖fluxC ψ ξ a b E u G w Z i‖ ≤
        retWeight (k + m) Gp Z * (2 * b u * markedMarginal k m G w Z) :=
          mul_le_mul_of_nonneg_left hZ (hP0 Z)
      _ = _ := by ring
  have hS3 := abs_omSource_clip_le_ae (ψ := ψ) (a := a) (E := E) hξ hGi hG0 hsym hwm hw0 hw hDwB
    (hbpos u)
  -- levels
  have hMk' : levelNormQ (k + m) Gp q G w k =
      ∫ Z, (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q := by
    rw [levelNormQ_eq (show k + m = k + m from rfl)]
    exact integral_congr_ae (ae_of_all _ fun Z => by
      show ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q = _
      rw [Real.norm_of_nonneg (hF0 Z)])
  rw [hMk']
  refine lqAbsorbedData_of_split_weight (N := k + m) hF0 hFm.aestronglyMeasurable (by linarith)
    hν hν1 hFq hβ hcp
    (fun i => memLp_fluxJ_level hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw hM1 i) hCm hC
    (hbpos u).le
    (memLp_srcS1_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hM1)
    (memLp_srcS2_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hD hM2)
    (memLp_srcS3_level hGp0 hGpm hpq hq hG hG0 hwm hw0 (hbpos u).le hD hM1
      hS3meas.aestronglyMeasurable hS3)
    hI1 hI2 hI3 hI4
    (fun i => lq_fluxJ_level hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw hM1 i)
    (lq_srcS1_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hM1)
    ((lq_srcS2_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hD hD0 hM2).trans_eq
      (by ring))
    (lq_srcS3_level hGp0 hGpm hpq hq hG hG0 hwm hw0 (hbpos u).le hD hD0 hM1
      hS3meas.aestronglyMeasurable hS3)

end Level


/-! ### The weight `σ` and the time-dependent constants -/

/-- `σ(z) = (1 + |z|²)^{−8}` is integrable on the six-dimensional phase space. -/
theorem integrable_sigmaW : Integrable Comparison.sigmaW (volume : Measure Phase) := by
  have hdim : (Module.finrank ℝ Phase : ℝ) < 16 := by
    have : Module.finrank ℝ Phase ≤ 15 := by
      rw [show Module.finrank ℝ Phase = Module.finrank ℝ (Space × Space) from
        (WithLp.linearEquiv 2 ℝ (Space × Space)).finrank_eq, Module.finrank_prod]
      simp [Space]
    exact_mod_cast Nat.lt_succ_of_le this
  refine (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Phase)) hdim).congr
    (ae_of_all _ fun z => ?_)
  simp only [Comparison.sigmaW]
  rw [show (-16 : ℝ) / 2 = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]

/-! ### The time-dependent constants `A₁(u)`, `D(u)` -/

/-- `A₁ = sup_z |∇_u w(z)|`. -/
noncomputable def velSupA1 (w : Phase1 → ℝ) : ℝ := sSup (Set.range (velDerivNorm w))

/-- `D = (∫ |∇_u w|^p σ)^{1/p}` on `Phase`. -/
noncomputable def velLpD (p : ℝ) (w : Phase1 → ℝ) : ℝ :=
  (∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
    ENNReal.ofReal (Comparison.sigmaW z)).toReal ^ (1 / p)

theorem velDerivNorm_le_velSupA1 {w : Phase1 → ℝ} {B : ℝ} (hB : ∀ z, velDerivNorm w z ≤ B)
    (z : Phase1) : velDerivNorm w z ≤ velSupA1 w :=
  le_csSup ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩ ⟨z, rfl⟩

theorem velSupA1_le {w : Phase1 → ℝ} {B : ℝ} (hB : ∀ z, velDerivNorm w z ≤ B) :
    velSupA1 w ≤ B :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hB y)

theorem velLpD_nonneg (p : ℝ) (w : Phase1 → ℝ) : 0 ≤ velLpD p w :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

theorem lintegral_velGrad_lt_top {p : ℝ} (hp : 0 < p) {w : Phase1 → ℝ} {B : ℝ}
    (hB : ∀ z, velDerivNorm w z ≤ B) :
    ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) < ⊤ := by
  have h1 : ∀ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal B ^ p *
        ENNReal.ofReal (Comparison.sigmaW z) := fun z => by
    gcongr
    rw [← ofReal_norm, norm_velGradVec]
    exact ENNReal.ofReal_le_ofReal (hB _)
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_const_mul _ (Comparison.measurable_sigmaW.ennreal_ofReal)]
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top) ?_
  exact integrable_sigmaW.lintegral_lt_top

/-- `D = velLpD p w` satisfies the `hD` hypothesis of eq:allflux. -/
theorem lintegral_velGrad_le_velLpD {p : ℝ} (hp : 0 < p) {w : Phase1 → ℝ} {B : ℝ}
    (hB : ∀ z, velDerivNorm w z ≤ B) :
    ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal (velLpD p w) ^ p := by
  set I := ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z)
  have hI := lintegral_velGrad_lt_top hp hB
  unfold velLpD
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hp.le, one_div,
    Real.rpow_inv_rpow ENNReal.toReal_nonneg hp.ne', ENNReal.ofReal_toReal hI.ne]


end TerminalFieldCoulomb.Hierarchy
