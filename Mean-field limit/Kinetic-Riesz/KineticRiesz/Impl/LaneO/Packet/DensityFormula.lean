module

public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Lane O checked helper: lem:packet S-E2 (`density_formula`), source l.7381 (eq:Yrho)
Author: worker-O (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: Q (independent).
Statement of record: Workers/H/notes/P12_P16_SPLIT.txt item S-E2 ("law of Φ under G dξ dw: Fubini + change of variables in w for fixed ξ
(`integral_image_eq_integral_abs_det_fderiv_smul`), det > 0 by smallness"). `Φ : Phase d → Pos d` is the position map `Y_τ`,
`W` is the inverse of S-E1 (`W (ξ, Φ (ξ, w)) = w`, `Φ (ξ, W (ξ, y)) = y`, `W` is `C^(m-1)`; exactly the corresponding clauses of
`global_inverse`'s conclusion), `G` is `C^∞` with compact support. With
`H y := ∫ ξ, G (ξ, W (ξ, y)) / |det D_wΦ (ξ, W (ξ, y))|`, the conclusion says: `det D_wΦ > 0` everywhere (so `|det| = det`, the source's
display), the integrand is `Integrable` in `ξ` for EVERY `y` (the Bochner integral is genuine), `H` is `Integrable`, and `H` is the density of the
law of `Φ` under `G dξ dw`: `∫_{Φ ⁻¹' A} G = ∫_A H` for every measurable `A` (for `G ≥ 0` this is `(densMeas G).map Φ = volume.withDensity H`).
Hypotheses: those of S-E1 (`CkB (m-1) ε (Φ - (ξ + τ w))`, written inline as in `global_inverse`: `ContDiff` and the order-`0..m-1` bounds by `ε`),
`1/2 ≤ τ < 1`, `ε ≤ ε₀` with `ε₀ = 1/4` (smallness used only for `det > 0`), and `2 ≤ m` (the plan has `m ≥ 8`; `2 ≤ m` is weaker).
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneO.Packet

open MeasureTheory Set KineticRiesz

variable {d : ℕ}

/-- A small perturbation of `τ · id` has positive determinant. -/
theorem det_pos_of_small {τ : ℝ} (N : Pos d →L[ℝ] Pos d) (hN : ‖N‖ < τ) :
    0 < (τ • (1 : Pos d →L[ℝ] Pos d) + N).det := by
  have hτ : 0 < τ := lt_of_le_of_lt (norm_nonneg _) hN
  let f : ℝ → ℝ := fun t => (τ • (1 : Pos d →L[ℝ] Pos d) + t • N).det
  have hfc : Continuous f := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have hf0 : f 0 = τ ^ d := by
    simp [f, ContinuousLinearMap.det]
  have hf0' : 0 < f 0 := by rw [hf0]; positivity
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht h0
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero
      (f := ((τ • (1 : Pos d →L[ℝ] Pos d) + t • N : Pos d →L[ℝ] Pos d) : Pos d →ₗ[ℝ] Pos d)) h0
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (bot_lt_iff_ne_bot.1 hker)
    have hfa : τ • a + t • N a = 0 := by simpa using LinearMap.mem_ker.1 ha
    have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have h1 : τ * ‖a‖ ≤ t * (‖N‖ * ‖a‖) := by
      have : τ • a = -(t • N a) := eq_neg_of_add_eq_zero_left hfa
      calc τ * ‖a‖ = ‖τ • a‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
        _ = ‖t • N a‖ := by rw [this, norm_neg]
        _ = |t| * ‖N a‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ t * (‖N‖ * ‖a‖) := by
            rw [abs_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left (N.le_opNorm a) ht.1
    have h2 : t * (‖N‖ * ‖a‖) ≤ ‖N‖ * ‖a‖ := by
      have := mul_nonneg (norm_nonneg N) hapos.le
      nlinarith [ht.2]
    nlinarith [mul_pos hapos (sub_pos.2 hN)]
  by_contra hneg
  have h1 : f 1 ≤ 0 := by simpa [f] using not_lt.1 hneg
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hfc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨h1, hf0'.le⟩)
  exact hne t ht hft

/-- Fubini and the change of variables `w ↦ Φ (ξ, w)` for fixed `ξ` (abstract form of S-E2). -/
theorem density_core {Φ W : Phase d → Pos d} {G : Phase d → ℝ} {J : Phase d → (Pos d →L[ℝ] Pos d)}
    (hΦ : Continuous Φ) (hW : Continuous W) (hG : Continuous G) (hGs : HasCompactSupport G)
    (hJc : Continuous J) (hJ : ∀ ξ w : Pos d, HasFDerivAt (fun w' => Φ (ξ, w')) (J (ξ, w)) w)
    (hJpos : ∀ p, 0 < (J p).det)
    (hWl : ∀ ξ w : Pos d, W (ξ, Φ (ξ, w)) = w) (hWr : ∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y) :
    (∀ y : Pos d, Integrable (fun ξ => G (ξ, W (ξ, y)) / |(J (ξ, W (ξ, y))).det|)) ∧
    Integrable (fun y => ∫ ξ, G (ξ, W (ξ, y)) / |(J (ξ, W (ξ, y))).det|) ∧
    ∀ A : Set (Pos d), MeasurableSet A →
      ∫ p in Φ ⁻¹' A, G p = ∫ y in A, ∫ ξ, G (ξ, W (ξ, y)) / |(J (ξ, W (ξ, y))).det| := by
  set q : Phase d → ℝ := fun p => G (p.1, W p) / |(J (p.1, W p)).det| with hqdef
  have hUc : Continuous fun p : Phase d => (p.1, W p) := continuous_fst.prodMk hW
  have hq : Continuous q := (hG.comp hUc).div
    (continuous_abs.comp (ContinuousLinearMap.continuous_det.comp (hJc.comp hUc)))
    (fun p => (abs_pos.2 (hJpos _).ne').ne')
  have hinj : ∀ ξ : Pos d, Function.Injective fun w : Pos d => Φ (ξ, w) := fun ξ a b h => by
    have := congrArg (fun y => W (ξ, y)) h
    simpa [hWl] using this
  have hsurj : ∀ ξ : Pos d, Function.Surjective fun w : Pos d => Φ (ξ, w) :=
    fun ξ y => ⟨W (ξ, y), hWr ξ y⟩
  have hψc : ∀ ξ : Pos d, Continuous fun w : Pos d => Φ (ξ, w) :=
    fun ξ => hΦ.comp (continuous_const.prodMk continuous_id)
  have hqψ : ∀ ξ w : Pos d, q (ξ, Φ (ξ, w)) = G (ξ, w) / |(J (ξ, w)).det| := fun ξ w => by
    simp [hqdef, hWl]
  have hlint : ∀ ξ : Pos d, ∫⁻ y, ‖q (ξ, y)‖ₑ = ∫⁻ w, ‖G (ξ, w)‖ₑ := by
    intro ξ
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Pos d))
      (s := univ) (f := fun w => Φ (ξ, w)) (f' := fun w => J (ξ, w)) MeasurableSet.univ
      (fun w _ => (hJ ξ w).hasFDerivWithinAt) (hinj ξ).injOn (fun y => ‖q (ξ, y)‖ₑ)
    rw [image_univ, (hsurj ξ).range_eq, Measure.restrict_univ] at h
    rw [h]
    congr 1
    funext w
    have hD := hJpos (ξ, w)
    simp only [hqψ]
    rw [abs_of_pos hD, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_div, abs_of_pos hD,
      ← ENNReal.ofReal_mul hD.le]
    congr 1
    field_simp
  have hGint : Integrable G := hG.integrable_of_hasCompactSupport hGs
  have hqint : Integrable q (volume.prod volume : Measure (Pos d × Pos d)) := by
    refine ⟨hq.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have e1 : ∫⁻ p, ‖q p‖ₑ ∂(volume.prod volume : Measure (Pos d × Pos d)) =
        ∫⁻ ξ, ∫⁻ y, ‖q (ξ, y)‖ₑ := lintegral_prod _ hq.measurable.enorm.aemeasurable
    have e2 : ∫⁻ p, ‖G p‖ₑ ∂(volume.prod volume : Measure (Pos d × Pos d)) =
        ∫⁻ ξ, ∫⁻ w, ‖G (ξ, w)‖ₑ := lintegral_prod _ hG.measurable.enorm.aemeasurable
    have hGfin : ∫⁻ p, ‖G p‖ₑ ∂(volume.prod volume : Measure (Pos d × Pos d)) < ⊤ := by
      rw [← Measure.volume_eq_prod]; exact hGint.2
    rw [e1]
    simp_rw [hlint]
    rw [← e2]
    exact hGfin
  have hGint' : Integrable G (volume.prod volume : Measure (Pos d × Pos d)) := hGint
  have hpart1 : ∀ y : Pos d, Integrable (fun ξ => q (ξ, y)) := by
    intro y
    have hc : Continuous fun ξ : Pos d => q (ξ, y) := hq.comp (continuous_id.prodMk continuous_const)
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := Prod.fst '' tsupport G) (hGs.isCompact.image continuous_fst) ?_)
    intro ξ hξ
    have : G (ξ, W (ξ, y)) = 0 := by
      by_contra h
      exact hξ ⟨(ξ, W (ξ, y)), subset_tsupport _ (Function.mem_support.2 h), rfl⟩
    simp [hqdef, this]
  refine ⟨hpart1, hqint.integral_prod_right, ?_⟩
  intro A hA
  have hslice : ∀ ξ : Pos d,
      ∫ y in A, q (ξ, y) = ∫ w in (fun w => Φ (ξ, w)) ⁻¹' A, G (ξ, w) := by
    intro ξ
    have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Pos d))
      (s := (fun w => Φ (ξ, w)) ⁻¹' A) (f := fun w => Φ (ξ, w)) (f' := fun w => J (ξ, w))
      ((hψc ξ).measurable hA) (fun w _ => (hJ ξ w).hasFDerivWithinAt) (hinj ξ).injOn
      (fun y => q (ξ, y))
    rw [image_preimage_eq A (hsurj ξ)] at h
    rw [h]
    refine setIntegral_congr_fun ((hψc ξ).measurable hA) (fun w _ => ?_)
    have hD := hJpos (ξ, w)
    simp only [smul_eq_mul]
    rw [hqψ, abs_of_pos hD]
    field_simp
  have hL : ∫ p in Φ ⁻¹' A, G p = ∫ ξ, ∫ w in (fun w => Φ (ξ, w)) ⁻¹' A, G (ξ, w) := by
    rw [← integral_indicator (hΦ.measurable hA), Measure.volume_eq_prod,
      integral_prod _ (hGint'.indicator (hΦ.measurable hA))]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    beta_reduce
    rw [← integral_indicator ((hψc ξ).measurable hA)]
    rfl
  have hR : ∫ y in A, ∫ ξ, q (ξ, y) = ∫ ξ, ∫ y in A, q (ξ, y) := by
    have hF : Integrable (Function.uncurry fun ξ y : Pos d => A.indicator (fun y => q (ξ, y)) y)
        (volume.prod volume : Measure (Pos d × Pos d)) := by
      have h := hqint.indicator (s := {p : Pos d × Pos d | p.2 ∈ A}) (measurable_snd hA)
      refine h.congr (ae_of_all _ ?_)
      intro p
      simp [Set.indicator, Function.uncurry]
    calc ∫ y in A, ∫ ξ, q (ξ, y) = ∫ y, ∫ ξ, A.indicator (fun y => q (ξ, y)) y := by
          rw [← integral_indicator hA]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          by_cases hy : y ∈ A <;> simp [hy]
      _ = ∫ ξ, ∫ y, A.indicator (fun y => q (ξ, y)) y := (integral_integral_swap hF).symm
      _ = ∫ ξ, ∫ y in A, q (ξ, y) := by
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          beta_reduce
          rw [integral_indicator hA]
  rw [hL]
  refine Eq.trans ?_ hR.symm
  exact integral_congr_ae (ae_of_all _ fun ξ => (hslice ξ).symm)

/-- **S-E2 `density_formula`.** See the file header for the reading of the statement. -/
theorem density_formula (m : ℕ) (hm : 2 ≤ m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (τ ε : ℝ), 1 / 2 ≤ τ → τ < 1 → ε ≤ ε₀ → ∀ Φ : Phase d → Pos d,
      ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun p : Phase d => Φ p - (p.1 + τ • p.2)) →
      (∀ j : ℕ, j ≤ m - 1 → ∀ p : Phase d,
        ‖iteratedFDeriv ℝ j (fun p : Phase d => Φ p - (p.1 + τ • p.2)) p‖ ≤ ε) →
      ∀ W : Phase d → Pos d,
        (∀ ξ w : Pos d, W (ξ, Φ (ξ, w)) = w) → (∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y) →
        ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) W →
        ∀ G : Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → HasCompactSupport G →
          (∀ ξ w : Pos d, 0 < (fderiv ℝ (fun w' => Φ (ξ, w')) w).det) ∧
          (∀ y : Pos d, Integrable (fun ξ =>
            G (ξ, W (ξ, y)) / |(fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det|)) ∧
          Integrable (fun y => ∫ ξ,
            G (ξ, W (ξ, y)) / |(fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det|) ∧
          ∀ A : Set (Pos d), MeasurableSet A →
            ∫ p in Φ ⁻¹' A, G p = ∫ y in A, ∫ ξ,
              G (ξ, W (ξ, y)) / |(fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det| := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro τ ε hτ _hτ1 hε Φ hecd heB W hWl hWr hWc G hGc hGs
  have hn : (m - 1 : ℕ) ≠ 0 := by omega
  have hn1 : 1 ≤ m - 1 := by omega
  have hn0 : ((m - 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  set e : Phase d → Pos d := fun p => Φ p - (p.1 + τ • p.2) with he
  have hΦeq : Φ = fun p => e p + (p.1 + τ • p.2) := by
    funext p
    simp [he]
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (heB 0 (Nat.zero_le _) 0)
  have hΦcd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) Φ := by
    rw [hΦeq]
    exact hecd.add (contDiff_fst.add (contDiff_snd.const_smul τ))
  have hΦd : Differentiable ℝ Φ := hΦcd.differentiable hn0
  have hed : Differentiable ℝ e := hecd.differentiable hn0
  have hΦ' : ∀ p : Phase d, HasFDerivAt Φ (fderiv ℝ e p +
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d) + τ • ContinuousLinearMap.snd ℝ (Pos d) (Pos d))) p := by
    intro p
    rw [hΦeq]
    exact (hed p).hasFDerivAt.add ((hasFDerivAt_fst).add ((hasFDerivAt_snd).const_smul τ))
  set J : Phase d → (Pos d →L[ℝ] Pos d) :=
    fun p => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) with hJdef
  have hJ : ∀ ξ w : Pos d, HasFDerivAt (fun w' => Φ (ξ, w')) (J (ξ, w)) w := fun ξ w =>
    (hΦd (ξ, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right ξ w)
  have hJc : Continuous J := (hΦcd.continuous_fderiv hn0).clm_comp continuous_const
  have hJpos : ∀ p : Phase d, 0 < (J p).det := by
    intro p
    set N : Pos d →L[ℝ] Pos d := (fderiv ℝ e p).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) with hNdef
    have hJeq : J p = τ • (1 : Pos d →L[ℝ] Pos d) + N := by
      ext a
      simp [hJdef, hNdef, (hΦ' p).fderiv, add_comm]
    have hN : ‖N‖ ≤ ε := by
      refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun a => ?_
      have h1 : ‖fderiv ℝ e p‖ ≤ ε := by
        rw [← norm_iteratedFDeriv_one]
        exact heB 1 hn1 p
      have h2 : ‖(ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) a‖ = ‖a‖ := by
        simp [Prod.norm_def]
      calc ‖N a‖ = ‖(fderiv ℝ e p) ((ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) a)‖ := rfl
        _ ≤ ‖fderiv ℝ e p‖ * ‖(ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) a‖ :=
            (fderiv ℝ e p).le_opNorm _
        _ ≤ ε * ‖a‖ := by
            rw [h2]
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [hJeq]
    exact det_pos_of_small N (by linarith)
  have hfd : ∀ ξ w : Pos d, fderiv ℝ (fun w' => Φ (ξ, w')) w = J (ξ, w) := fun ξ w => (hJ ξ w).fderiv
  obtain ⟨h1, h2, h3⟩ := density_core hΦcd.continuous hWc.continuous hGc.continuous hGs hJc hJ hJpos hWl hWr
  simp only [hfd]
  exact ⟨fun ξ w => hJpos _, h1, h2, h3⟩

end KineticRiesz.Impl.LaneO.Packet

end
