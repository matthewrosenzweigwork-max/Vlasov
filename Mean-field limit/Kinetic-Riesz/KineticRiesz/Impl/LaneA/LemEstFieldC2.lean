module

public import KineticRiesz.Impl.LaneA.LemEstFlowMP
public import KineticRiesz.Impl.LaneF.GridConv

/-!
# lem:est LE-9a, flow-regularity input (author A): the mean field `F_u` is `C^{1,1}` uniformly

For a comparison flow `Ψ` in `IsCompFlow` with nonnegative data, the field
`F_u(x) = ∑_j ω_j ∫ K_s(x - y.1) dμ_{j,u}(y)` has a derivative `DF_u` with `‖DF_u‖ ≤ C` and
`‖DF_u x - DF_u x'‖ ≤ C ‖x - x'‖`, uniformly in `u ∈ [0, T_*]` (eq:gridconv, l.3990-3995, "moving derivatives
onto the density", applied to the `C²` densities of `IsCompFlow.regular`).

Route. Phase-space form of F's staged `rieszConv_C2`: with `K̃(w) = K_s(w.1)` (locally integrable on phase
space), `∫ K_s(x - y.1) dμ(y) = (K̃ ⋆ μ)(x, 0)` (`densField_eq_conv`), and derivatives move onto `μ`
(`HasCompactSupport.hasFDerivAt_convolution_right`); the sup bounds come from F's `lintegral_phase_kernel_le`.
This avoids the spatial density `ρ = ∫ μ dv`, whose `C²` regularity for a merely `C²` phase density is not staged.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Convolution

namespace KineticRiesz.Impl.LaneA.LemEstFieldC2

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- `K̃(w) = K_s(w.1)` on phase space. -/
noncomputable def kTil (s : ℝ) (w : Phase d) : Pos d := rieszForce s w.1

theorem locallyIntegrable_kTil (hd : 1 ≤ d) (s : ℝ) (hsd : s + 1 < d) :
    LocallyIntegrable (kTil (d := d) s) := by
  have hK := locallyIntegrable_rieszForce hd s hsd
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  have hsub : k ⊆ closedBall (0 : Pos d) R ×ˢ closedBall (0 : Pos d) R := fun z hz => by
    have := hR hz
    rw [mem_closedBall, dist_zero_right] at this
    exact ⟨by rw [mem_closedBall, dist_zero_right]; exact (norm_fst_le z).trans this,
      by rw [mem_closedBall, dist_zero_right]; exact (norm_snd_le z).trans this⟩
  refine IntegrableOn.mono_set ?_ hsub
  have h1 : IntegrableOn (rieszForce (d := d) s) (closedBall 0 R) :=
    hK.integrableOn_isCompact (isCompact_closedBall 0 R)
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : Pos d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact h1.comp_fst _

theorem phase_isNegInvariant : (volume : Measure (Phase d)).IsNegInvariant := by
  have hnP := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have h := hnP.prod hnP
  refine ⟨?_⟩
  rw [Measure.neg]
  exact h.map_eq

theorem phase_isAddLeftInvariant : (volume : Measure (Phase d)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

attribute [local instance] phase_isNegInvariant phase_isAddLeftInvariant

/-! Shortcut instances for the iterated operator spaces over phase space (instance search otherwise
gives up on `(Phase d →L Phase d →L ℝ) →L (Phase d →L Phase d →L Pos d)`). -/
noncomputable local instance instNACG₁ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
  inferInstance
noncomputable local instance instNS₁ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNACG₂ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instNS₂ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNACG₃ : NormedAddCommGroup (Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNS₃ : NormedSpace ℝ (Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instNACG₄ : NormedAddCommGroup (Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNS₄ : NormedSpace ℝ (Phase d →L[ℝ] ℝ) := inferInstance

/-- The `densMeas` field as a phase-space convolution evaluated at `(x, 0)`. -/
theorem densField_eq_conv (s : ℝ) {g : Phase d → ℝ} (hg : Measurable g) (hnn : ∀ y, 0 ≤ g y)
    (x : Pos d) :
    ∫ y, rieszForce s (x - y.1) ∂(densMeas g) = (kTil s ⋆[smulBil d, volume] g) (x, 0) := by
  rw [integral_densMeas_kernel hg, convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [max_eq_left (hnn y), smulBil, kTil, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply, Prod.fst_sub]

/-- Sup bound for a phase-space convolution with `K̃`. -/
theorem norm_kTilConv_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (L' : Pos d →L[ℝ] E' →L[ℝ] F') {h : Phase d → E'} {A R : ℝ}
    (hA : ∀ y, ‖h y‖ ≤ A) (hR : ∀ y, h y ≠ 0 → ‖y‖ ≤ R) (p : Phase d) :
    ‖(kTil s ⋆[L', volume] h) p‖ ≤ ‖L'‖ * (A * fieldConst d s R) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hc0 := fieldConst_nonneg hsd R
  rw [convolution_eq_swap]
  have hpt : ∀ t : Phase d, ‖L' (kTil s (p - t)) (h t)‖ ≤
      ‖L'‖ * (‖h t‖ * ‖rieszForce s (p.1 - t.1)‖) := fun t => by
    have e : kTil s (p - t) = rieszForce s (p.1 - t.1) := rfl
    rw [e]
    calc ‖L' (rieszForce s (p.1 - t.1)) (h t)‖ ≤ ‖L'‖ * ‖rieszForce s (p.1 - t.1)‖ * ‖h t‖ :=
          L'.le_opNorm₂ _ _
      _ = ‖L'‖ * (‖h t‖ * ‖rieszForce s (p.1 - t.1)‖) := by ring
  have key := lintegral_phase_kernel_le hd hs hsd (g := fun y => ‖h y‖) (A := A) (R := R)
    (fun y => by rw [abs_norm]; exact hA y)
    (fun y hy => hR y (fun h0 => hy (by rw [h0, norm_zero]))) p.1
  have hle : ∫⁻ t, ENNReal.ofReal ‖L' (kTil s (p - t)) (h t)‖ ≤
      ENNReal.ofReal (‖L'‖ * (A * fieldConst d s R)) := by
    calc ∫⁻ t, ENNReal.ofReal ‖L' (kTil s (p - t)) (h t)‖
        ≤ ∫⁻ t, ENNReal.ofReal ‖L'‖ * ENNReal.ofReal (|‖h t‖| * ‖rieszForce s (p.1 - t.1)‖) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul L'.opNorm_nonneg, abs_norm]
          exact ENNReal.ofReal_le_ofReal (hpt t)
      _ = ENNReal.ofReal ‖L'‖ * ∫⁻ t, ENNReal.ofReal (|‖h t‖| * ‖rieszForce s (p.1 - t.1)‖) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ‖L'‖ * ENNReal.ofReal (A * fieldConst d s R) := by gcongr
      _ = ENNReal.ofReal (‖L'‖ * (A * fieldConst d s R)) := by
          rw [ENNReal.ofReal_mul L'.opNorm_nonneg]
  exact (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg L'.opNorm_nonneg (mul_nonneg hA0 hc0)) hle)

/-- **Phase-space eq:gridconv, `C^{1,1}` form.** For `g ∈ C²` supported in `‖y‖ ≤ R` with derivatives
through order two bounded by `B`, `K̃ ⋆ g` is bounded by `c = B c_R`, has a derivative bounded by `c`,
and the derivative is `c`-Lipschitz. -/
theorem kTilConv_C11 (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) {g : Phase d → ℝ}
    (hg : ContDiff ℝ 2 g) {B R : ℝ} (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R)
    (hB : ∀ k ≤ 2, ∀ y, ‖iteratedFDeriv ℝ k g y‖ ≤ B) :
    ∃ DG : Phase d → (Phase d →L[ℝ] Pos d),
      (∀ p, ‖(kTil s ⋆[smulBil d, volume] g) p‖ ≤ B * fieldConst d s R) ∧
      (∀ p, HasFDerivAt (kTil s ⋆[smulBil d, volume] g) (DG p) p) ∧
      (∀ p, ‖DG p‖ ≤ B * fieldConst d s R) ∧
      ∀ p q, ‖DG p - DG q‖ ≤ (B * fieldConst d s R) * ‖p - q‖ := by
  have hK := locallyIntegrable_kTil hd s hsd
  have hts : tsupport g ⊆ closedBall 0 R :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (hR y hy)) isClosed_closedBall
  have hcg : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hts
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hcg1 : HasCompactSupport (fderiv ℝ g) := hcg.fderiv (𝕜 := ℝ)
  let L1 : Pos d →L[ℝ] (Phase d →L[ℝ] ℝ) →L[ℝ] (Phase d →L[ℝ] Pos d) :=
    ContinuousLinearMap.precompR (Phase d) (smulBil d)
  let L2 : Pos d →L[ℝ] (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) →L[ℝ] (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
    ContinuousLinearMap.precompR (Phase d) L1
  have hL1 : ‖L1‖ ≤ 1 :=
    (ContinuousLinearMap.norm_precompR_le (Phase d) (smulBil d)).trans norm_smulBil_le
  have hL2 : ‖L2‖ ≤ 1 := (ContinuousLinearMap.norm_precompR_le (Phase d) L1).trans hL1
  have hR1 : ∀ y, fderiv ℝ g y ≠ 0 → ‖y‖ ≤ R := fun y hy =>
    mem_closedBall_zero_iff.1 (hts (support_fderiv_subset ℝ hy))
  have hR2 : ∀ y, fderiv ℝ (fderiv ℝ g) y ≠ 0 → ‖y‖ ≤ R := fun y hy =>
    mem_closedBall_zero_iff.1 (hts (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ hy)))
  have hB0 : ∀ y, ‖g y‖ ≤ B := fun y => by
    have := hB 0 (by norm_num) y; rwa [norm_iteratedFDeriv_zero] at this
  have hB1 : ∀ y, ‖fderiv ℝ g y‖ ≤ B := fun y => by
    have := hB 1 (by norm_num) y; rwa [norm_iteratedFDeriv_one] at this
  have hB2 : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B := fun y => by
    have := hB 2 (by norm_num) y
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have hc0 := fieldConst_nonneg hsd R
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB0 0)
  have hF1 : ∀ p, HasFDerivAt (kTil s ⋆[smulBil d, volume] g)
      ((kTil s ⋆[L1, volume] fderiv ℝ g) p) p := fun p =>
    hcg.hasFDerivAt_convolution_right (smulBil d) hK hg1 p
  have hF2 : ∀ p, HasFDerivAt (kTil s ⋆[L1, volume] fderiv ℝ g)
      ((kTil s ⋆[L2, volume] fderiv ℝ (fderiv ℝ g)) p) p := fun p =>
    hcg1.hasFDerivAt_convolution_right L1 hK hdg p
  have bnd : ∀ {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] (L' : Pos d →L[ℝ] E' →L[ℝ] F'), ‖L'‖ ≤ 1 → ∀ (h : Phase d → E'),
      (∀ y, ‖h y‖ ≤ B) → (∀ y, h y ≠ 0 → ‖y‖ ≤ R) → ∀ p,
      ‖(kTil s ⋆[L', volume] h) p‖ ≤ B * fieldConst d s R := by
    intro E' F' _ _ _ _ L' hL' h hA hR' p
    refine (norm_kTilConv_le hd hs hsd L' hA hR' p).trans ?_
    calc ‖L'‖ * (B * fieldConst d s R) ≤ 1 * (B * fieldConst d s R) := by gcongr
      _ = _ := one_mul _
  refine ⟨kTil s ⋆[L1, volume] fderiv ℝ g, bnd (smulBil d) norm_smulBil_le g hB0 hR, hF1,
    bnd L1 hL1 _ hB1 hR1, fun p q => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hF2 x).hasFDerivWithinAt) (fun x _ => bnd L2 hL2 _ hB2 hR2 x)
    (mem_univ q) (mem_univ p)

end KineticRiesz.Impl.LaneA.LemEstFieldC2
