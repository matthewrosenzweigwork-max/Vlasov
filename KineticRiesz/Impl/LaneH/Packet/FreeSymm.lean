module

public import KineticRiesz.Impl.LaneH.Packet.Trunc

/-! # Lane H checked helpers: lem:packet P27 parts (a), (b) (source l.7616-7620, 7633)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
"Thus one may first truncate the field, then exchange the two free trajectories and average, using oddness of `K_η`."
* `norm_truncConv_sub_field_le` (P27a, "first truncate the field"): uniformly in `x`,
  `‖(ρ ⋆ K_η)(x) - F(x)‖ ≤ C η^{d-s} ‖∇ρ‖∞` with `F = rieszFieldSmooth s f = -g_s ⋆ ∇ρ`, `ρ = spatialDensity f` (from P26).
* `integral_prod_odd_symm` (P27b, "exchange ... and average, using oddness"): for an odd kernel `K`, any bilinear `B`
  and two independent copies, `E B(V, K(X - X')) = ½ E B(V - V', K(X - X'))`.
* `integral_densMeas_truncK`, `tendsto_truncPair_field` (P27c): Fubini `E_f B(V, (ρ⋆K_η)(X)) = E_{f⊗f} B(V, K_η(X-X'))`
  and the limit `η ↓ 0` (uniform field bound from P27a, `∫|V| df < ∞`).
* `tendsto_free_integrand_symm` (P27 assembled): `E_f B(V, F(X)) = ½ lim_{η↓0} E_{f⊗f} B(V - V', K_η(X - X'))`;
  with `B v w = v₁w₁ - v₂w₂` this is the source's free integrand (l.7616-7620). Hypotheses (consumer P28/P29 discharges
  them for the free density at time t): `f ≥ 0` measurable integrable, `∫|v| df < ∞`, `ρ_f ∈ C¹_c`, `F` continuous.
Proof-internal; not a frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Metric Filter Topology KineticRiesz

variable {d : ℕ}

/-- P27b (l.7633): exchange of two independent copies and oddness of the kernel. -/
theorem integral_prod_odd_symm (μ : Measure (Phase d)) [SFinite μ] {K : Pos d → Pos d}
    (hK : ∀ z, K (-z) = -K z) (B : Pos d →L[ℝ] Pos d →L[ℝ] ℝ)
    (hi : Integrable (fun p : Phase d × Phase d => B p.1.2 (K (p.1.1 - p.2.1))) (μ.prod μ)) :
    ∫ p, B p.1.2 (K (p.1.1 - p.2.1)) ∂(μ.prod μ) =
      (1 / 2) * ∫ p, B (p.1.2 - p.2.2) (K (p.1.1 - p.2.1)) ∂(μ.prod μ) := by
  set G : Phase d × Phase d → ℝ := fun p => B p.1.2 (K (p.1.1 - p.2.1)) with hG
  have hsw : ∫ p, G p.swap ∂(μ.prod μ) = ∫ p, G p ∂(μ.prod μ) := integral_prod_swap G
  have hpt : ∀ p : Phase d × Phase d,
      B (p.1.2 - p.2.2) (K (p.1.1 - p.2.1)) = G p + G p.swap := by
    intro p
    simp only [hG, Prod.fst_swap, Prod.snd_swap]
    rw [show p.2.1 - p.1.1 = -(p.1.1 - p.2.1) by abel, hK, map_neg, map_sub,
      sub_apply]
    ring
  have hi' : Integrable (fun p => G p.swap) (μ.prod μ) := hi.swap
  simp only [hpt]
  rw [integral_add hi hi', hsw]
  ring

/-- P27a: the truncated convolution approximates the field uniformly. -/
theorem norm_truncConv_sub_field_le (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Phase d → ℝ, ContDiff ℝ 1 (spatialDensity f) →
      HasCompactSupport (spatialDensity f) →
      ∀ G : ℝ, (∀ y, ‖fderiv ℝ (spatialDensity f) y‖ ≤ G) → ∀ η : ℝ, 0 < η → ∀ x : Pos d,
        ‖(∫ y, spatialDensity f (x - y) • {y : Pos d | η < ‖y‖}.indicator (rieszForce s) y) -
          rieszFieldSmooth s f x‖ ≤ C * η ^ ((d : ℝ) - s) * G := by
  obtain ⟨C, hC0, hC⟩ := trunc_estimate hd hs hsd
  refine ⟨C, hC0, fun f hρ hρc G hG η hη x => ?_⟩
  set ρ := spatialDensity f with hρdef
  have hψ : ContDiff ℝ 1 fun y => ρ (x - y) := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport fun y => ρ (x - y) := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hder : ∀ y, HasFDerivAt (fun y => ρ (x - y)) (-(fderiv ℝ ρ (x - y))) y := by
    intro y
    have h1 := ((hρ.differentiable one_ne_zero) (x - y)).hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_sub x)
    exact h2.congr_fderiv (by ext w; simp)
  have hGψ : ∀ y, ‖fderiv ℝ (fun y => ρ (x - y)) y‖ ≤ G := by
    intro y; rw [(hder y).fderiv, norm_neg]; exact hG _
  have hgrad : ∀ y, gradient (fun y => ρ (x - y)) y = -gradient ρ (x - y) := by
    intro y; unfold gradient; rw [(hder y).fderiv, map_neg]
  have h := hC (fun y => ρ (x - y)) hψ hψc G hGψ η hη
  simp only [hgrad, smul_neg, integral_neg, sub_neg_eq_add] at h
  have e : rieszFieldSmooth s f x = -∫ y, rieszPotential s y • gradient ρ (x - y) := rfl
  rw [e, sub_neg_eq_add]
  exact h

end KineticRiesz.Impl.LaneH.Packet

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Metric Filter Topology KineticRiesz
open scoped NNReal ENNReal

variable {d : ℕ}

theorem measurable_truncK (s η : ℝ) :
    Measurable ({y : Pos d | η < ‖y‖}.indicator (rieszForce s)) :=
  (measurable_rieszForce' s).indicator (measurableSet_lt measurable_const measurable_norm)

theorem norm_truncK_le {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (y : Pos d) :
    ‖{y : Pos d | η < ‖y‖}.indicator (rieszForce s) y‖ ≤ η ^ (-s - 1) := by
  by_cases hy : η < ‖y‖
  · rw [indicator_of_mem (show y ∈ {y : Pos d | η < ‖y‖} from hy)]
    exact norm_rieszForce_le_of_lt hs hη hy
  · rw [indicator_of_notMem (show y ∉ {y : Pos d | η < ‖y‖} from hy), norm_zero]
    positivity

/-- P27c(i): the truncated field of the density, as an integral against `densMeas f`. -/
theorem integral_densMeas_truncK {s η : ℝ} (hs : 0 < s) (hη : 0 < η) {f : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hfm : Measurable f) (hfi : Integrable f) (x : Pos d) :
    ∫ z, {y : Pos d | η < ‖y‖}.indicator (rieszForce s) (x - z.1) ∂(densMeas f) =
      ∫ y, spatialDensity f (x - y) • {y : Pos d | η < ‖y‖}.indicator (rieszForce s) y := by
  set K := {y : Pos d | η < ‖y‖}.indicator (rieszForce (d := d) s) with hKdef
  have hKm : Measurable K := measurable_truncK s η
  have e0 : densMeas f = volume.withDensity fun z => ((f z).toNNReal : ℝ≥0∞) := rfl
  have hfm' : Measurable fun z => (f z).toNNReal := hfm.real_toNNReal
  rw [e0, integral_withDensity_eq_integral_smul hfm']
  have e1 : ∀ z : Phase d, (f z).toNNReal • K (x - z.1) = f z • K (x - z.1) := by
    intro z
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hf0 z)]
  simp only [e1]
  have hint : Integrable (fun z : Phase d => f z • K (x - z.1)) := by
    refine (hfi.mul_const (η ^ (-s - 1))).mono'
      (hfm.smul (hKm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 z)]
    exact mul_le_mul_of_nonneg_left (norm_truncK_le hs hη _) (hf0 z)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have e2 : ∀ x' : Pos d, ∫ v', f (x', v') • K (x - (x', v').1) = spatialDensity f x' • K (x - x') :=
    fun x' => by
      show ∫ v', f (x', v') • K (x - x') = _
      rw [integral_smul_const]; rfl
  simp only [e2]
  have := integral_sub_left_eq_self (fun y => spatialDensity f (x - y) • K y) (volume : Measure (Pos d)) x
  simp only [sub_sub_cancel] at this
  exact this

/-- Integrability of the truncated pair integrand under two independent copies. -/
theorem integrable_truncPair {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (B : Pos d →L[ℝ] Pos d →L[ℝ] ℝ)
    (μ : Measure (Phase d)) [IsFiniteMeasure μ] (hv : Integrable (fun z : Phase d => ‖z.2‖) μ) :
    Integrable (fun p : Phase d × Phase d =>
      B p.1.2 ({y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1))) (μ.prod μ) := by
  refine ((hv.comp_fst μ).mul_const (‖B‖ * η ^ (-s - 1))).mono' ?_
    (Eventually.of_forall fun p => ?_)
  · exact (B.continuous₂.measurable.comp (measurable_fst.snd.prodMk
      ((measurable_truncK s η).comp (measurable_fst.fst.sub measurable_snd.fst)))).aestronglyMeasurable
  · calc ‖B p.1.2 ({y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1))‖
        ≤ ‖B‖ * ‖p.1.2‖ * ‖{y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1)‖ :=
          B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖p.1.2‖ * η ^ (-s - 1) := by
          gcongr; exact norm_truncK_le hs hη _
      _ = ‖p.1.2‖ * (‖B‖ * η ^ (-s - 1)) := by ring

theorem truncK_neg (s η : ℝ) (z : Pos d) :
    {y : Pos d | η < ‖y‖}.indicator (rieszForce s) (-z) =
      -{y : Pos d | η < ‖y‖}.indicator (rieszForce s) z := by
  by_cases hz : η < ‖z‖
  · rw [indicator_of_mem (show -z ∈ {y : Pos d | η < ‖y‖} by
      show η < ‖-z‖; rw [norm_neg]; exact hz),
      indicator_of_mem (show z ∈ {y : Pos d | η < ‖y‖} from hz)]
    simp only [rieszForce, norm_neg, smul_neg]
  · rw [indicator_of_notMem (show -z ∉ {y : Pos d | η < ‖y‖} by
      show ¬ η < ‖-z‖; rw [norm_neg]; exact hz),
      indicator_of_notMem (show z ∉ {y : Pos d | η < ‖y‖} from hz), neg_zero]

/-- P27c: the free integrand is the limit of the truncated two-copy expectations
(l.7616-7633): `E_f B(V, F(X)) = lim_{η↓0} E_{f⊗f} B(V, K_η(X - X'))`. -/
theorem tendsto_truncPair_field (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (B : Pos d →L[ℝ] Pos d →L[ℝ] ℝ) {f : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfm : Measurable f)
    (hfi : Integrable f) (hv : Integrable (fun z : Phase d => ‖z.2‖) (densMeas f))
    (hρ : ContDiff ℝ 1 (spatialDensity f)) (hρc : HasCompactSupport (spatialDensity f))
    (hF : Continuous (rieszFieldSmooth s f)) :
    Tendsto (fun η => ∫ p, B p.1.2 ({y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1))
        ∂((densMeas f).prod (densMeas f))) (𝓝[>] 0)
      (𝓝 (∫ z, B z.2 (rieszFieldSmooth s f z.1) ∂(densMeas f))) := by
  set μ := densMeas f with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  obtain ⟨C, hC0, hC⟩ := norm_truncConv_sub_field_le hd hs hsd
  obtain ⟨G, hG⟩ := (hρc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hρ.continuous_fderiv one_ne_zero)
  set K : ℝ → Pos d → Pos d := fun η => {y : Pos d | η < ‖y‖}.indicator (rieszForce s) with hKdef
  set T : ℝ → Pos d → Pos d := fun η x => ∫ y, spatialDensity f (x - y) • K η y with hTdef
  have hTF : ∀ η, 0 < η → ∀ x, ‖T η x - rieszFieldSmooth s f x‖ ≤ C * η ^ ((d : ℝ) - s) * G :=
    fun η hη x => hC f hρ hρc G hG η hη x
  -- integrability of the pair integrand and Fubini
  have hpair : ∀ η, 0 < η → Integrable
      (fun p : Phase d × Phase d => B p.1.2 (K η (p.1.1 - p.2.1))) (μ.prod μ) := by
    intro η hη
    refine ((hv.comp_fst μ).mul_const (‖B‖ * η ^ (-s - 1))).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · exact (B.continuous₂.measurable.comp (measurable_fst.snd.prodMk
        ((measurable_truncK s η).comp (measurable_fst.fst.sub measurable_snd.fst)))).aestronglyMeasurable
    · calc ‖B p.1.2 (K η (p.1.1 - p.2.1))‖ ≤ ‖B‖ * ‖p.1.2‖ * ‖K η (p.1.1 - p.2.1)‖ :=
            B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * ‖p.1.2‖ * η ^ (-s - 1) := by
            gcongr; exact norm_truncK_le hs hη _
        _ = ‖p.1.2‖ * (‖B‖ * η ^ (-s - 1)) := by ring
  have hIeq : ∀ η, 0 < η → ∫ p, B p.1.2 (K η (p.1.1 - p.2.1)) ∂(μ.prod μ) =
      ∫ z, B z.2 (T η z.1) ∂μ := by
    intro η hη
    rw [integral_prod _ (hpair η hη)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hKi : Integrable (fun z' : Phase d => K η (z.1 - z'.1)) μ :=
      Integrable.of_bound ((measurable_truncK s η).comp
        (measurable_const.sub measurable_fst)).aestronglyMeasurable (η ^ (-s - 1))
        (Eventually.of_forall fun z' => norm_truncK_le hs hη _)
    simp only
    rw [(B z.2).integral_comp_comm hKi, hμ, integral_densMeas_truncK hs hη hf0 hfm hfi]
  have hTi : ∀ η, 0 < η → Integrable (fun z : Phase d => B z.2 (T η z.1)) μ := by
    intro η hη
    have h := (hpair η hη).integral_prod_left
    refine h.congr (Eventually.of_forall fun z => ?_)
    have hKi : Integrable (fun z' : Phase d => K η (z.1 - z'.1)) μ :=
      Integrable.of_bound ((measurable_truncK s η).comp
        (measurable_const.sub measurable_fst)).aestronglyMeasurable (η ^ (-s - 1))
        (Eventually.of_forall fun z' => norm_truncK_le hs hη _)
    simp only
    rw [(B z.2).integral_comp_comm hKi, hμ, integral_densMeas_truncK hs hη hf0 hfm hfi]
  -- the field term is integrable: `‖F‖ ≤ ‖T 1‖ + C G` and `T 1` is bounded
  have hT1 : ∀ x, ‖T 1 x‖ ≤ 1 * μ.real univ := by
    intro x
    have e := integral_densMeas_truncK (d := d) hs one_pos hf0 hfm hfi x
    have e' : T 1 x = ∫ z, K 1 (x - z.1) ∂μ := e.symm
    rw [e']
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => by
      simpa using norm_truncK_le (d := d) hs one_pos (x - z.1))
  have hFi : Integrable (fun z : Phase d => B z.2 (rieszFieldSmooth s f z.1)) μ := by
    refine (hv.mul_const (‖B‖ * (1 * μ.real univ + C * G))).mono'
      (B.continuous₂.measurable.comp (measurable_snd.prodMk
        (hF.measurable.comp measurable_fst))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h1 := hTF 1 one_pos z.1
    rw [Real.one_rpow, mul_one] at h1
    have hFb : ‖rieszFieldSmooth s f z.1‖ ≤ 1 * μ.real univ + C * G := by
      have := norm_sub_norm_le (rieszFieldSmooth s f z.1) (T 1 z.1)
      rw [norm_sub_rev] at this
      linarith [hT1 z.1]
    calc ‖B z.2 (rieszFieldSmooth s f z.1)‖ ≤ ‖B‖ * ‖z.2‖ * ‖rieszFieldSmooth s f z.1‖ :=
          B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖z.2‖ * (1 * μ.real univ + C * G) := by gcongr
      _ = ‖z.2‖ * (‖B‖ * (1 * μ.real univ + C * G)) := by ring
  -- the estimate
  have hest : ∀ η, 0 < η → ‖∫ p, B p.1.2 (K η (p.1.1 - p.2.1)) ∂(μ.prod μ) -
      ∫ z, B z.2 (rieszFieldSmooth s f z.1) ∂μ‖ ≤
        (∫ z, ‖z.2‖ ∂μ) * (‖B‖ * (C * η ^ ((d : ℝ) - s) * G)) := by
    intro η hη
    rw [hIeq η hη, ← integral_sub (hTi η hη) hFi, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hv.mul_const _) (Eventually.of_forall fun z => ?_)
    rw [← map_sub]
    calc ‖B z.2 (T η z.1 - rieszFieldSmooth s f z.1)‖
        ≤ ‖B‖ * ‖z.2‖ * ‖T η z.1 - rieszFieldSmooth s f z.1‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖z.2‖ * (C * η ^ ((d : ℝ) - s) * G) := by gcongr; exact hTF η hη z.1
      _ = ‖z.2‖ * (‖B‖ * (C * η ^ ((d : ℝ) - s) * G)) := by ring
  have hds : 0 < (d : ℝ) - s := by linarith
  have hlim : Tendsto (fun η : ℝ => (∫ z, ‖z.2‖ ∂μ) * (‖B‖ * (C * η ^ ((d : ℝ) - s) * G)))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun η : ℝ => η ^ ((d : ℝ) - s)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 ((d : ℝ) - s) (Or.inr hds.le)).tendsto
      rwa [Real.zero_rpow hds.ne'] at this
    have := ((h0.const_mul C).mul_const G).const_mul ‖B‖ |>.const_mul (∫ z, ‖z.2‖ ∂μ)
    simp only [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun η => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact hest η hη

/-- P27 (source l.7616-7633), assembled: for two independent copies under `f` (the free density at a
fixed time), `E_f B(V, F(X)) = ½ lim_{η↓0} E_{f⊗f} B(V - V', K_η(X - X'))`, `K_η = 1_{|x|>η} K_s`.
With `B v w = v₁w₁ - v₂w₂` this is the source's free integrand `½ lim E[1_{|z|>η}(v₁z₁ - v₂z₂)/|z|^{s+2}]`. -/
theorem tendsto_free_integrand_symm (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (B : Pos d →L[ℝ] Pos d →L[ℝ] ℝ) {f : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfm : Measurable f)
    (hfi : Integrable f) (hv : Integrable (fun z : Phase d => ‖z.2‖) (densMeas f))
    (hρ : ContDiff ℝ 1 (spatialDensity f)) (hρc : HasCompactSupport (spatialDensity f))
    (hF : Continuous (rieszFieldSmooth s f)) :
    Tendsto (fun η => (1 / 2) * ∫ p, B (p.1.2 - p.2.2)
        ({y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1))
        ∂((densMeas f).prod (densMeas f))) (𝓝[>] 0)
      (𝓝 (∫ z, B z.2 (rieszFieldSmooth s f z.1) ∂(densMeas f))) := by
  have : IsFiniteMeasure (densMeas f) := isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  refine (tendsto_truncPair_field hd hs hsd B hf0 hfm hfi hv hρ hρc hF).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact integral_prod_odd_symm (densMeas f) (truncK_neg s η) B
    (integrable_truncPair hs hη B (densMeas f) hv)

end KineticRiesz.Impl.LaneH.Packet
