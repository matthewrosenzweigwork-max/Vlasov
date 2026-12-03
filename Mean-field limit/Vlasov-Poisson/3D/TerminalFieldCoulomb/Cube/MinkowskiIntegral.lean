import Mathlib

/-!
# Minkowski's integral inequality (used at the corresponding source passage, `cube_volterra`)

Mathlib (at this pin) has Minkowski only for finite sums, and no duality description of the
`L^p` norm.  Route: Tonelli and Hölder against `H^{p-1}` for a truncation `H ≤ F` with
`∫ H^p < ∞`, then monotone convergence along `H_n = 1_{K_n} min(F, n)`, where `K_n` are the
spanning sets of the σ-finite measure.

* `lintegral_rpow_lintegral_le`: for measurable `G : β → α → ℝ≥0∞` and `p ≥ 1`,
  `(∫ (∫ G(s,x) dμ(s))^p dν(x))^{1/p} ≤ ∫ (∫ G(s,x)^p dν(x))^{1/p} dμ(s)`;
* `eLpNorm_integral_le_lintegral_eLpNorm`: `‖∫ g_s dμ(s)‖_p ≤ ∫⁻ ‖g_s‖_p dμ(s)` for `g` jointly
  a.e.-strongly measurable, `p ≥ 1`;
* `eLpNorm_intervalIntegral_le`: the same for `∫ s in a..b`, `a ≤ b`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Function Set Filter Topology
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The test step: for a measurable `H ≤ F = ∫ G(s,·) dμ(s)` with `∫ H^p < ∞` and `p > 1`,
`(∫ H^p)^{1/p} ≤ ∫ ‖G_s‖_p dμ(s)`. -/
theorem minkowski_lintegral_test {μ : Measure β} {ν : Measure α} [SFinite μ] [SFinite ν]
    {G : β → α → ℝ≥0∞} (hG : Measurable (uncurry G)) {p : ℝ} (hp : 1 < p)
    {H : α → ℝ≥0∞} (hH : Measurable H) (hHF : ∀ x, H x ≤ ∫⁻ s, G s x ∂μ)
    (hHt : ∫⁻ x, H x ^ p ∂ν ≠ ⊤) :
    (∫⁻ x, H x ^ p ∂ν) ^ (1 / p) ≤ ∫⁻ s, (∫⁻ x, G s x ^ p ∂ν) ^ (1 / p) ∂μ := by
  set q := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpm : (p - 1) * q = p := by rw [hq]; field_simp
  set I := ∫⁻ x, H x ^ p ∂ν with hI
  set A := ∫⁻ s, (∫⁻ x, G s x ^ p ∂ν) ^ (1 / p) ∂μ with hA
  have hGs : ∀ s, Measurable (G s) := fun s => hG.comp (measurable_const.prodMk measurable_id)
  have hHq : ∫⁻ x, (H x ^ (p - 1)) ^ q ∂ν = I := by
    congr 1; funext x; rw [← ENNReal.rpow_mul, hpm]
  have hsplit : ∀ x, H x ^ p = H x * H x ^ (p - 1) := fun x => by
    calc H x ^ p = H x ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
      _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le, ENNReal.rpow_one]
  have hmeasA : Measurable fun s => (∫⁻ x, G s x ^ p ∂ν) ^ (1 / p) :=
    ((hG.pow_const p).lintegral_prod_right').pow_const _
  have key : I ≤ A * I ^ (1 / q) := by
    calc I = ∫⁻ x, H x * H x ^ (p - 1) ∂ν := by rw [hI]; congr 1; funext x; exact hsplit x
      _ ≤ ∫⁻ x, (∫⁻ s, G s x ∂μ) * H x ^ (p - 1) ∂ν := lintegral_mono fun x => by
          gcongr; exact hHF x
      _ ≤ ∫⁻ x, ∫⁻ s, G s x * H x ^ (p - 1) ∂μ ∂ν :=
          lintegral_mono fun x => lintegral_mul_const_le _ _
      _ = ∫⁻ s, ∫⁻ x, G s x * H x ^ (p - 1) ∂ν ∂μ := by
          refine lintegral_lintegral_swap (f := fun x s => G s x * H x ^ (p - 1)) ?_
          exact ((hG.comp measurable_swap).mul ((hH.pow_const _).comp measurable_fst)).aemeasurable
      _ ≤ ∫⁻ s, (∫⁻ x, G s x ^ p ∂ν) ^ (1 / p) *
            (∫⁻ x, (H x ^ (p - 1)) ^ q ∂ν) ^ (1 / q) ∂μ :=
          lintegral_mono fun s => ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
            (hGs s).aemeasurable (hH.pow_const _).aemeasurable
      _ = A * I ^ (1 / q) := by rw [hHq, lintegral_mul_const _ hmeasA]
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  have hIq0 : I ^ (1 / q) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hHt).ne'
  have hIqT : I ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by have := hpq.symm.pos; positivity) hHt
  have hs : I ^ (1 / p) * I ^ (1 / q) = I := by
    rw [← ENNReal.rpow_add _ _ h0 hHt, hpq.one_div_add_one_div]; simp
  have : I ^ (1 / p) * I ^ (1 / q) ≤ A * I ^ (1 / q) := hs.symm ▸ key
  exact (ENNReal.mul_le_mul_iff_left hIq0 hIqT).1 this

/-- **Minkowski's integral inequality** (`ℝ≥0∞`-valued): for `G` measurable on `β × α`, `μ`
s-finite, `ν` σ-finite and `p ≥ 1`,
`(∫ (∫ G(s,x) dμ(s))^p dν(x))^{1/p} ≤ ∫ (∫ G(s,x)^p dν(x))^{1/p} dμ(s)`. -/
theorem lintegral_rpow_lintegral_le {μ : Measure β} {ν : Measure α} [SFinite μ] [SigmaFinite ν]
    {G : β → α → ℝ≥0∞} (hG : Measurable (uncurry G)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ s, G s x ∂μ) ^ p ∂ν) ^ (1 / p) ≤
      ∫⁻ s, (∫⁻ x, G s x ^ p ∂ν) ^ (1 / p) ∂μ := by
  rcases hp.eq_or_lt with h1 | h1
  · subst h1
    simp only [ENNReal.rpow_one, div_one]
    exact (lintegral_lintegral_swap (f := fun x s => G s x)
      (hG.comp measurable_swap).aemeasurable).le
  have hp0 : 0 < p := by linarith
  set F : α → ℝ≥0∞ := fun x => ∫⁻ s, G s x ∂μ with hFdef
  have hF : Measurable F := hG.lintegral_prod_left'
  set A := ∫⁻ s, (∫⁻ x, G s x ^ p ∂ν) ^ (1 / p) ∂μ with hA
  set K := spanningSets ν with hK
  set H : ℕ → α → ℝ≥0∞ := fun n => (K n).indicator (fun x => min (F x) n) with hHdef
  have hHm : ∀ n, Measurable (H n) := fun n =>
    (hF.min measurable_const).indicator (measurableSet_spanningSets ν n)
  have hHle : ∀ n x, H n x ≤ F x := fun n x => by
    by_cases hx : x ∈ K n
    · simp only [hHdef, indicator_of_mem hx]; exact min_le_left _ _
    · simp only [hHdef, indicator_of_notMem hx]; exact zero_le
  have hHt : ∀ n, ∫⁻ x, H n x ^ p ∂ν ≠ ⊤ := by
    intro n
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (K n).indicator (fun _ => (n : ℝ≥0∞) ^ p) x ∂ν) ?_
      (lintegral_mono fun x => ?_)
    · rw [lintegral_indicator_const (measurableSet_spanningSets ν n)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n))
        (measure_spanningSets_lt_top ν n).ne
    · by_cases hx : x ∈ K n
      · simp only [hHdef, indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
      · simp [hHdef, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp0]
  have hAn : ∀ n, ∫⁻ x, H n x ^ p ∂ν ≤ A ^ p := fun n => by
    have h := ENNReal.rpow_le_rpow (minkowski_lintegral_test hG h1 (hHm n) (hHle n) (hHt n)) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
  have hmono : ∀ x, Monotone fun n => H n x := fun x n m hnm => by
    by_cases hx : x ∈ K n
    · have hxm : x ∈ K m := monotone_spanningSets ν hnm hx
      simp only [hHdef, indicator_of_mem hx, indicator_of_mem hxm]
      exact min_le_min le_rfl (by exact_mod_cast hnm)
    · simp only [hHdef, indicator_of_notMem hx]; exact zero_le
  have htend : ∀ x, Tendsto (fun n => H n x ^ p) atTop (𝓝 (F x ^ p)) := by
    intro x
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, x ∈ K n₀ := by
      have : x ∈ ⋃ n, K n := by rw [hK, iUnion_spanningSets]; trivial
      exact mem_iUnion.1 this
    have hx : ∀ᶠ n in atTop, x ∈ K n :=
      eventually_atTop.2 ⟨n₀, fun n hn => monotone_spanningSets ν hn hn₀⟩
    have h2 : Tendsto (fun n : ℕ => min (F x) n) atTop (𝓝 (F x)) := by
      simpa using (tendsto_const_nhds (x := F x)).min ENNReal.tendsto_nat_nhds_top
    have h3 : Tendsto (fun n => H n x) atTop (𝓝 (F x)) := by
      refine h2.congr' ?_
      filter_upwards [hx] with n hn
      simp only [hHdef, indicator_of_mem hn]
    exact (ENNReal.continuous_rpow_const.tendsto _).comp h3
  have hlim : Tendsto (fun n => ∫⁻ x, H n x ^ p ∂ν) atTop (𝓝 (∫⁻ x, F x ^ p ∂ν)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => ((hHm n).pow_const p).aemeasurable)
      (ae_of_all _ fun x n m hnm => ENNReal.rpow_le_rpow (hmono x hnm) hp0.le)
      (ae_of_all _ htend)
  have hFA : ∫⁻ x, F x ^ p ∂ν ≤ A ^ p := le_of_tendsto' hlim hAn
  have h := ENNReal.rpow_le_rpow hFA (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h

/-- **Minkowski's integral inequality for `eLpNorm`**: for `g : β → α → E` jointly a.e.-strongly
measurable for `μ.prod ν` and `p ≥ 1`,
`‖x ↦ ∫ g(s,x) dμ(s)‖_p ≤ ∫⁻ ‖g(s,·)‖_p dμ(s)`. -/
theorem eLpNorm_integral_le_lintegral_eLpNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure β} {ν : Measure α} [SFinite μ] [SigmaFinite ν]
    {g : β → α → E} (hg : AEStronglyMeasurable (uncurry g) (μ.prod ν)) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ s, g s x ∂μ) (ENNReal.ofReal p) ν ≤
      ∫⁻ s, eLpNorm (g s) (ENNReal.ofReal p) ν ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp0' : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hG0 : AEMeasurable (fun z : β × α => ‖uncurry g z‖ₑ) (μ.prod ν) := hg.enorm
  set Gm : β × α → ℝ≥0∞ := hG0.mk _ with hGm
  have hGmm : Measurable Gm := hG0.measurable_mk
  have hae : (fun z : β × α => ‖uncurry g z‖ₑ) =ᵐ[μ.prod ν] Gm := hG0.ae_eq_mk
  have hmeasL : AEStronglyMeasurable (fun x => ∫ s, g s x ∂μ) ν :=
    hg.prod_swap.integral_prod_right'
  have hmeasR : AEStronglyMeasurable (fun x => ∫⁻ s, Gm (s, x) ∂μ) ν :=
    hGmm.lintegral_prod_left'.aestronglyMeasurable
  -- left side: compare with `x ↦ ∫⁻ s, Gm (s, x)`
  have hL : eLpNorm (fun x => ∫ s, g s x ∂μ) (ENNReal.ofReal p) ν ≤
      eLpNorm (fun x => ∫⁻ s, Gm (s, x) ∂μ) (ENNReal.ofReal p) ν := by
    have hswap : ∀ᵐ z ∂ν.prod μ, ‖uncurry g z.swap‖ₑ = Gm z.swap :=
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hae
    have hx : ∀ᵐ x ∂ν, ∫⁻ s, ‖g s x‖ₑ ∂μ = ∫⁻ s, Gm (s, x) ∂μ := by
      filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
      exact lintegral_congr_ae hx
    calc eLpNorm (fun x => ∫ s, g s x ∂μ) (ENNReal.ofReal p) ν
        ≤ eLpNorm (fun x => ∫⁻ s, ‖g s x‖ₑ ∂μ) (ENNReal.ofReal p) ν :=
          eLpNorm_mono_enorm hmeasL fun x => (enorm_integral_le_lintegral_enorm _).trans
            (le_of_eq (enorm_eq_self _).symm)
      _ = _ := eLpNorm_congr_ae hx
  -- right side: for a.e. `s`, `‖g s‖_p = (∫⁻ x, Gm (s,x)^p)^{1/p}`
  have hR : ∀ᵐ s ∂μ, eLpNorm (g s) (ENNReal.ofReal p) ν =
      (∫⁻ x, Gm (s, x) ^ p ∂ν) ^ (1 / p) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae, hg.prodMk_left] with s hs hgs
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' hpT (f := g s) hgs, ENNReal.toReal_ofReal hp0.le]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hs] with x hx
    simp only [uncurry_apply_pair] at hx
    rw [hx]
  refine hL.trans ?_
  rw [lintegral_congr_ae hR, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' hpT hmeasR,
    ENNReal.toReal_ofReal hp0.le]
  simp only [enorm_eq_self]
  exact lintegral_rpow_lintegral_le (G := fun s x => Gm (s, x)) hGmm hp

/-- **Minkowski for a time integral**: for `a ≤ b`, `g` jointly a.e.-strongly measurable for
`(volume|_(a,b]) × ν` and `p ≥ 1`,
`‖x ↦ ∫ s in a..b, g s x‖_p ≤ ∫⁻ s in (a,b], ‖g s‖_p`. -/
theorem eLpNorm_intervalIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure α} [SigmaFinite ν] {g : ℝ → α → E} {a b : ℝ} (hab : a ≤ b)
    (hg : AEStronglyMeasurable (uncurry g) ((volume.restrict (Ioc a b)).prod ν)) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ s in a..b, g s x) (ENNReal.ofReal p) ν ≤
      ∫⁻ s in Ioc a b, eLpNorm (g s) (ENNReal.ofReal p) ν := by
  simp only [intervalIntegral.integral_of_le hab]
  exact eLpNorm_integral_le_lintegral_eLpNorm hg hp

end TerminalFieldCoulomb.Cube
