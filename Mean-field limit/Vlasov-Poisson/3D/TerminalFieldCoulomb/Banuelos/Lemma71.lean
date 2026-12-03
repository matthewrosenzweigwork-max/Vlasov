import Mathlib

/-!
# Bañuelos, Lemma 7.1 (supporting estimate `b_lemma_7_1`)

Source: `external:banuelos2020#Lemma7.1-p117`. For `F ⊆ ℝⁿ` closed with `δ_F(x) = dist(x,F)` and
`I_F(x) = ∫ δ_F(y) |x-y|^{-n-1} dy`, one has `∫_F I_F ≤ C_n m(Fᶜ)`.

Stated here for any finite-dimensional real normed space `E ≠ 0` with Haar measure `μ`
(so for `ℝⁿ` and in particular `EuclideanSpace ℝ (Fin 3)` with `volume`), `n = finrank E`, in
`lintegral` form (no finiteness hypothesis on `μ Fᶜ` is needed), with the explicit constant
`C_n = n · μ(B(0,1))`. The kernel `|x-y|^{-n-1}` is `(‖x-y‖^(n+1))⁻¹` (real inverse; the value at
`x = y` is irrelevant because `δ_F(y) = 0` for `y ∈ F`, and the diagonal is null anyway).
-/

namespace TerminalFieldCoulomb.Banuelos

open MeasureTheory Set Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section
variable [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Truncated radial integral: `∫_{r ≤ |z| ≤ R} |z|^{-n-1} dz = n μ(B) (1/r - 1/R)`. -/
theorem trunc_radial_integral (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    ∫ z : E, (Icc r R).indicator (fun t : ℝ => (t ^ (Module.finrank ℝ E + 1))⁻¹) ‖z‖ ∂μ
      = (Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0:E) 1) * (r⁻¹ - R⁻¹) := by
  rw [integral_fun_norm_addHaar μ]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have h1 : ∫ y in Ioi (0:ℝ), y ^ (Module.finrank ℝ E - 1) * (Icc r R).indicator (fun t : ℝ => (t ^ (Module.finrank ℝ E + 1))⁻¹) y
      = ∫ y in r..R, (y ^ (-2:ℤ)) := by
    rw [intervalIntegral.integral_of_le hrR, ← integral_indicator measurableSet_Ioc]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    have : ∀ᵐ y : ℝ, y ≠ r := by
      have : ({r} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; simp
      filter_upwards [this] with y hy using hy
    filter_upwards [this] with y hy
    by_cases h0 : 0 < y
    · by_cases h2 : r < y ∧ y ≤ R
      · have h3 : y ∈ Icc r R := ⟨h2.1.le, h2.2⟩
        simp only [indicator, mem_Ioi, mem_Ioc, h0, h2, h3, ite_true, and_self]
        have hy0 : y ≠ 0 := h0.ne'
        obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℝ E = k + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
        rw [hk]
        simp only [Nat.add_sub_cancel]
        field_simp
        ring
      · have h3 : y ∉ Icc r R := by
          intro h; apply h2; exact ⟨lt_of_le_of_ne h.1 (Ne.symm hy), h.2⟩
        simp [indicator, h0, h2, h3]
    · have h3 : y ∉ Ioc r R := fun h => h0 (lt_trans hr h.1)
      simp [indicator, h0, h3]
  rw [h1, integral_zpow (Or.inr ⟨by norm_num, by rw [uIcc_of_le hrR]; intro h; linarith [h.1]⟩)]
  simp
  ring

theorem trunc_radial_integrable (r R : ℝ) (hr : 0 < r) :
    Integrable (fun z : E => (Icc r R).indicator (fun t : ℝ => (t ^ (Module.finrank ℝ E + 1))⁻¹) ‖z‖) μ := by
  have hmeas : Measurable (fun z : E => (Icc r R).indicator (fun t : ℝ => (t ^ (Module.finrank ℝ E + 1))⁻¹) ‖z‖) :=
    (Measurable.indicator (by fun_prop) measurableSet_Icc).comp measurable_norm
  refine Integrable.mono' (g := (Metric.closedBall (0:E) R).indicator (fun _ => (r ^ (Module.finrank ℝ E + 1))⁻¹)) ?_ hmeas.aestronglyMeasurable ?_
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (by simp [measure_closedBall_lt_top.ne]))
  · refine Filter.Eventually.of_forall fun z => ?_
    by_cases h : ‖z‖ ∈ Icc r R
    · have : z ∈ Metric.closedBall (0:E) R := by simpa using h.2
      simp only [indicator, h, this, ite_true, norm_inv, norm_pow, norm_norm]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hr.le h.1 _
    · simp [indicator, h]; positivity

/-- Tail of the radial kernel: `∫_{|z| ≥ r} |z|^{-n-1} dz ≤ n μ(B) / r`. -/
theorem radial_tail (r : ℝ) (hr : 0 < r) :
    ∫⁻ z in {z : E | r ≤ ‖z‖}, ENNReal.ofReal ((‖z‖ ^ (Module.finrank ℝ E + 1))⁻¹) ∂μ
      ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0:E) 1) / r) := by
  have hset : MeasurableSet {z : E | r ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
  rw [← lintegral_indicator hset]
  let f : ℕ → E → ℝ≥0∞ := fun N z =>
    ENNReal.ofReal ((Icc r (r + N)).indicator (fun t : ℝ => (t ^ (Module.finrank ℝ E + 1))⁻¹) ‖z‖)
  have hmono : Monotone f := by
    intro a b hab z
    simp only [f]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : ‖z‖ ∈ Icc r (r + a)
    · have h' : ‖z‖ ∈ Icc r (r + b) := ⟨h.1, h.2.trans (by gcongr)⟩
      simp [indicator, h, h']
    · simp only [indicator, h, ite_false]
      by_cases h' : ‖z‖ ∈ Icc r (r + b)
      · simp only [h', ite_true]; positivity
      · simp [h']
  have hsup : (fun z => ({z : E | r ≤ ‖z‖}).indicator (fun z => ENNReal.ofReal ((‖z‖ ^ (Module.finrank ℝ E + 1))⁻¹)) z) = fun z => ⨆ N, f N z := by
    funext z
    by_cases h : r ≤ ‖z‖
    · obtain ⟨N, hN⟩ := exists_nat_ge (‖z‖ - r)
      have hz : z ∈ {z : E | r ≤ ‖z‖} := h
      apply le_antisymm
      · refine le_iSup_of_le N ?_
        have h' : ‖z‖ ∈ Icc r (r + N) := ⟨h, by linarith⟩
        simp [f, indicator, hz, h, h'.2]
      · refine iSup_le fun M => ?_
        simp only [f, indicator, hz, ite_true]
        apply ENNReal.ofReal_le_ofReal
        split_ifs <;> simp
    · have hz : z ∉ {z : E | r ≤ ‖z‖} := h
      simp only [indicator, hz, ite_false]
      symm
      apply le_antisymm (iSup_le fun N => ?_) zero_le
      have h' : ‖z‖ ∉ Icc r (r + N) := fun hh => h hh.1
      simp [f, h']
  rw [hsup, lintegral_iSup]
  · refine iSup_le fun N => ?_
    simp only [f]
    rw [← ofReal_integral_eq_lintegral_ofReal (trunc_radial_integrable μ r _ hr)]
    · apply ENNReal.ofReal_le_ofReal
      rw [trunc_radial_integral μ r _ hr (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])]
      have : 0 ≤ (r + N)⁻¹ := by positivity
      have h2 : 0 ≤ (Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0:E) 1) := by positivity
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by linarith) h2
    · refine Filter.Eventually.of_forall fun z => ?_
      simp only [indicator]; split_ifs <;> simp
  · intro N
    exact ENNReal.measurable_ofReal.comp ((Measurable.indicator (by fun_prop) measurableSet_Icc).comp measurable_norm)
  · exact hmono

/-- **Bañuelos Lemma 7.1.** For `F` closed, `∫_F I_F ≤ C_n m(Fᶜ)` with `C_n = n μ(B(0,1))`,
where `I_F(x) = ∫ δ_F(y) |x-y|^{-n-1} dy`, `δ_F = dist(·,F)`, `n = finrank E`. -/
theorem lemma_7_1 (F : Set E) (hF : IsClosed F) :
    ∫⁻ x in F, (∫⁻ y, ENNReal.ofReal (Metric.infDist y F) *
        ENNReal.ofReal ((‖x - y‖ ^ (Module.finrank ℝ E + 1))⁻¹) ∂μ) ∂μ
      ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0:E) 1)) * μ Fᶜ := by
  set n := Module.finrank ℝ E
  set c : ℝ := (n : ℝ) * μ.real (Metric.ball (0:E) 1) with hc
  have hc0 : 0 ≤ c := by positivity
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  have hmeas : Measurable (fun p : E × E => ENNReal.ofReal (Metric.infDist p.2 F) *
        ENNReal.ofReal ((‖p.1 - p.2‖ ^ (n + 1))⁻¹)) := by
    have h1 : Measurable (fun p : E × E => ENNReal.ofReal (Metric.infDist p.2 F)) :=
      (Continuous.measurable (by fun_prop)).ennreal_ofReal
    have h2 : Measurable (fun p : E × E => ENNReal.ofReal ((‖p.1 - p.2‖ ^ (n + 1))⁻¹)) :=
      (Measurable.inv (((measurable_fst.sub measurable_snd).norm).pow_const _)).ennreal_ofReal
    exact h1.mul h2
  rw [lintegral_lintegral_swap (μ := μ.restrict F) (ν := μ)
    (f := fun x y => ENNReal.ofReal (Metric.infDist y F) * ENNReal.ofReal ((‖x - y‖ ^ (n + 1))⁻¹))
    (by exact hmeas.aemeasurable)]
  calc ∫⁻ y, ∫⁻ x in F, ENNReal.ofReal (Metric.infDist y F) * ENNReal.ofReal ((‖x - y‖ ^ (n + 1))⁻¹) ∂μ ∂μ
      ≤ ∫⁻ y, Fᶜ.indicator (fun _ => ENNReal.ofReal c) y ∂μ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ F
        · simp [Metric.infDist_zero_of_mem hy, hy]
        · have hd : 0 < Metric.infDist y F := (hF.notMem_iff_infDist_pos hne).1 hy
          set d := Metric.infDist y F
          rw [lintegral_const_mul _ (by
            exact (Measurable.inv (((measurable_id.sub measurable_const).norm).pow_const _)).ennreal_ofReal)]
          have key : ∫⁻ x in F, ENNReal.ofReal ((‖x - y‖ ^ (n + 1))⁻¹) ∂μ ≤ ENNReal.ofReal (c / d) := by
            calc ∫⁻ x in F, ENNReal.ofReal ((‖x - y‖ ^ (n + 1))⁻¹) ∂μ
                ≤ ∫⁻ x in {x : E | d ≤ ‖x - y‖}, ENNReal.ofReal ((‖x - y‖ ^ (n + 1))⁻¹) ∂μ := by
                  apply lintegral_mono_set
                  intro x hx
                  have := Metric.infDist_le_dist_of_mem hx (x := y)
                  simp only [mem_setOf_eq]
                  rw [dist_comm, dist_eq_norm] at this
                  exact this
              _ = ∫⁻ z in {z : E | d ≤ ‖z‖}, ENNReal.ofReal ((‖z‖ ^ (n + 1))⁻¹) ∂μ := by
                  have hS : MeasurableSet {z : E | d ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
                  have hS' : MeasurableSet {x : E | d ≤ ‖x - y‖} :=
                    measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
                  rw [← lintegral_indicator hS', ← lintegral_indicator hS]
                  have : ({x : E | d ≤ ‖x - y‖}).indicator (fun x => ENNReal.ofReal ((‖x - y‖ ^ (n + 1))⁻¹))
                      = fun x => ({z : E | d ≤ ‖z‖}).indicator (fun z => ENNReal.ofReal ((‖z‖ ^ (n + 1))⁻¹)) (x - y) := by
                    funext x; simp [indicator]
                  rw [this]
                  exact lintegral_sub_right_eq_self (μ := μ) (({z : E | d ≤ ‖z‖}).indicator (fun z => ENNReal.ofReal ((‖z‖ ^ (n + 1))⁻¹))) y
              _ ≤ _ := radial_tail μ d hd
          simp only [indicator, mem_compl_iff, hy, not_false_eq_true, ite_true]
          calc ENNReal.ofReal d * ∫⁻ x in F, ENNReal.ofReal ((‖x - y‖ ^ (n + 1))⁻¹) ∂μ
              ≤ ENNReal.ofReal d * ENNReal.ofReal (c / d) := by gcongr
            _ = ENNReal.ofReal c := by
              rw [← ENNReal.ofReal_mul hd.le]; congr 1; field_simp
    _ = ENNReal.ofReal c * μ Fᶜ := by
        rw [lintegral_indicator hF.measurableSet.compl, setLIntegral_const]

end

end TerminalFieldCoulomb.Banuelos
