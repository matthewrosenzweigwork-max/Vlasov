import Mathlib

/-!
# Abstract weak-form energy identity (support for `hier_smooth_regularity`, the corresponding source passage)

Let `H : ℝ → X → ℝ` satisfy, for time-independent `C²` compactly supported tests `ψ`,
the weak equation `∫ ψ H(t) = ∫ ψ H(0) + ∫_0^t ℓ_r(ψ) dr` with
`ℓ_r(ψ) = ∫ (Dψ(A_r) + ψ B_r)`.  If `H` and `DH` are jointly continuous and `A, B` are measurable
and locally bounded, then for convex `Θ` of class `C³`, a `C²` weight `e` and a `C²_c` cut `χ`,
`∫ χ Θ(eH(t)) − ∫ χ Θ(eH(0)) = ∫_0^t ℓ_r(e χ Θ'(eH(r))) dr`
(Riemann-sum-free proof: convexity gives two-sided bounds on small time steps, and the
difference with the primitive is locally `o(Δt)`, hence constant).
-/

namespace TerminalFieldCoulomb.Hierarchy

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

section Ell

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]

/-- `ℓ_r(ψ) = ∫ (Dψ(A_r) + ψ B_r)`. -/
noncomputable def ellFun (μ : Measure X) (A : ℝ → X → X) (B : ℝ → X → ℝ) (r : ℝ) (ψ : X → ℝ) : ℝ :=
  ∫ z, (fderiv ℝ ψ z (A r z) + ψ z * B r z) ∂μ

variable [BorelSpace X] [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {A : ℝ → X → X} {B : ℝ → X → ℝ} {K : Set X} {C : ℝ}

/-- The `ℓ`-integrand of a `C¹` function supported in `K` is integrable. -/
theorem integrable_ell {ψ : X → ℝ} (hψ : ContDiff ℝ 1 ψ) (hK : IsCompact K)
    (hψK : ∀ z ∉ K, ψ z = 0 ∧ fderiv ℝ ψ z = 0) {r : ℝ} (hAm : Measurable (A r))
    (hBm : Measurable (B r)) (hA : ∀ z ∈ K, ‖A r z‖ ≤ C) (hB : ∀ z ∈ K, |B r z| ≤ C) :
    Integrable (fun z => fderiv ℝ ψ z (A r z) + ψ z * B r z) μ := by
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  obtain ⟨cD, hcD⟩ : ∃ c, ∀ z, ‖fderiv ℝ ψ z‖ ≤ c := by
    obtain ⟨c, hc⟩ := (hK.image hDc).isBounded.exists_norm_le
    refine ⟨max c 0, fun z => ?_⟩
    by_cases hz : z ∈ K
    · exact (hc _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · rw [(hψK z hz).2]; simp
  obtain ⟨c0, hc0⟩ : ∃ c, ∀ z, |ψ z| ≤ c := by
    obtain ⟨c, hc⟩ := (hK.image hψ.continuous).isBounded.exists_norm_le
    refine ⟨max c 0, fun z => ?_⟩
    by_cases hz : z ∈ K
    · exact (hc _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · rw [(hψK z hz).1]; simp
  have hm : AEStronglyMeasurable (fun z => fderiv ℝ ψ z (A r z) + ψ z * B r z) μ :=
    (ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
      hDc.aestronglyMeasurable hAm.aestronglyMeasurable).add
      (hψ.continuous.aestronglyMeasurable.mul hBm.aestronglyMeasurable)
  have hb : ∀ z, ‖fderiv ℝ ψ z (A r z) + ψ z * B r z‖ ≤ (K.indicator fun _ => cD * C + c0 * C) z := by
    intro z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((fderiv ℝ ψ z).le_opNorm _).trans (mul_le_mul (hcD z) (hA z hz) (norm_nonneg _)
          ((norm_nonneg _).trans (hcD z)))
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hc0 z) (hB z hz) (abs_nonneg _) ((abs_nonneg _).trans (hc0 z))
    · rw [indicator_of_notMem hz, (hψK z hz).1, (hψK z hz).2]; simp
  refine Integrable.mono' ?_ hm (Eventually.of_forall hb)
  exact (integrable_indicator_iff hK.measurableSet).2
    (integrableOn_const hK.measure_lt_top.ne)

/-- Difference bound for `ℓ_r`. -/
theorem abs_ellFun_sub_le {ψ ψ' : X → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ' : ContDiff ℝ 1 ψ')
    (hK : IsCompact K) (hψK : ∀ z ∉ K, ψ z = 0 ∧ fderiv ℝ ψ z = 0)
    (hψ'K : ∀ z ∉ K, ψ' z = 0 ∧ fderiv ℝ ψ' z = 0) {r : ℝ} (hAm : Measurable (A r))
    (hBm : Measurable (B r)) (hA : ∀ z ∈ K, ‖A r z‖ ≤ C) (hB : ∀ z ∈ K, |B r z| ≤ C) {a : ℝ}
    (ha1 : ∀ z, ‖fderiv ℝ ψ z - fderiv ℝ ψ' z‖ ≤ a) (ha0 : ∀ z, |ψ z - ψ' z| ≤ a) :
    |ellFun μ A B r ψ - ellFun μ A B r ψ'| ≤ 2 * a * C * (μ K).toReal := by
  have h1 := integrable_ell (μ := μ) hψ hK hψK hAm hBm hA hB
  have h2 := integrable_ell (μ := μ) hψ' hK hψ'K hAm hBm hA hB
  have ha : 0 ≤ a := (abs_nonneg _).trans (ha0 0)
  unfold ellFun
  rw [← integral_sub h1 h2]
  have hb : ∀ z, ‖(fderiv ℝ ψ z (A r z) + ψ z * B r z) - (fderiv ℝ ψ' z (A r z) + ψ' z * B r z)‖ ≤
      (K.indicator fun _ => 2 * a * C) z := by
    intro z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      have e : (fderiv ℝ ψ z (A r z) + ψ z * B r z) - (fderiv ℝ ψ' z (A r z) + ψ' z * B r z) =
          (fderiv ℝ ψ z - fderiv ℝ ψ' z) (A r z) + (ψ z - ψ' z) * B r z := by
        simp only [ContinuousLinearMap.sub_apply]; ring
      rw [e]
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hA z hz)
      refine (norm_add_le _ _).trans ?_
      have t1 : ‖(fderiv ℝ ψ z - fderiv ℝ ψ' z) (A r z)‖ ≤ a * C :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (ha1 z) (hA z hz) (norm_nonneg _) ha)
      have t2 : ‖(ψ z - ψ' z) * B r z‖ ≤ a * C := by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ha0 z) (hB z hz) (abs_nonneg _) ha
      linarith
    · rw [indicator_of_notMem hz, (hψK z hz).1, (hψK z hz).2, (hψ'K z hz).1, (hψ'K z hz).2]
      simp
  have hint : Integrable (K.indicator fun _ => 2 * a * C) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  have := norm_integral_le_of_norm_le hint (Eventually.of_forall hb)
  rw [integral_indicator_const _ hK.measurableSet] at this
  rw [Real.norm_eq_abs] at this
  simpa [Measure.real, mul_comm] using this

end Ell

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {A : ℝ → X → X} {B : ℝ → X → ℝ} {K : Set X} {C : ℝ}

theorem aesm_ellFun_moving {Q : ℝ → X → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQd : Continuous fun p : ℝ × X => fderiv ℝ (Q p.1) p.2)
    (hAm : Measurable (Function.uncurry A)) (hBm : Measurable (Function.uncurry B)) :
    AEStronglyMeasurable (fun r => ellFun μ A B r (Q r)) volume := by
  have h1 : AEStronglyMeasurable (fun p : ℝ × X =>
      fderiv ℝ (Q p.1) p.2 (A p.1 p.2) + Q p.1 p.2 * B p.1 p.2) (volume.prod μ) :=
    (ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
      hQd.aestronglyMeasurable hAm.aestronglyMeasurable).add
      (hQ.aestronglyMeasurable.mul hBm.aestronglyMeasurable)
  exact h1.integral_prod_right'

omit [BorelSpace X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem ellFun_zero (r : ℝ) : ellFun μ A B r (fun _ : X => (0 : ℝ)) = 0 := by
  simp [ellFun]

theorem energy_core {Ψ : ℝ → X → ℝ} {Φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCompact K) (hΨc : Continuous (Function.uncurry Ψ))
    (hΨd : Continuous fun p : ℝ × X => fderiv ℝ (Ψ p.1) p.2)
    (hΨ1 : ∀ s, ContDiff ℝ 1 (Ψ s))
    (hΨK : ∀ s, ∀ z ∉ K, Ψ s z = 0 ∧ fderiv ℝ (Ψ s) z = 0)
    (hAm : Measurable (Function.uncurry A)) (hBm : Measurable (Function.uncurry B))
    (hA : ∀ r ∈ Icc 0 T, ∀ z ∈ K, ‖A r z‖ ≤ C) (hB : ∀ r ∈ Icc 0 T, ∀ z ∈ K, |B r z| ≤ C)
    (hsand : ∀ s ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, s ≤ t' →
      (∫ r in Ioc s t', ellFun μ A B r (Ψ s)) ≤ Φ t' - Φ s ∧
      Φ t' - Φ s ≤ ∫ r in Ioc s t', ellFun μ A B r (Ψ t')) :
    ∀ t ∈ Icc 0 T, Φ t - Φ 0 = ∫ r in Ioc 0 t, ellFun μ A B r (Ψ r) := by
  have hAr : ∀ r, Measurable (A r) := fun r => hAm.comp measurable_prodMk_left
  have hBr : ∀ r, Measurable (B r) := fun r => hBm.comp measurable_prodMk_left
  have hTc : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨c1, hc1⟩ := hTc.exists_bound_of_continuousOn
    (f := fun p : ℝ × X => Ψ p.1 p.2) hΨc.continuousOn
  obtain ⟨c2, hc2⟩ := hTc.exists_bound_of_continuousOn
    (f := fun p : ℝ × X => fderiv ℝ (Ψ p.1) p.2) hΨd.continuousOn
  have hf0 : ∀ z : X, fderiv ℝ (fun _ : X => (0 : ℝ)) z = 0 := fun z => fderiv_const_apply 0
  have hcb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z,
      ‖fderiv ℝ (Ψ s) z - fderiv ℝ (fun _ : X => (0 : ℝ)) z‖ ≤ max c2 0 ∧
      |Ψ s z - (fun _ : X => (0 : ℝ)) z| ≤ max c1 0 := by
    intro s hs z
    rw [hf0]
    by_cases hz : z ∈ K
    · refine ⟨?_, ?_⟩
      · rw [sub_zero]; exact (hc2 (s, z) ⟨hs, hz⟩).trans (le_max_left _ _)
      · rw [sub_zero]
        have := hc1 (s, z) ⟨hs, hz⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
    · simp [(hΨK s z hz).1, (hΨK s z hz).2]
  have hzero : ∀ z ∉ K, (fun _ : X => (0 : ℝ)) z = 0 ∧ fderiv ℝ (fun _ : X => (0 : ℝ)) z = 0 :=
    fun z _ => ⟨rfl, hf0 z⟩
  have hbound : ∀ s ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T,
      |ellFun μ A B r (Ψ s)| ≤ 2 * (max c2 0 + max c1 0) * C * (μ K).toReal := by
    intro s hs r hr
    have := abs_ellFun_sub_le (μ := μ) (A := A) (B := B) (C := C) (hΨ1 s)
      (contDiff_const : ContDiff ℝ 1 fun _ : X => (0 : ℝ)) hK (hΨK s) hzero (hAr r) (hBr r)
      (hA r hr) (hB r hr) (a := max c2 0 + max c1 0)
      (fun z => ((hcb s hs z).1).trans (by linarith [le_max_right c1 0]))
      (fun z => ((hcb s hs z).2).trans (by linarith [le_max_right c2 0]))
    rw [ellFun_zero, sub_zero] at this
    exact this
  set Mb : ℝ := 2 * (max c2 0 + max c1 0) * C * (μ K).toReal with hMb
  have hvol : volume (Icc (0 : ℝ) T) ≠ ∞ := measure_Icc_lt_top.ne
  have hvol' : volume (Ioc (0 : ℝ) T) < ∞ := measure_Ioc_lt_top
  have hint_fixed : ∀ s ∈ Icc (0 : ℝ) T,
      IntegrableOn (fun r => ellFun μ A B r (Ψ s)) (Icc 0 T) := by
    intro s hs
    have hm := aesm_ellFun_moving (μ := μ) (A := A) (B := B) (Q := fun _ => Ψ s)
      ((hΨ1 s).continuous.comp continuous_snd)
      (((hΨ1 s).continuous_fderiv (by norm_num)).comp continuous_snd) hAm hBm
    refine Measure.integrableOn_of_bounded (M := Mb) hvol hm ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs]; exact hbound s hs r hr
  have hint_mov : IntegrableOn (fun r => ellFun μ A B r (Ψ r)) (Icc 0 T) := by
    have hm := aesm_ellFun_moving (μ := μ) (A := A) (B := B) (Q := Ψ) hΨc hΨd hAm hBm
    refine Measure.integrableOn_of_bounded (M := Mb) hvol hm ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs]; exact hbound r hr r hr
  -- uniform continuity in the time label of the test
  have huc : UniformContinuousOn (fun p : ℝ × X => (Ψ p.1 p.2, fderiv ℝ (Ψ p.1) p.2))
      (Icc 0 T ×ˢ K) := hTc.uniformContinuousOn_of_continuous (hΨc.prodMk hΨd).continuousOn
  have hloc : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, |s - u| < δ →
      ∀ r ∈ Icc (0 : ℝ) T, |ellFun μ A B r (Ψ s) - ellFun μ A B r (Ψ u)| ≤ ε := by
    intro ε hε
    set D : ℝ := 2 * |C| * (μ K).toReal with hD
    have hD0 : 0 ≤ D := by positivity
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (D + 1)) (by positivity)
    refine ⟨δ, hδ, fun s hs u hu hsu r hr => ?_⟩
    have hdiff : ∀ z, ‖fderiv ℝ (Ψ s) z - fderiv ℝ (Ψ u) z‖ ≤ ε / (D + 1) ∧
        |Ψ s z - Ψ u z| ≤ ε / (D + 1) := by
      intro z
      by_cases hz : z ∈ K
      · have h := hδu (s, z) ⟨hs, hz⟩ (u, z) ⟨hu, hz⟩ (by
          rw [Prod.dist_eq]; simpa [Real.dist_eq] using hsu)
        rw [Prod.dist_eq, max_lt_iff] at h
        refine ⟨?_, ?_⟩
        · have := h.2; rw [dist_eq_norm] at this; exact this.le
        · have := h.1; rw [Real.dist_eq] at this; exact this.le
      · simp [(hΨK s z hz).1, (hΨK s z hz).2, (hΨK u z hz).1, (hΨK u z hz).2]
        positivity
    have := abs_ellFun_sub_le (μ := μ) (A := A) (B := B) (C := C) (hΨ1 s) (hΨ1 u) hK (hΨK s)
      (hΨK u) (hAr r) (hBr r) (hA r hr) (hB r hr) (fun z => (hdiff z).1) (fun z => (hdiff z).2)
    refine this.trans ?_
    have h1 : 2 * (ε / (D + 1)) * C * (μ K).toReal ≤ (ε / (D + 1)) * D := by
      rw [hD]
      have : 0 ≤ ε / (D + 1) := by positivity
      have h2 : C * (μ K).toReal ≤ |C| * (μ K).toReal :=
        mul_le_mul_of_nonneg_right (le_abs_self C) ENNReal.toReal_nonneg
      nlinarith
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- the primitive and the defect `g = Φ - I`
  set I : ℝ → ℝ := fun t => ∫ r in Ioc 0 t, ellFun μ A B r (Ψ r) with hI
  have hIdiff : ∀ s ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, s ≤ t' →
      I t' - I s = ∫ r in Ioc s t', ellFun μ A B r (Ψ r) := by
    intro s hs t' ht' hst
    have hsub : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
        IntegrableOn (fun r => ellFun μ A B r (Ψ r)) (Ioc a b) := fun a b ha hb =>
      hint_mov.mono_set (fun r hr => ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩)
    have hu : Ioc 0 s ∪ Ioc s t' = Ioc 0 t' := Ioc_union_Ioc_eq_Ioc hs.1 hst
    have := setIntegral_union (μ := volume) (Set.disjoint_left.2 fun r h1 h2 => absurd h1.2 (not_le.2 h2.1))
      measurableSet_Ioc (hsub 0 s ⟨le_rfl, hT⟩ hs) (hsub s t' hs ht')
    rw [hu] at this
    simp only [hI]; rw [this]; ring
  have hg : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, s ≤ t' → t' - s < δ →
      |(Φ t' - I t') - (Φ s - I s)| ≤ ε * (t' - s) := by
    intro ε hε
    obtain ⟨δ, hδ, hδu⟩ := hloc ε hε
    refine ⟨δ, hδ, fun s hs t' ht' hst hd => ?_⟩
    obtain ⟨hlo, hup⟩ := hsand s hs t' ht' hst
    have hIs := hIdiff s hs t' ht' hst
    have hsubI : IntegrableOn (fun r => ellFun μ A B r (Ψ r)) (Ioc s t') :=
      hint_mov.mono_set (fun r hr => ⟨hs.1.trans hr.1.le, hr.2.trans ht'.2⟩)
    have hsubE : ∀ u ∈ Icc (0 : ℝ) T, IntegrableOn (fun r => ellFun μ A B r (Ψ u)) (Ioc s t') :=
      fun u hu => (hint_fixed u hu).mono_set (fun r hr => ⟨hs.1.trans hr.1.le, hr.2.trans ht'.2⟩)
    have hlen : ∫ r in Ioc s t', ε = ε * (t' - s) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      simp [mul_comm]
    have hmem : ∀ r ∈ Ioc s t', r ∈ Icc (0 : ℝ) T := fun r hr =>
      ⟨hs.1.trans hr.1.le, hr.2.trans ht'.2⟩
    have hA1 : ∫ r in Ioc s t', (ellFun μ A B r (Ψ r) - ε) ≤
        ∫ r in Ioc s t', ellFun μ A B r (Ψ s) := by
      refine setIntegral_mono_on (hsubI.sub (integrableOn_const measure_Ioc_lt_top.ne)) (hsubE s hs)
        measurableSet_Ioc fun r hr => ?_
      have := hδu r (hmem r hr) s hs (by
        rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]) r (hmem r hr)
      have := (abs_le.1 this).2
      linarith
    have hB1 : ∫ r in Ioc s t', ellFun μ A B r (Ψ t') ≤
        ∫ r in Ioc s t', (ellFun μ A B r (Ψ r) + ε) := by
      refine setIntegral_mono_on (hsubE t' ht') (hsubI.add (integrableOn_const measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun r hr => ?_
      have := hδu t' ht' r (hmem r hr) (by
        rw [abs_of_nonneg (by linarith [hr.2])]; linarith [hr.1]) r (hmem r hr)
      have := (abs_le.1 this).2
      linarith
    rw [integral_sub hsubI (integrableOn_const measure_Ioc_lt_top.ne), hlen] at hA1
    rw [integral_add hsubI (integrableOn_const measure_Ioc_lt_top.ne), hlen] at hB1
    rw [abs_le]
    constructor <;> nlinarith
  have hcontg : ContinuousOn (fun t => Φ t - I t) (Icc 0 T) := by
    intro x hx
    obtain ⟨δ, hδ, hδg⟩ := hg 1 one_pos
    rw [Metric.continuousWithinAt_iff]
    intro e he
    refine ⟨min δ e, lt_min hδ he, fun y hy hyd => ?_⟩
    rw [Real.dist_eq] at hyd ⊢
    have hd := lt_min_iff.1 hyd
    rcases le_total y x with h | h
    · have := hδg y hy x hx h (by rw [abs_of_nonpos (by linarith)] at hd; linarith [hd.1])
      rw [abs_sub_comm]
      rw [abs_of_nonpos (by linarith)] at hd
      nlinarith [hd.2]
    · have := hδg x hx y hy h (by rw [abs_of_nonneg (by linarith)] at hd; linarith [hd.1])
      rw [abs_of_nonneg (by linarith)] at hd
      nlinarith [hd.2]
  have hderiv : ∀ x ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun t => Φ t - I t) 0 (Ici x) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδg⟩ := hg c hc
    have hlt : x < min (x + δ) T := lt_min (by linarith) hx.2
    filter_upwards [Ico_mem_nhdsGE hlt] with t' ht'
    have h1 : t' - x < δ := by have := (lt_min_iff.1 ht'.2).1; linarith
    have h2 := hδg x ⟨hx.1, hx.2.le⟩ t' ⟨hx.1.trans ht'.1, (lt_min_iff.1 ht'.2).2.le⟩ ht'.1 h1
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ t' - x by linarith [ht'.1])]
    exact h2
  intro t ht
  have := constant_of_has_deriv_right_zero hcontg hderiv t ht
  have h0 : I 0 = 0 := by simp [hI]
  simp only [h0] at this
  linarith

end Core

section Test

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {A : ℝ → X → X} {B : ℝ → X → ℝ} {K : Set X} {C : ℝ}

/-- `ℓ_r(ψ)` is integrable in `r` on `[0,T]` for a fixed `C¹` test supported in `K`. -/
theorem integrableOn_ellFun_fixed {ψ : X → ℝ} (hψ : ContDiff ℝ 1 ψ) (hK : IsCompact K)
    (hψK : ∀ z ∉ K, ψ z = 0 ∧ fderiv ℝ ψ z = 0) {T : ℝ}
    (hAm : Measurable (Function.uncurry A)) (hBm : Measurable (Function.uncurry B))
    (hA : ∀ r ∈ Icc 0 T, ∀ z ∈ K, ‖A r z‖ ≤ C) (hB : ∀ r ∈ Icc 0 T, ∀ z ∈ K, |B r z| ≤ C) :
    IntegrableOn (fun r => ellFun μ A B r ψ) (Icc 0 T) := by
  have hAr : ∀ r, Measurable (A r) := fun r => hAm.comp measurable_prodMk_left
  have hBr : ∀ r, Measurable (B r) := fun r => hBm.comp measurable_prodMk_left
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  obtain ⟨c1, hc1⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨c2, hc2⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  have hf0 : ∀ z : X, fderiv ℝ (fun _ : X => (0 : ℝ)) z = 0 := fun z => fderiv_const_apply 0
  have hm := aesm_ellFun_moving (μ := μ) (A := A) (B := B) (Q := fun _ => ψ)
    (hψ.continuous.comp continuous_snd) (hDc.comp continuous_snd) hAm hBm
  refine Measure.integrableOn_of_bounded
    (M := 2 * (max c2 0 + max c1 0) * C * (μ K).toReal) measure_Icc_lt_top.ne hm ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
  have := abs_ellFun_sub_le (μ := μ) (A := A) (B := B) (C := C) hψ
    (contDiff_const : ContDiff ℝ 1 fun _ : X => (0 : ℝ)) hK hψK (fun z _ => ⟨rfl, hf0 z⟩)
    (hAr r) (hBr r) (hA r hr) (hB r hr) (a := max c2 0 + max c1 0)
    (fun z => by
      rw [hf0, sub_zero]
      by_cases hz : z ∈ K
      · exact (hc2 z hz).trans (by linarith [le_max_left c2 0, le_max_right c1 0])
      · rw [(hψK z hz).2]; simp; positivity)
    (fun z => by
      rw [sub_zero]
      by_cases hz : z ∈ K
      · have := hc1 z hz; rw [Real.norm_eq_abs] at this
        exact this.trans (by linarith [le_max_left c1 0, le_max_right c2 0])
      · rw [(hψK z hz).1]; simp; positivity)
  rw [ellFun_zero, sub_zero] at this
  rwa [Real.norm_eq_abs]

end Test

section Main

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {A : ℝ → X → X} {B : ℝ → X → ℝ} {C : ℝ}

/-- **Abstract weak-form energy identity** (the corresponding source passage "chain rule, or time mollification"):
see the module docstring. -/
theorem energy_identity_cut {H : ℝ → X → ℝ} {T : ℝ} (hT : 0 ≤ T) {e χ : X → ℝ}
    (he : ContDiff ℝ 2 e) (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ z, 0 ≤ χ z) {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 3 Θ)
    (hΘc : ∀ a b, Θ a + deriv Θ a * (b - a) ≤ Θ b)
    (hH : Continuous (Function.uncurry H))
    (hHd : Continuous fun p : ℝ × X => fderiv ℝ (H p.1) p.2) (hH2 : ∀ s, ContDiff ℝ 2 (H s))
    (hAm : Measurable (Function.uncurry A)) (hBm : Measurable (Function.uncurry B))
    (hA : ∀ r ∈ Icc 0 T, ∀ z ∈ tsupport χ, ‖A r z‖ ≤ C)
    (hB : ∀ r ∈ Icc 0 T, ∀ z ∈ tsupport χ, |B r z| ≤ C)
    (hweak : ∀ ψ : X → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → ∀ t ∈ Icc 0 T,
      ∫ z, ψ z * H t z ∂μ = ∫ z, ψ z * H 0 z ∂μ + ∫ r in Icc 0 t, ellFun μ A B r ψ) :
    ∀ t ∈ Icc 0 T, (∫ z, χ z * Θ (e z * H t z) ∂μ) - ∫ z, χ z * Θ (e z * H 0 z) ∂μ =
      ∫ r in Ioc 0 t, ellFun μ A B r (fun z => e z * deriv Θ (e z * H r z) * χ z) := by
  set Θ1 : ℝ → ℝ := deriv Θ with hΘ1
  set Θ2 : ℝ → ℝ := deriv Θ1 with hΘ2
  have hΘ1c : ContDiff ℝ 2 Θ1 := by
    have h3 : ContDiff ℝ ((2 : ℕ) + 1 : ℕ) Θ := by simpa using hΘ
    exact (contDiff_succ_iff_deriv.1 h3).2.2
  have hΘ1d : ∀ y, HasDerivAt Θ1 (Θ2 y) y := fun y =>
    ((hΘ1c.differentiable (by norm_num)) y).hasDerivAt
  have hΘ2c : Continuous Θ2 := by
    exact hΘ1c.continuous_deriv (by norm_num)
  have hΘ1cont : Continuous Θ1 := hΘ1c.continuous
  set Ψ : ℝ → X → ℝ := fun s z => e z * Θ1 (e z * H s z) * χ z with hΨ
  have hec : Continuous e := he.continuous
  have hχcont : Continuous χ := hχ.continuous
  have hDe : Continuous (fderiv ℝ e) := he.continuous_fderiv (by norm_num)
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have hΨ2 : ∀ s, ContDiff ℝ 2 (Ψ s) := fun s =>
    (he.mul (hΘ1c.comp (he.mul (hH2 s)))).mul hχ
  have hKc : IsCompact (tsupport χ) := hχc
  have hΨK : ∀ s, ∀ z ∉ tsupport χ, Ψ s z = 0 ∧ fderiv ℝ (Ψ s) z = 0 := by
    intro s z hz
    refine ⟨by simp [hΨ, image_eq_zero_of_notMem_tsupport hz], fderiv_of_notMem_tsupport ℝ ?_⟩
    intro h
    exact hz (tsupport_mul_subset_right h)
  have hΨcs : ∀ s, HasCompactSupport (Ψ s) := fun s => hχc.mul_left
  -- derivative formula
  set D : ℝ → X → (X →L[ℝ] ℝ) := fun s z =>
    (e z * Θ1 (e z * H s z)) • fderiv ℝ χ z + χ z • (Θ1 (e z * H s z) • fderiv ℝ e z +
      e z • (Θ2 (e z * H s z) • (e z • fderiv ℝ (H s) z + H s z • fderiv ℝ e z))) with hD
  have hDΨ : ∀ s z, fderiv ℝ (Ψ s) z = D s z := by
    intro s z
    have hd := hH2 s
    have h1 : HasFDerivAt (fun z => e z * H s z)
        (e z • fderiv ℝ (H s) z + H s z • fderiv ℝ e z) z :=
      ((he.differentiable (by norm_num)) z).hasFDerivAt.mul
        ((hd.differentiable (by norm_num)) z).hasFDerivAt
    have h2 : HasFDerivAt (fun z => Θ1 (e z * H s z))
        (Θ2 (e z * H s z) • (e z • fderiv ℝ (H s) z + H s z • fderiv ℝ e z)) z :=
      (hΘ1d _).comp_hasFDerivAt z h1
    have h3 : HasFDerivAt (fun z => e z * Θ1 (e z * H s z))
        (e z • (Θ2 (e z * H s z) • (e z • fderiv ℝ (H s) z + H s z • fderiv ℝ e z)) +
          Θ1 (e z * H s z) • fderiv ℝ e z) z := by
      have := ((he.differentiable (by norm_num)) z).hasFDerivAt.mul h2
      convert this using 1
    have h4 := h3.mul ((hχ.differentiable (by norm_num)) z).hasFDerivAt
    refine h4.fderiv.trans ?_
    simp only [hD]
    module
  have hDcont : Continuous fun p : ℝ × X => D p.1 p.2 := by
    simp only [hD]
    have := hH.comp (continuous_fst.prodMk continuous_snd)
    fun_prop
  have hH' : Continuous fun p : ℝ × X => H p.1 p.2 := hH
  have hΨc : Continuous (Function.uncurry Ψ) := by
    simp only [hΨ, Function.uncurry]
    fun_prop
  have hΨd : Continuous fun p : ℝ × X => fderiv ℝ (Ψ p.1) p.2 := by
    simp only [hDΨ]; exact hDcont
  have hci : ∀ g : X → ℝ, Continuous g → Integrable (fun z => χ z * g z) μ := fun g hg =>
    (hχcont.mul hg).integrable_of_hasCompactSupport hχc.mul_right
  have hΘcont : Continuous Θ := hΘ.continuous
  have hΦi : ∀ s, Integrable (fun z => χ z * Θ (e z * H s z)) μ := fun s =>
    hci _ (hΘcont.comp (hec.mul (hH.comp (continuous_const.prodMk continuous_id))))
  have hHs : ∀ s, Continuous (H s) := fun s => (hH2 s).continuous
  have hΨint : ∀ u g, Continuous g → Integrable (fun z => Ψ u z * g z) μ := fun u g hg =>
    ((hΨ2 u).continuous.mul hg).integrable_of_hasCompactSupport (hΨcs u).mul_right
  have weak_diff : ∀ s ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, s ≤ t' → ∀ u ∈ Icc (0 : ℝ) T,
      ∫ z, Ψ u z * (H t' z - H s z) ∂μ = ∫ r in Ioc s t', ellFun μ A B r (Ψ u) := by
    intro s hs t' ht' hst u hu
    have h1 := hweak (Ψ u) (hΨ2 u) (hΨcs u) t' ht'
    have h2 := hweak (Ψ u) (hΨ2 u) (hΨcs u) s hs
    have hint := integrableOn_ellFun_fixed (μ := μ) (A := A) (B := B) (C := C)
      ((hΨ2 u).of_le (by norm_num)) hKc (hΨK u) hAm hBm hA hB
    have hu' : Icc 0 s ∪ Ioc s t' = Icc 0 t' := Icc_union_Ioc_eq_Icc hs.1 hst
    have hdisj : Disjoint (Icc 0 s) (Ioc s t') :=
      Set.disjoint_left.2 fun r h1 h2 => absurd h1.2 (not_le.2 h2.1)
    have hsp := setIntegral_union (μ := volume) hdisj measurableSet_Ioc
      (hint.mono_set (fun r hr => ⟨hr.1, hr.2.trans hs.2⟩))
      (hint.mono_set (fun r hr => ⟨hs.1.trans hr.1.le, hr.2.trans ht'.2⟩))
    rw [hu'] at hsp
    simp only [mul_sub]
    rw [integral_sub (hΨint u _ (hHs t')) (hΨint u _ (hHs s)), h1, h2, hsp]
    ring
  have hsand : ∀ s ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, s ≤ t' →
      (∫ r in Ioc s t', ellFun μ A B r (Ψ s)) ≤
        (∫ z, χ z * Θ (e z * H t' z) ∂μ) - ∫ z, χ z * Θ (e z * H s z) ∂μ ∧
      (∫ z, χ z * Θ (e z * H t' z) ∂μ) - ∫ z, χ z * Θ (e z * H s z) ∂μ ≤
        ∫ r in Ioc s t', ellFun μ A B r (Ψ t') := by
    intro s hs t' ht' hst
    rw [← integral_sub (hΦi t') (hΦi s)]
    have hdi : Integrable (fun z => χ z * Θ (e z * H t' z) - χ z * Θ (e z * H s z)) μ :=
      (hΦi t').sub (hΦi s)
    have hHd : ∀ u, Integrable (fun z => Ψ u z * (H t' z - H s z)) μ := fun u =>
      hΨint u _ ((hHs t').sub (hHs s))
    constructor
    · rw [← weak_diff s hs t' ht' hst s hs]
      refine integral_mono (hHd s) hdi fun z => ?_
      have := hΘc (e z * H s z) (e z * H t' z)
      have h0 := hχ0 z
      have := mul_le_mul_of_nonneg_left (show Θ1 (e z * H s z) * (e z * H t' z - e z * H s z) ≤
        Θ (e z * H t' z) - Θ (e z * H s z) by linarith) h0
      calc Ψ s z * (H t' z - H s z)
          = χ z * (Θ1 (e z * H s z) * (e z * H t' z - e z * H s z)) := by simp only [hΨ]; ring
        _ ≤ _ := by linarith
    · rw [← weak_diff s hs t' ht' hst t' ht']
      refine integral_mono hdi (hHd t') fun z => ?_
      have := hΘc (e z * H t' z) (e z * H s z)
      have h0 := hχ0 z
      have := mul_le_mul_of_nonneg_left (show Θ (e z * H t' z) - Θ (e z * H s z) ≤
        Θ1 (e z * H t' z) * (e z * H t' z - e z * H s z) by linarith) h0
      calc _ ≤ χ z * (Θ1 (e z * H t' z) * (e z * H t' z - e z * H s z)) := by linarith
        _ = Ψ t' z * (H t' z - H s z) := by simp only [hΨ]; ring
  exact energy_core (μ := μ) (A := A) (B := B) (C := C) (K := tsupport χ) hT hKc hΨc hΨd
    (fun s => (hΨ2 s).of_le (by norm_num)) hΨK hAm hBm hA hB hsand

end Main

end TerminalFieldCoulomb.Hierarchy
