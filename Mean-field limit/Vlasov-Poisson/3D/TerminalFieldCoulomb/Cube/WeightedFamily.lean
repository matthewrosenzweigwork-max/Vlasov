import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalWeightUnif

/-!
# `ω`-dependent initial family: `C²` and polynomial-weight bounds of the marked marginals
(auxiliary to `cube_smooth_regularity`, the corresponding source passage)

The registered `zetaAux_markedMarginal_C2` and `zetaAux_markedMarginal_polyWeight_unif` treat the
transported marginal `z ↦ ∫ G₀(Ψ_ω z) dP` for one fixed initial density `G₀`. The path-weighted
density of the corresponding source passage/the corresponding source passage is `z ↦ ∫ G₀(Ψ_ω z) · exp(-d I_ω(Ψ_ω z)) dP` with a path functional `I_ω`, i.e. a
family `Gf ω = G₀ · exp(-d I_ω)`. The proofs of the registered statements use `G₀` only through
`C²`-regularity, the sup bounds `a₀, a₁, a₂`, the support radius `R` and joint measurability; the
two theorems below are those proofs verbatim with `G₀` replaced by a jointly measurable family `Gf`
that is `C²` for each `ω`, bounded with its first two derivatives by `a₀, a₁, a₂` and supported in
the ball of radius `R`, uniformly in `ω`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Family

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
/-- **`C²` of the marked marginal of an `ω`-dependent family**: see the module docstring. -/
theorem zetaAux_family_markedMarginal_C2 [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {a₀ a₁ a₂ R : ℝ} (hR0 : 0 ≤ R) {T : ℝ}
    (hT : 0 ≤ T) (B : ℝ) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m)),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
        (fun s => W' s ω) y t) = y) →
      (Measurable fun p : Ω × PS (k + m) => Ψ p.1 p.2) →
      ∀ (Gf : Ω → PS (k + m) → ℝ), (Measurable fun q : Ω × PS (k + m) => Gf q.1 q.2) →
        (∀ ω, ContDiff ℝ 2 (Gf ω)) → (∀ ω z, ‖Gf ω z‖ ≤ a₀) → (∀ ω z, ‖fderiv ℝ (Gf ω) z‖ ≤ a₁) →
        (∀ ω z, ‖fderiv ℝ (fderiv ℝ (Gf ω)) z‖ ≤ a₂) → (∀ ω y, Gf ω y ≠ 0 → ‖y‖ ≤ R) →
      ∀ {w : Phase1 → ℝ}, Measurable w → (∀ z, |w z| ≤ B) →
        ContDiff ℝ 2 (markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w) ∧
        (∀ Zk, ‖markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w Zk‖ ≤ c₀) ∧
        (∀ Zk, ‖fderiv ℝ (markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w) Zk‖ ≤ c₁) ∧
        (∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w)) Zk‖ ≤
          c₂) := by
  obtain ⟨B₁, B₂, hBΨ⟩ := exists_zetaAux_Psi_C2 hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂
    (k + m) T
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_unif (N := k + m) hψ hξ hζ ha hb hbpos
    hE.toIsLipSpaceField hEM ν hT hR0
  set Abar : ℝ := Real.exp (|B₁| * T) with hAbar
  set Lbar : ℝ := |B₂| * T * Real.exp (3 * |B₁| * T) with hLbar
  set Vm : ℝ := (((volume (closedBall (0 : Space) ρ)) * volume (closedBall (0 : Space) ρ)) ^ m).toReal
    with hVm
  set ℓn : ℝ := ‖markEmbed k m‖ with hℓn
  set cu : ℝ := |B| ^ m with hcu
  have hAbar0 : 0 ≤ Abar := (Real.exp_pos _).le
  have hLbar0 : 0 ≤ Lbar := by positivity
  refine ⟨a₀ * cu * Vm, a₁ * Abar * ℓn * cu * Vm,
    (a₂ * Abar * Abar + a₁ * Lbar) * ℓn * ℓn * cu * Vm, ?_⟩
  intro t ht Ψ hΨ hjm Gf hGm hGC hG0 hG1 hG2 hGs w hw hwB
  have hu : Measurable fun Z' : Fin m → Phase1 => ∏ j, w (Z' j) := measurable_prod_mark hw
  have hucu : ∀ Z' : Fin m → Phase1, |∏ j, w (Z' j)| ≤ cu := fun Z' => by
    have := abs_prod_mark_le (m := m) hwB Z'
    exact this.trans (pow_le_pow_left₀ ((abs_nonneg _).trans (hwB 0)) (le_abs_self B) m)
  have hexp1 : Real.exp (B₁ * t) ≤ Abar := Real.exp_le_exp.2 (by
    have := ht.1; have := ht.2
    nlinarith [le_abs_self B₁, abs_nonneg B₁])
  have hexp3 : Real.exp (3 * B₁ * t) ≤ Real.exp (3 * |B₁| * T) := Real.exp_le_exp.2 (by
    have := ht.1; have := ht.2
    nlinarith [le_abs_self B₁, abs_nonneg B₁])
  have hLt : B₂ * t * Real.exp (3 * B₁ * t) ≤ Lbar := by
    have h1 : B₂ * t ≤ |B₂| * T := by
      have := ht.1; have := ht.2
      nlinarith [le_abs_self B₂, abs_nonneg B₂]
    calc B₂ * t * Real.exp (3 * B₁ * t) ≤ |B₂| * T * Real.exp (3 * B₁ * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Lbar := mul_le_mul_of_nonneg_left hexp3 (by positivity)
  have hper : ∀ ω, ContDiff ℝ 2 (fun z => Ψ ω z) ∧
      (∀ z, ‖fderiv ℝ (fun z => Ψ ω z) z‖ ≤ Abar) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Ψ ω z)) z‖ ≤ Lbar := fun ω => by
    obtain ⟨c1, c2, c3⟩ := hBΨ (hW'.cont ω) (hW'.zero ω) ht (Ψ ω) (hΨ ω)
    exact ⟨c1, fun z => (c2 z).trans hexp1, fun z => (c3 z).trans hLt⟩
  have hcomp := fun ω => contDiff_two_comp_bounds (hper ω).1 (hGC ω) (hper ω).2.1 (hper ω).2.2 (hG1 ω) (hG2 ω)
  have hst := fun ω => marginal_stage1_box (k := k) (m := m)
    (g := fun z => Gf ω (Ψ ω z)) (hcomp ω).1 (a₀ := a₀) (fun z => hG0 ω _)
    (a₁ := a₁ * Abar) (a₂ := a₂ * Abar * Abar + a₁ * Lbar) (hcomp ω).2.1 (hcomp ω).2.2
    (ρ := ρ) (noiseVel ν (fun s => W' s ω) t) (∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s)
    (fun z hz => let h := hbox ht (hW'.cont ω) (hW'.zero ω) (Ψ ω) (hΨ ω) (hGs ω) hz; ⟨h.1, h.2⟩)
    hu hucu
  -- stage 2: the expectation over the noise
  set hω : Ω → (Fin k → Phase1) → ℝ := fun ω Zk =>
    ∫ Z', Gf ω (Ψ ω ((markSplit k m).symm (Zk, Z'))) * ∏ j, w (Z' j) with hhω
  have hmeasF : Measurable fun q : (Ω × (Fin k → Phase1)) × (Fin m → Phase1) =>
      Gf q.1.1 (Ψ q.1.1 ((markSplit k m).symm (q.1.2, q.2))) * ∏ j, w (q.2 j) :=
    (hGm.comp ((measurable_fst.comp measurable_fst).prodMk (hjm.comp
      ((measurable_fst.comp measurable_fst).prodMk ((markSplit k m).symm.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))).mul
      (hu.comp measurable_snd)
  have := sigmaFinite_volume_pi m
  have hmω : Measurable fun p : Ω × (Fin k → Phase1) => hω p.1 p.2 :=
    (hmeasF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Fin m → Phase1)))).measurable
  obtain ⟨e1, -, -, e4, e5⟩ := expect_contDiff_two (P := P) (g := hω) hmω
    (fun ω => (hst ω).1) (M₀ := a₀ * cu * Vm) (M₁ := a₁ * Abar * ℓn * cu * Vm)
    (M₂ := (a₂ * Abar * Abar + a₁ * Lbar) * ℓn * ℓn * cu * Vm) (fun ω Zk => (hst ω).2.1 Zk)
    (fun ω Zk => (hst ω).2.2.1 Zk) (fun ω Zk => (hst ω).2.2.2.1 Zk)
  -- Fubini: `H_k = E_ω hω`
  have hfub : ∀ Zk, markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w Zk = ∫ ω, hω ω Zk ∂P := by
    intro Zk
    have := sigmaFinite_volume_pi m
    set F : (Fin m → Phase1) → Ω → ℝ := fun Z' ω =>
      Gf ω (Ψ ω ((markSplit k m).symm (Zk, Z'))) * ∏ j, w (Z' j) with hF
    have hFm : Measurable (Function.uncurry F) := by
      have := hmeasF.comp (show Measurable fun p : (Fin m → Phase1) × Ω => ((p.2, Zk), p.1) from
        (measurable_snd.prodMk measurable_const).prodMk measurable_fst)
      exact this
    have hint : Integrable (Function.uncurry F) ((volume : Measure (Fin m → Phase1)).prod P) := by
      rw [integrable_prod_iff' hFm.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun ω => (hst ω).2.2.2.2.1 Zk, ?_⟩
      refine Integrable.mono' (integrable_const (a₀ * cu * Vm))
        ((hFm.norm.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure (Fin m → Phase1)))
          ).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hst ω).2.2.2.2.2 Zk
    have hsw := integral_integral_swap hint
    calc markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w Zk
        = ∫ Z', ∫ ω, F Z' ω ∂P := by
          unfold markedMarginal
          refine integral_congr_ae (Eventually.of_forall fun Z' => ?_)
          simp only [hF]
          rw [integral_mul_const]
      _ = ∫ ω, (∫ Z', F Z' ω) ∂P := hsw
      _ = ∫ ω, hω ω Zk ∂P := rfl
  have hHfun : markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w =
      fun Zk => ∫ ω, hω ω Zk ∂P := funext hfub
  rw [hHfun]
  refine ⟨e1, fun Zk => ?_, e4, e5⟩
  exact norm_integral_le_of_bound (fun ω => (hst ω).2.1 Zk)


set_option maxHeartbeats 1600000 in
/-- **Polynomial-weight bounds of the marked marginal of an `ω`-dependent family**: see the module
docstring. -/
theorem zetaAux_family_markedMarginal_polyWeight_unif [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {a₀ a₁ a₂ R : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hR0 : 0 ≤ R) {T : ℝ}
    (hT : 0 ≤ T) (B : ℝ) (p : ℕ) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m)),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
        (fun s => W' s ω) y t) = y) →
      (Measurable fun p : Ω × PS (k + m) => Ψ p.1 p.2) →
      ∀ (Gf : Ω → PS (k + m) → ℝ), (Measurable fun q : Ω × PS (k + m) => Gf q.1 q.2) →
        (∀ ω, ContDiff ℝ 2 (Gf ω)) → (∀ ω z, ‖Gf ω z‖ ≤ a₀) → (∀ ω z, ‖fderiv ℝ (Gf ω) z‖ ≤ a₁) →
        (∀ ω z, ‖fderiv ℝ (fderiv ℝ (Gf ω)) z‖ ≤ a₂) → (∀ ω y, Gf ω y ≠ 0 → ‖y‖ ≤ R) →
      ∀ {w : Phase1 → ℝ}, Measurable w → (∀ z, |w z| ≤ B) →
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w Zk‖ₑ ≤ ENNReal.ofReal c₀) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w) Zk‖ₑ ≤
              ENNReal.ofReal c₁) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w)) Zk‖ₑ ≤
              ENNReal.ofReal c₂) := by
  obtain ⟨B₁, B₂, hBΨ⟩ := exists_zetaAux_Psi_C2 hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂
    (k + m) T
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_unif (N := k + m) hψ hξ hζ ha hb hbpos
    hE.toIsLipSpaceField hEM ν hT hR0
  obtain ⟨Cu, hCu⟩ := integral_pow_noiseMajorant_le_unif hW' (T := T) (c := 1 + ρ)
    (by positivity) p
  set Abar : ℝ := Real.exp (|B₁| * T) with hAbar
  set Lbar : ℝ := |B₂| * T * Real.exp (3 * |B₁| * T) with hLbar
  set A₁ : ℝ := a₁ * Abar with hA₁
  set A₂ : ℝ := a₂ * Abar * Abar + a₁ * Lbar with hA₂
  set ℓ := markEmbed k m with hℓ
  set ℓn : ℝ := ‖ℓ‖ with hℓn
  set cu : ℝ := |B| ^ m with hcu
  set κ : ℝ := noiseKappa ν with hκ
  set V : ℝ := ((volume : Measure (PS (k + m))) (closedBall 0 ρ)).toReal with hV
  have hAbar0 : 0 ≤ Abar := (Real.exp_pos _).le
  have hLbar0 : 0 ≤ Lbar := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hcu0 : 0 ≤ cu := by positivity
  have hℓn0 : 0 ≤ ℓn := norm_nonneg _
  have hκ1 : 1 ≤ κ := one_le_noiseKappa ν
  have hκ0 : 0 ≤ κ := by linarith
  refine ⟨cu * (a₀ * κ ^ p * Cu * V), (cu * ℓn) * (A₁ * κ ^ p * Cu * V),
    (cu * ℓn * ℓn) * (A₂ * κ ^ p * Cu * V), ?_⟩
  intro t ht Ψ hΨ hjm Gf hGm hGC hG0 hG1 hG2 hGs w hw hwB
  -- per-noise regularity
  have hexp1 : Real.exp (B₁ * t) ≤ Abar := Real.exp_le_exp.2 (by
    have := ht.1; have := ht.2
    nlinarith [le_abs_self B₁, abs_nonneg B₁])
  have hexp3 : Real.exp (3 * B₁ * t) ≤ Real.exp (3 * |B₁| * T) := Real.exp_le_exp.2 (by
    have := ht.1; have := ht.2
    nlinarith [le_abs_self B₁, abs_nonneg B₁])
  have hLt : B₂ * t * Real.exp (3 * B₁ * t) ≤ Lbar := by
    have h1 : B₂ * t ≤ |B₂| * T := by
      have := ht.1; have := ht.2
      nlinarith [le_abs_self B₂, abs_nonneg B₂]
    calc B₂ * t * Real.exp (3 * B₁ * t) ≤ |B₂| * T * Real.exp (3 * B₁ * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Lbar := mul_le_mul_of_nonneg_left hexp3 (by positivity)
  have hper : ∀ ω, ContDiff ℝ 2 (fun z => Ψ ω z) ∧
      (∀ z, ‖fderiv ℝ (fun z => Ψ ω z) z‖ ≤ Abar) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Ψ ω z)) z‖ ≤ Lbar := fun ω => by
    obtain ⟨c1, c2, c3⟩ := hBΨ (hW'.cont ω) (hW'.zero ω) ht (Ψ ω) (hΨ ω)
    exact ⟨c1, fun z => (c2 z).trans hexp1, fun z => (c3 z).trans hLt⟩
  set g : Ω → PS (k + m) → ℝ := fun ω z => Gf ω (Ψ ω z) with hg
  have hcomp : ∀ ω, ContDiff ℝ 2 (g ω) ∧ (∀ z, ‖fderiv ℝ (g ω) z‖ ≤ A₁) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (g ω)) z‖ ≤ A₂ := fun ω =>
    contDiff_two_comp_bounds (hper ω).1 (hGC ω) (hper ω).2.1 (hper ω).2.2 (hG1 ω) (hG2 ω)
  -- support sets
  set S : Ω → Set (PS (k + m)) := fun ω => {z | ‖z.2 - noiseVel ν (fun s => W' s ω) t‖ ≤ ρ ∧
    ‖z.1 - ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s‖ ≤ ρ} with hS
  have hSc : ∀ ω, IsClosed (S ω) := fun ω =>
    (isClosed_le (continuous_snd.sub continuous_const).norm continuous_const).inter
      (isClosed_le (continuous_fst.sub continuous_const).norm continuous_const)
  have hsupp0 : ∀ ω, support (g ω) ⊆ S ω := fun ω z hz =>
    hbox ht (hW'.cont ω) (hW'.zero ω) (Ψ ω) (hΨ ω) (hGs ω) hz
  have hts : ∀ ω, tsupport (g ω) ⊆ S ω := fun ω => closure_minimal (hsupp0 ω) (hSc ω)
  have hsupp1 : ∀ ω, support (fderiv ℝ (g ω)) ⊆ S ω := fun ω =>
    (support_fderiv_subset ℝ).trans (hts ω)
  have hsupp2 : ∀ ω, support (fderiv ℝ (fderiv ℝ (g ω))) ⊆ S ω := fun ω =>
    (support_fderiv_subset ℝ).trans ((tsupport_fderiv_subset ℝ).trans (hts ω))
  set r : Ω → ℝ := fun ω => κ * (1 + ρ + noiseMajorant W' t ω) with hr
  have hr0 : ∀ ω, 0 ≤ r ω := fun ω => by
    have := noiseMajorant_nonneg W' t ω; positivity
  have hrad : ∀ ω z, z ∈ S ω → 1 + ‖z‖ ≤ r ω := fun ω z hz =>
    one_add_norm_le_noiseRadius ν (hW'.cont ω) hz.1 hz.2
  -- measurability
  have hgm : Measurable fun q : Ω × PS (k + m) => g q.1 q.2 :=
    hGm.comp (measurable_fst.prodMk hjm)
  have hd1 : ∀ ω z, DifferentiableAt ℝ (g ω) z := fun ω z =>
    ((hcomp ω).1.differentiable (by norm_num)) z
  have hd2 : ∀ ω z, DifferentiableAt ℝ (fderiv ℝ (g ω)) z := fun ω z =>
    (((hcomp ω).1.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have mj1 : Measurable fun q : Ω × PS (k + m) => fderiv ℝ (g q.1) q.2 :=
    measurable_fderiv_joint hgm hd1
  have mj2 : Measurable fun q : Ω × PS (k + m) => fderiv ℝ (fderiv ℝ (g q.1)) q.2 :=
    measurable_fderiv_joint (Φ := fun ω => fderiv ℝ (g ω)) mj1 hd2
  -- the weighted box bound, uniform in `t`
  have hHaar : (volume : Measure (PS (k + m))).IsAddHaarMeasure := by
    have h1 : (volume : Measure (Cfg (k + m))).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (μ := fun _ : Fin (k + m) => (volume : Measure Space))
    show ((volume : Measure (Cfg (k + m))).prod (volume : Measure (Cfg (k + m)))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hCu0 : 0 ≤ Cu := (integral_nonneg fun ω => by
    have := noiseMajorant_nonneg W' t ω; positivity).trans (hCu t ht)
  have key : ∀ (D : Ω → PS (k + m) → ℝ) (A : ℝ), 0 ≤ A → Measurable (fun q : Ω × PS (k + m) => D q.1 q.2) →
      (∀ ω z, 0 ≤ D ω z) → (∀ ω z, D ω z ≤ A) → (∀ ω z, D ω z ≠ 0 → z ∈ S ω) →
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ∫⁻ ω, ENNReal.ofReal (D ω y) ∂P ≤
        ENNReal.ofReal (A * κ ^ p * Cu * V) := by
    intro D A hA0 hDm hD0 hDA hDS
    have hint : Integrable (fun ω => A * r ω ^ p) P := by
      refine ((integrable_pow_noiseMajorant hW' t (c := 1 + ρ) (by positivity) p).const_mul
        (A * κ ^ p)).congr (Eventually.of_forall fun ω => ?_)
      simp only [hr, mul_pow]; ring
    have hE1 : ∫⁻ ω, ENNReal.ofReal (A * r ω ^ p) ∂P ≤ ENNReal.ofReal (A * κ ^ p * Cu) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by
        have := hr0 ω; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : ∫ ω, A * r ω ^ p ∂P = A * κ ^ p * ∫ ω, (1 + ρ + noiseMajorant W' t ω) ^ p ∂P := by
        rw [← integral_const_mul]; congr 1; funext ω; simp only [hr, mul_pow]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hCu t ht) (by positivity)
    calc ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ∫⁻ ω, ENNReal.ofReal (D ω y) ∂P
        ≤ (∫⁻ ω, ENNReal.ofReal (A * r ω ^ p) ∂P) *
            (volume : Measure (PS (k + m))) (closedBall 0 ρ) :=
          lintegral_polyWeight_lintegral_le_of_box hDm hD0 hDA
            (fun ω => ⟨noiseVel ν (fun s => W' s ω) t,
              ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s, fun z hz => hDS ω z hz⟩)
            (fun ω z hz => hrad ω z (hDS ω z hz)) p
      _ ≤ ENNReal.ofReal (A * κ ^ p * Cu) * ENNReal.ofReal V := by
          rw [hV, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
          gcongr
      _ = ENNReal.ofReal (A * κ ^ p * Cu * V) := (ENNReal.ofReal_mul (by positivity)).symm
  -- the product representation over `(Z', ω)`
  set u : (Fin m → Phase1) → ℝ := fun Z' => ∏ j, w (Z' j) with hu
  have hum : Measurable u := measurable_prod_mark hw
  have hucu : ∀ Z', |u Z'| ≤ cu := fun Z' =>
    (abs_prod_mark_le (m := m) hwB Z').trans
      (pow_le_pow_left₀ ((abs_nonneg _).trans (hwB 0)) (le_abs_self B) m)
  set μ' : Measure ((Fin m → Phase1) × Ω) := (volume : Measure (Fin m → Phase1)).prod P with hμ'
  set F : (Fin m → Phase1) × Ω → (Fin k → Phase1) → ℝ := fun q Zk =>
    g q.2 ((markSplit k m).symm (Zk, q.1)) * u q.1 with hF
  have hFe : ∀ q : (Fin m → Phase1) × Ω, F q = fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1)) * u q.1 :=
    fun q => by funext Zk; simp only [hF]; rw [markSplit_symm_eq k m Zk q.1]
  have hgaff : ∀ q : (Fin m → Phase1) × Ω, ContDiff ℝ 2 (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1))) :=
    fun q => (hcomp q.2).1.comp (ℓ.contDiff.add contDiff_const)
  have hFC : ∀ q : (Fin m → Phase1) × Ω, ContDiff ℝ 2 (F q) := fun q => by
    rw [hFe]; exact (hgaff q).mul contDiff_const
  have hFd1 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), fderiv ℝ (F q) Zk =
      u q.1 • fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1))) Zk :=
    fun q Zk => by
      rw [hFe]
      exact fderiv_mul_const (((hgaff q).differentiable (by norm_num)) Zk) _
  have hFd2 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), fderiv ℝ (fderiv ℝ (F q)) Zk =
      u q.1 • fderiv ℝ (fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1)))) Zk := by
    intro q Zk
    have : fderiv ℝ (F q) = fun Zk =>
        u q.1 • fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1))) Zk :=
      funext (hFd1 q)
    rw [this]
    have hC1 : ContDiff ℝ 1 (fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1)))) :=
      (hgaff q).fderiv_right (m := 1) (by norm_num)
    exact fderiv_const_smul ((hC1.differentiable (by norm_num)) Zk) (u q.1)
  have hFb0 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖F q Zk‖ ≤ cu * ‖g q.2 ((markSplit k m).symm (Zk, q.1))‖ := by
    intro q Zk
    simp only [hF, norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hucu _) (norm_nonneg _)
  have hFb1 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖fderiv ℝ (F q) Zk‖ ≤
      cu * ℓn * ‖fderiv ℝ (g q.2) ((markSplit k m).symm (Zk, q.1))‖ := by
    intro q Zk
    rw [hFd1, norm_smul, Real.norm_eq_abs, markSplit_symm_eq k m Zk q.1]
    have := (norm_fderiv_comp_affine_le (hcomp q.2).1 ℓ ((markSplit k m).symm (0, q.1)) Zk).1
    calc |u q.1| * ‖fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1))) Zk‖
        ≤ cu * (‖fderiv ℝ (g q.2) (ℓ Zk + (markSplit k m).symm (0, q.1))‖ * ℓn) :=
          mul_le_mul (hucu _) this (norm_nonneg _) hcu0
      _ = _ := by ring
  have hFb2 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖fderiv ℝ (fderiv ℝ (F q)) Zk‖ ≤
      cu * ℓn * ℓn * ‖fderiv ℝ (fderiv ℝ (g q.2)) ((markSplit k m).symm (Zk, q.1))‖ := by
    intro q Zk
    rw [hFd2, markSplit_symm_eq k m Zk q.1]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    have := (norm_fderiv_comp_affine_le (hcomp q.2).1 ℓ ((markSplit k m).symm (0, q.1)) Zk).2
    calc |u q.1| * ‖fderiv ℝ (fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1)))) Zk‖
        ≤ cu * (‖fderiv ℝ (fderiv ℝ (g q.2)) (ℓ Zk + (markSplit k m).symm (0, q.1))‖ * ℓn * ℓn) :=
          mul_le_mul (hucu _) this (ContinuousLinearMap.opNorm_nonneg _) hcu0
      _ = _ := by ring
  -- an integrable domination over `(Z', ω)`
  set L : ℕ := Module.finrank ℝ (Fin m → Phase1) + 1 with hL
  have hLr : (Module.finrank ℝ (Fin m → Phase1) : ℝ) < (L : ℝ) := by simp [hL]
  have := isAddHaar_volume_markCarrier m
  have hwint : Integrable (fun Z' : Fin m → Phase1 => (1 + ‖Z'‖) ^ (-(L : ℝ))) volume :=
    integrable_one_add_norm hLr
  have hrint : Integrable (fun ω => r ω ^ L) P :=
    ((integrable_pow_noiseMajorant hW' t (c := 1 + ρ) (by positivity) L).const_mul
      (κ ^ L)).congr (Eventually.of_forall fun ω => by simp only [hr, mul_pow])
  set β : (Fin m → Phase1) × Ω → ℝ := fun q => (1 + ‖q.1‖) ^ (-(L : ℝ)) * r q.2 ^ L with hβ
  have hbint : Integrable β μ' := hwint.mul_prod hrint
  have hdom : ∀ (D : Ω → PS (k + m) → ℝ) (A : ℝ), (∀ ω z, 0 ≤ D ω z) → (∀ ω z, D ω z ≤ A) →
      (∀ ω z, D ω z ≠ 0 → z ∈ S ω) →
      ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), D q.2 ((markSplit k m).symm (Zk, q.1)) ≤ A * β q := by
    intro D A hD0 hDA hDS q Zk
    exact le_mul_weight_factor L (hD0 _ _) (hDA _ _) (norm_nonneg _) (hr0 _) fun hd => by
      linarith [norm_le_norm_markSplit_symm' Zk q.1, hrad _ _ (hDS _ _ hd)]
  have hS0 : ∀ ω z, ‖g ω z‖ ≠ 0 → z ∈ S ω := fun ω z h => hsupp0 ω (norm_ne_zero_iff.1 h)
  have hS1 : ∀ ω z, ‖fderiv ℝ (g ω) z‖ ≠ 0 → z ∈ S ω := fun ω z h =>
    hsupp1 ω (norm_ne_zero_iff.1 h)
  have hS2 : ∀ ω z, ‖fderiv ℝ (fderiv ℝ (g ω)) z‖ ≠ 0 → z ∈ S ω := fun ω z h =>
    hsupp2 ω fun h0 => h (by rw [h0]; exact ContinuousLinearMap.opNorm_zero)
  have hg0 : ∀ ω z, ‖g ω z‖ ≤ a₀ := fun ω z => hG0 ω _
  have hg1 : ∀ ω z, ‖fderiv ℝ (g ω) z‖ ≤ A₁ := fun ω z => (hcomp ω).2.1 z
  have hg2 : ∀ ω z, ‖fderiv ℝ (fderiv ℝ (g ω)) z‖ ≤ A₂ := fun ω z => (hcomp ω).2.2 z
  have hFm : Measurable fun q : ((Fin m → Phase1) × Ω) × (Fin k → Phase1) => F q.1 q.2 :=
    (hgm.comp ((measurable_snd.comp measurable_fst).prodMk ((markSplit k m).symm.measurable.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))).mul
      (hum.comp (measurable_fst.comp measurable_fst))
  have hB0 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖F q Zk‖ ≤ cu * a₀ * β q := fun q Zk => (hFb0 q Zk).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (hdom (fun ω z => ‖g ω z‖) a₀ (fun _ _ => norm_nonneg _) hg0 hS0 q Zk) hcu0)
  have hB1 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖fderiv ℝ (F q) Zk‖ ≤ cu * ℓn * A₁ * β q := fun q Zk => (hFb1 q Zk).trans (by
    rw [mul_assoc (cu * ℓn)]; exact mul_le_mul_of_nonneg_left
      (hdom (fun ω z => ‖fderiv ℝ (g ω) z‖) A₁ (fun _ _ => norm_nonneg _) hg1 hS1 q Zk)
      (by positivity))
  have hB2 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖fderiv ℝ (fderiv ℝ (F q)) Zk‖ ≤ cu * ℓn * ℓn * A₂ * β q := fun q Zk =>
    (hFb2 q Zk).trans (by
      rw [mul_assoc (cu * ℓn * ℓn)]; exact mul_le_mul_of_nonneg_left
        (hdom (fun ω z => ‖fderiv ℝ (fderiv ℝ (g ω)) z‖) A₂ (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) hg2 hS2 q Zk)
        (by positivity))
  obtain ⟨-, e2, e3, -, -⟩ := expect_contDiff_two_dom (P := μ') hFm hFC
    (hbint.const_mul (cu * a₀)) (hbint.const_mul (cu * ℓn * A₁))
    (hbint.const_mul (cu * ℓn * ℓn * A₂)) hB0 hB1 hB2
  have hFint : ∀ Zk, Integrable (fun q => F q Zk) μ' := fun Zk =>
    Integrable.mono' (hbint.const_mul (cu * a₀))
      (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun q => hB0 q Zk)
  have hHrep : ∀ Zk, markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w Zk =
      ∫ q, F q Zk ∂μ' := by
    intro Zk
    rw [hμ', integral_prod _ (hFint Zk)]
    unfold markedMarginal
    refine integral_congr_ae (Eventually.of_forall fun Z' => ?_)
    simp only [hF, hg, hu]
    rw [integral_mul_const]
  have hHfun : markedMarginal k m (fun z => ∫ ω, Gf ω (Ψ ω z) ∂P) w =
      fun Zk => ∫ q, F q Zk ∂μ' := funext hHrep
  rw [hHfun]
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ ENNReal.ofReal cu * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) *
          ∫⁻ ω, ENNReal.ofReal ‖g ω y‖ ∂P :=
          lintegral_polyWeight_of_rep (Fq := F) (fun Zk => rfl)
            (D := fun ω z => ‖g ω z‖) hgm.norm hcu0 hFb0 p
      _ ≤ ENNReal.ofReal cu * ENNReal.ofReal (a₀ * κ ^ p * Cu * V) := by
          gcongr
          exact key (fun ω z => ‖g ω z‖) a₀ ha₀ hgm.norm (fun _ _ => norm_nonneg _) hg0 hS0
      _ = _ := (ENNReal.ofReal_mul hcu0).symm
  · calc _ ≤ ENNReal.ofReal (cu * ℓn) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) *
          ∫⁻ ω, ENNReal.ofReal ‖fderiv ℝ (g ω) y‖ ∂P :=
          lintegral_polyWeight_of_rep (Fq := fun q Zk => fderiv ℝ (F q) Zk) e2
            (D := fun ω z => ‖fderiv ℝ (g ω) z‖) mj1.norm (by positivity) hFb1 p
      _ ≤ ENNReal.ofReal (cu * ℓn) * ENNReal.ofReal (A₁ * κ ^ p * Cu * V) := by
          gcongr
          exact key (fun ω z => ‖fderiv ℝ (g ω) z‖) A₁ hA₁0 mj1.norm (fun _ _ => norm_nonneg _)
            hg1 hS1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  · calc _ ≤ ENNReal.ofReal (cu * ℓn * ℓn) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) *
          ∫⁻ ω, ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (g ω)) y‖ ∂P :=
          lintegral_polyWeight_of_rep (Fq := fun q Zk => fderiv ℝ (fderiv ℝ (F q)) Zk) e3
            (D := fun ω z => ‖fderiv ℝ (fderiv ℝ (g ω)) z‖) mj2.norm (by positivity) hFb2 p
      _ ≤ ENNReal.ofReal (cu * ℓn * ℓn) * ENNReal.ofReal (A₂ * κ ^ p * Cu * V) := by
          gcongr
          exact key (fun ω z => ‖fderiv ℝ (fderiv ℝ (g ω)) z‖) A₂ hA₂0 mj2.norm
            (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) hg2 hS2
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm


end Family

end TerminalFieldCoulomb.Hierarchy
