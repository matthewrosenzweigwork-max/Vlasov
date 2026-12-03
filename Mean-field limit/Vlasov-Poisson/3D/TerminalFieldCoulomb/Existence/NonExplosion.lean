import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Existence.EnergyCalc

/-!
# Non-explosion and non-collision (graph nodes `energy_identity`, `wellposed_full`)

Source the corresponding source passage: up to the exit from an energy sublevel, Itô's formula and oddness give
`dH = 3Nν dt + dM` (here `H` is `N` times the source energy); optional stopping and Markov's
inequality bound the probability of reaching level `M` before time `T` by `(M₀ + 3NνT)/M` on
`{H(Z₀) ≤ M₀}`.  Since every finite exit time of the maximal solution forces the energy (or the
position) to blow up, the maximal lifetime is a.s. infinite.

Route: the general HRS additive-noise layer (`HRS.exists_trunc_drift`, `HRS.picardLim`,
`HRS.ito_formula_localized`, `HRS.integral_itoIntegral`), never the HRS particle model.
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

theorem measurable_energy (N : ℕ) : Measurable (energy N) := by
  unfold energy
  fun_prop

theorem integral_noise_fst {N : ℕ} {ν : ℝ} (w : Fin N × Fin 3 → ℝ) :
    (∑ k, w k • noiseVec N ν k).1 = 0 := by
  simp [Prod.fst_sum, noiseVec]

/-- Markov bound for reaching an energy level before time `T`, on an initial-energy event. -/
theorem measure_energy_event_le (hW : HRS.IsBrownianFiltration P ℱ W) {ν : ℝ} (hν : 0 ≤ ν)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N)
    {τ : Ω → WithTop ℝ}
    (hmax : ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ τ' Y' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ' ω ≤ τ ω)
    {M₀ R₀ T M : ℝ} (hM₀ : 0 ≤ M₀) (hT : 0 ≤ T) (hM : M₀ < M) :
    P ({ω | energy N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩ {ω | τ ω ≤ (T : WithTop ℝ)}) ≤
      ENNReal.ofReal ((M₀ + 3 * N * ν * T) / M) := by
  classical
  have hMpos : 0 < M := lt_of_le_of_lt hM₀ hM
  set R : ℝ := R₀ + T * Real.sqrt (2 * M) + 1 with hR
  set O := sublevelO N M R with hO
  set K := sublevelK N M R with hKdef
  have hK : IsCompact K := isCompact_sublevelK N hMpos R
  have hKU : K ⊆ noColl N := sublevelK_subset_noColl hMpos
  have hOK : O ⊆ K := sublevelO_subset_K hMpos
  have hOo : IsOpen O := isOpen_sublevelO N M R
  obtain ⟨b', hb', hb'eq⟩ := HRS.exists_trunc_drift (noColl N) (isOpen_noColl N) (drift N)
    (isLocLipschitzDrift_drift N) hK hKU
  set Z : ℝ → Ω → PS N := fun t ω => HRS.picardLim b' (noiseVec N ν) (fun s => W s ω) (Y₀ ω) t
    with hZdef
  have hZm : ∀ t, Measurable[ℱ t] (Z t) := fun t =>
    HRS.measurable_picardLim hW b' hb' (noiseVec N ν) hY₀ t
  have hZc : ∀ ω, Continuous fun t => Z t ω := fun ω =>
    HRS.continuous_picardLim b' hb' (noiseVec N ν) (hW.cont ω) (Y₀ ω)
  have hZsol : ∀ ω, HRS.IsPathSolution b' (noiseVec N ν) (fun s => W s ω) (Y₀ ω) ⊤
      (fun t => Z t ω) :=
    fun ω => HRS.isPathSolution_picardLim b' hb' (noiseVec N ν) (hW.cont ω) (hW.zero ω) (Y₀ ω)
  have hZ0 : ∀ ω, Z 0 ω = Y₀ ω := fun ω => (hZsol ω).1
  set ρ : Ω → WithTop ℝ := HRS.exitTime Z O 0 with hρdef
  have hρ : IsStoppingTime ℱ ρ := HRS.isStoppingTime_exitTime ℱ Z hZm hZc hOo 0
  have hρ0 : ∀ ω, (0 : WithTop ℝ) ≤ ρ ω := fun ω => le_hittingAfter (u := Z) (s := Oᶜ) (n := 0) ω
  -- (F1) before the exit time the path is in `O`
  have hF1 : ∀ ω (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < ρ ω → Z t ω ∈ O :=
    fun ω t ht htρ => HRS.mem_of_lt_exitTime Z O 0 ω t ht htρ
  -- (F2) up to and including the exit time the path is in `K`
  have hF2 : ∀ ω, Y₀ ω ∈ O → ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) ≤ ρ ω → Z t ω ∈ K := by
    intro ω h0 t ht htρ
    rcases lt_or_eq_of_le htρ with hlt | heq
    · exact hOK (hF1 ω t ht hlt)
    · rcases eq_or_lt_of_le ht with h0t | h0t
      · subst h0t; rw [hZ0]; exact hOK h0
      · have hev : ∀ᶠ s in 𝓝[<] t, Z s ω ∈ K := by
          filter_upwards [Ioo_mem_nhdsLT h0t] with s hs
          exact hOK (hF1 ω s hs.1.le (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hs.2) htρ))
        exact hK.isClosed.mem_of_tendsto
          ((hZc ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  -- (F3) position bound
  have hF3 : ∀ ω, ‖(Y₀ ω).1‖ ≤ R₀ → Y₀ ω ∈ O → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      (t : WithTop ℝ) ≤ ρ ω → ‖(Z t ω).1‖ < R := by
    intro ω hx h0 t ht htT htρ
    obtain ⟨_, hint, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    have hfst : (Z t ω).1 = (Y₀ ω).1 + ∫ s in Icc 0 t, (b' s (Z s ω)).1 := by
      have := congrArg Prod.fst heq
      simp only [Prod.fst_add, integral_noise_fst, add_zero] at this
      rw [fst_integral hint] at this
      exact this
    have hbound : ∀ s ∈ Icc 0 t, ‖(b' s (Z s ω)).1‖ ≤ Real.sqrt (2 * M) := by
      intro s hs
      have hsK : Z s ω ∈ K := hF2 ω h0 s hs.1 (le_trans (WithTop.coe_le_coe.2 hs.2) htρ)
      rw [hb'eq s hs.1 _ hsK]
      exact norm_snd_le_of_energy_le hsK.2.2.2
    have hI : ‖∫ s in Icc 0 t, (b' s (Z s ω)).1‖ ≤ Real.sqrt (2 * M) * t := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc 0 t)
        (by simp) hbound
      simpa [Real.volume_real_Icc_of_le ht] using this
    rw [hfst]
    have hsq := Real.sqrt_nonneg (2 * M)
    calc ‖(Y₀ ω).1 + ∫ s in Icc 0 t, (b' s (Z s ω)).1‖ ≤ R₀ + Real.sqrt (2 * M) * t :=
          (norm_add_le _ _).trans (add_le_add hx hI)
      _ ≤ R₀ + T * Real.sqrt (2 * M) := by nlinarith
      _ < R := by linarith
  -- (F4) at a finite exit time before `T` the energy has reached `M`
  have hF4 : ∀ ω, ‖(Y₀ ω).1‖ ≤ R₀ → Y₀ ω ∈ O → ∀ c : ℝ, ρ ω = c → c ≤ T →
      M ≤ energy N (Z c ω) := by
    intro ω hx h0 c hc hcT
    have hc0 : 0 ≤ c := by
      have := hρ0 ω; rw [hc] at this; exact_mod_cast this
    have hnot : Z c ω ∉ O := HRS.notMem_of_exitTime_eq Z O hOo 0 ω (hZc ω) c hc
    have hKc : Z c ω ∈ K := hF2 ω h0 c hc0 hc.ge
    have hpos := hF3 ω hx h0 c hc0 hcT hc.ge
    by_contra hlt
    push Not at hlt
    exact hnot ⟨hKU hKc, hlt, hpos⟩
  -- maximality: `ρ ≤ τ` a.s.
  have hsolρ : HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ ρ Z := by
    refine ⟨hZm, hZ0, fun ω t _ _ => (hZc ω).continuousOn,
      Eventually.of_forall fun ω t ht htρ => ?_⟩
    obtain ⟨_, hint, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    have hEq : EqOn (fun s => b' s (Z s ω)) (fun s => drift N s (Z s ω)) (Icc 0 t) := by
      intro s hs
      exact hb'eq s hs.1 _ (hOK (hF1 ω s hs.1 (lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) htρ)))
    refine ⟨hint.congr_fun hEq measurableSet_Icc, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Icc hEq]
    simpa [HRS.ofNNRealTime] using heq
  have hρτ : ∀ᵐ ω ∂P, ρ ω ≤ τ ω :=
    hmax ρ Z hsolρ (Eventually.of_forall fun ω t ht htρ => hKU (hOK (hF1 ω t ht htρ)))
  -- the global truncated solution as an Itô process
  set bproc : ℝ → Ω → PS N := fun s ω => b' (max s 0) (Z s ω) with hbprocdef
  have hbm : ∀ t, Measurable[ℱ t] (bproc t) := fun t =>
    (hb'.continuous_slice t).measurable.comp (hZm t)
  have hbc : ∀ ω, Continuous fun s => bproc s ω := fun ω =>
    HRS.continuous_bpos_comp b' hb' (hZc ω)
  have hbprog : IsProgressive ℱ bproc :=
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (hbm t).stronglyMeasurable) hbc).isProgressive
  have hb : HRS.IsProgressiveLocL1 P ℱ bproc :=
    ⟨hbprog, fun _ => Eventually.of_forall fun ω => (hbc ω).integrableOn_Icc⟩
  have hΦ : HRS.IsProgressiveLocL2E P ℱ (fun (_ : ℝ) (_ : Ω) => noiseVec N ν) := by
    refine ⟨isProgressive_const ℱ _, fun _ => ae_of_all _ fun ω => ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  set X := HRS.itoProcess P ℱ W Y₀ bproc (fun _ _ => noiseVec N ν) with hXdef
  have hXZ : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → X t ω = Z t ω := by
    filter_upwards [HRS.localItoIntegralE_const hW (noiseVec N ν)] with ω hω t ht
    obtain ⟨_, _, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    simp only [hXdef, HRS.itoProcess, hω t]
    rw [show Z t ω = (fun t => Z t ω) t from rfl, heq]
    congr 2
    · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [hbprocdef, max_eq_left hs.1]
  -- the initial-energy event and the stopping time `ρA`
  set A : Set Ω := {ω | energy N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} with hAdef
  have hAm : ∀ t, MeasurableSet[ℱ t] A := fun t =>
    (measurableSet_le ((measurable_energy N).comp (hY₀ t)) measurable_const).inter
      (measurableSet_le ((measurable_fst.norm).comp (hY₀ t)) measurable_const)
  have hAO : ∀ ω ∈ A, Y₀ ω ∈ O := by
    intro ω hω
    have hsq := Real.sqrt_nonneg (2 * M)
    refine ⟨hY₀U ω, lt_of_le_of_lt hω.1 hM, ?_⟩
    have := mul_nonneg hT hsq
    linarith [hω.2]
  set ρA : Ω → WithTop ℝ := fun ω => if ω ∈ Aᶜ then (((-1 : ℝ)) : WithTop ℝ) else ρ ω
    with hρAdef
  have hρA : IsStoppingTime ℱ ρA := by
    convert HRS.isStoppingTime_modify hρ (fun t => (hAm t).compl) (-1)
  have hρA_in : ∀ ω ∈ A, ρA ω = ρ ω := fun ω hω => by simp [hρAdef, hω]
  have hρA_out : ∀ ω ∉ A, ρA ω = ((-1 : ℝ) : WithTop ℝ) := fun ω hω => by simp [hρAdef, hω]
  have hXK : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρA ω → X t ω ∈ K := by
    filter_upwards [hXZ] with ω hω t ht hle
    rw [hω t ht.1]
    by_cases hA : ω ∈ A
    · rw [hρA_in ω hA] at hle
      exact hF2 ω (hAO ω hA) t ht.1 hle
    · rw [hρA_out ω hA] at hle
      have := WithTop.coe_le_coe.1 hle
      linarith [ht.1]
  have hito := HRS.ito_formula_localized hW hT (noColl N) (isOpen_noColl N) K hK hKU
    (fun _ y => energy N y) (isC12On_energy N T) Y₀ hY₀ bproc hb
    (fun _ _ => noiseVec N ν) hΦ ρA hρA hXK
  dsimp only at hito
  -- the Itô drift is `3Nν` (oddness and the Itô correction)
  have hdrift : ∀ ω, (∀ t : ℝ, 0 ≤ t → X t ω = Z t ω) → ω ∈ A → ∀ t : ℝ, 0 ≤ t →
      (t : WithTop ℝ) ≤ ρ ω → ∀ s ∈ Icc 0 t,
      HRS.itoDrift T (fun _ y => energy N y) X bproc (fun _ _ => noiseVec N ν) s ω =
        3 * N * ν := by
    intro ω hω hA t ht htρ s hs
    have hsK : Z s ω ∈ K := hF2 ω (hAO ω hA) s hs.1 (le_trans (WithTop.coe_le_coe.2 hs.2) htρ)
    have hsU : Z s ω ∈ noColl N := hKU hsK
    have hb's : bproc s ω = drift N s (Z s ω) := by
      simp only [hbprocdef, max_eq_left hs.1]; exact hb'eq s hs.1 _ hsK
    simp only [HRS.itoDrift, hω s hs.1, hb's]
    rw [fderiv_energy_apply hsU, dEnergy_drift, sum_fderiv_fderiv_energy_noise hν hsU]
    simp
  set Ψ := HRS.itoIntegrand T K (fun _ y => energy N y) X (fun _ _ => noiseVec N ν) with hΨdef
  set Mart := HRS.localItoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) with hMartdef
  -- the energy identity `H(Z_t) = H(Z_0) + 3Nνt + M_t` up to `ρ`, on `A`
  have hI : ∀ᵐ ω ∂P, ω ∈ A → ∀ t : ℝ, 0 ≤ t → t ≤ T → (t : WithTop ℝ) ≤ ρ ω →
      energy N (Z t ω) = energy N (Y₀ ω) + 3 * N * ν * t + Mart t ω := by
    filter_upwards [hito, hXZ] with ω h1 h2 hA t ht htT htρ
    obtain ⟨_, he⟩ := h1 t ⟨ht, htT⟩ (by rw [hρA_in ω hA]; exact htρ)
    rw [← hXdef, h2 t ht] at he
    rw [he, setIntegral_congr_fun measurableSet_Icc (hdrift ω h2 hA t ht htρ)]
    simp [Real.volume_real_Icc_of_le ht]
    ring
  -- the stopped martingale term
  have hXprog : IsProgressive ℱ X := HRS.isProgressive_itoProcess Y₀ hY₀ bproc hbprog _
  have hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := HRS.continuous_itoProcess Y₀ bproc hb _
  have hΨloc : HRS.IsProgressiveLocL2 P ℱ Ψ :=
    HRS.isProgressiveLocL2_itoIntegrand K hK.isClosed (noColl N) hKU _ (isC12On_energy N T) X
      hXprog hXc _ hΦ
  have hS := HRS.localItoIntegral_stopIntegrand hW hΨloc hρA
  have hψ : HRS.IsProgressiveL2 P ℱ
      (HRS.stopIntegrand (fun s ω k => ‖(fun (_ : ℝ) (_ : Ω) => noiseVec N ν) s ω k‖) ρA) :=
    (HRS.IsProgressiveL2.const P ℱ (fun k => ‖noiseVec N ν k‖)).stopIntegrand hρA
  have hL2 : HRS.IsProgressiveL2 P ℱ (HRS.stopIntegrand Ψ ρA) :=
    HRS.isProgressiveL2_stop_itoIntegrand (isC12On_energy N T) hK hKU hXprog hΦ.prog hρA hψ
  have hLeq := HRS.localItoIntegral_eq_itoIntegral hW hL2
  have hMint : Integrable (HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T) P :=
    (HRS.memLp_two_itoIntegral hW hL2 T).integrable one_le_two
  have hMmean : ∫ ω, HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω ∂P = 0 :=
    HRS.integral_itoIntegral hW hL2 T
  -- pointwise inequality: `M 1_{A ∩ {ρ ≤ T}} ≤ (M₀ + 3NνT) + M_T`
  set B : Set Ω := A ∩ {ω | ρ ω ≤ (T : WithTop ℝ)} with hBdef
  have hBm : MeasurableSet B := (ℱ.le 0 _ (hAm 0)).inter (ℱ.le T _ (hρ T))
  have hc0 : 0 ≤ M₀ + 3 * N * ν * T := by positivity
  have hPI : ∀ᵐ ω ∂P, B.indicator (fun _ => M) ω ≤
      (M₀ + 3 * N * ν * T) + HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω := by
    filter_upwards [hI, hS, hLeq] with ω h1 h2 h3
    rw [← h3 T]
    by_cases hA : ω ∈ A
    · have hρAω := hρA_in ω hA
      by_cases hρT : ρ ω ≤ (T : WithTop ℝ)
      · obtain ⟨c, hc⟩ : ∃ c : ℝ, ρ ω = c :=
          ⟨(ρ ω).untop (ne_top_of_le_ne_top WithTop.coe_ne_top hρT), by simp⟩
        have hcT : c ≤ T := by rw [hc] at hρT; exact_mod_cast hρT
        have hc0' : 0 ≤ c := by have := hρ0 ω; rw [hc] at this; exact_mod_cast this
        have hB : ω ∈ B := ⟨hA, hρT⟩
        rw [Set.indicator_of_mem hB]
        have e1 := h1 hA c hc0' hcT hc.ge
        have e2 : Mart c ω = Mart T ω := by
          simp only [hMartdef]
          rw [h2 c, h2 T, HRS.stoppedProcess_apply_coe (hρAω.trans hc),
            HRS.stoppedProcess_apply_coe (hρAω.trans hc), min_self, min_eq_right hcT]
        have hE := hF4 ω hA.2 (hAO ω hA) c hc hcT
        have h3c : 3 * N * ν * c ≤ 3 * N * ν * T :=
          mul_le_mul_of_nonneg_left hcT (by positivity)
        linarith [hA.1]
      · have hB : ω ∉ B := fun h => hρT h.2
        rw [Set.indicator_of_notMem hB]
        have e1 := h1 hA T hT le_rfl (le_of_lt (not_le.1 hρT))
        have := energy_nonneg (Z T ω)
        linarith [hA.1]
    · have hB : ω ∉ B := fun h => hA h.1
      rw [Set.indicator_of_notMem hB, h2 T, HRS.stoppedProcess_apply_coe (hρA_out ω hA),
        HRS.localItoIntegral_of_nonpos P ℱ W _ (by simp)]
      linarith
  have hint2 : Integrable (fun ω => (M₀ + 3 * N * ν * T) +
      HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω) P := (integrable_const _).add hMint
  have hineq := integral_mono_ae (f := B.indicator (fun _ => M))
    ((integrable_const M).indicator hBm) hint2 hPI
  rw [integral_indicator_const _ hBm, integral_add (integrable_const _) hMint, hMmean,
    integral_const] at hineq
  simp only [probReal_univ, smul_eq_mul, one_mul, add_zero] at hineq
  have hBle : P.real B ≤ (M₀ + 3 * N * ν * T) / M := by
    rw [le_div_iff₀ hMpos]; linarith
  calc P ({ω | energy N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩ {ω | τ ω ≤ (T : WithTop ℝ)})
      ≤ P B := by
        refine measure_mono_ae ?_
        filter_upwards [hρτ] with ω hω hmem
        exact ⟨hmem.1, le_trans hω hmem.2⟩
    _ = ENNReal.ofReal (P.real B) := (ofReal_measureReal (measure_ne_top P B)).symm
    _ ≤ ENNReal.ofReal ((M₀ + 3 * N * ν * T) / M) := ENNReal.ofReal_le_ofReal hBle

/-- **Non-explosion / non-collision**: the maximal collision-free lifetime is a.s. infinite. -/
theorem ae_lifetime_eq_top (hW : HRS.IsBrownianFiltration P ℱ W) {ν : ℝ} (hν : 0 ≤ ν)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N)
    {τ : Ω → WithTop ℝ}
    (hmax : ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (drift N) (noiseVec N ν) Y₀ τ' Y' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ' ω ≤ τ ω) :
    ∀ᵐ ω ∂P, τ ω = ⊤ := by
  have key : ∀ M₀ R₀ T : ℕ, P ({ω | energy N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩
      {ω | τ ω ≤ ((T : ℝ) : WithTop ℝ)}) = 0 := by
    intro M₀ R₀ T
    set c : ℝ := (M₀ : ℝ) + 3 * N * ν * T
    have hb : ∀ n : ℕ, P ({ω | energy N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩
        {ω | τ ω ≤ ((T : ℝ) : WithTop ℝ)}) ≤ ENNReal.ofReal (c / ((M₀ : ℝ) + n + 1)) :=
      fun n => measure_energy_event_le hW hν hY₀ hY₀U hmax (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (c / ((M₀ : ℝ) + n + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop ?_)
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
    exact le_antisymm (ge_of_tendsto' hlim hb) bot_le
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ M₀ : ℕ, ⋃ R₀ : ℕ, ⋃ T : ℕ,
    {ω | energy N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩ {ω | τ ω ≤ ((T : ℝ) : WithTop ℝ)}) ?_
    (measure_iUnion_null fun M₀ => measure_iUnion_null fun R₀ => measure_iUnion_null fun T =>
      key M₀ R₀ T)
  intro ω hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hω
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨⌈energy N (Y₀ ω)⌉₊, ⌈‖(Y₀ ω).1‖⌉₊, ⌈c⌉₊, ⟨Nat.le_ceil _, Nat.le_ceil _⟩, ?_⟩
  rw [← hc]
  exact WithTop.coe_le_coe.2 (Nat.le_ceil c)

end TerminalFieldCoulomb.Existence
