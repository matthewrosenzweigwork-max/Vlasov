import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxEnergyTailUniform
import TerminalFieldCoulomb.Hierarchy.AuxModification
import TerminalFieldCoulomb.Cube.OccupationInitEnergy
import TerminalFieldCoulomb.Cube.OccupationMeas

/-!
# The bounded-energy event `𝓔_N` of `cube_occupation` (the corresponding source passage, Section `sec:prep`)

For the exact auxiliary system (`auxDrift` with the prescribed field `E`, noise `noiseVec N ν`),
started from the prepared law, with `τ = ⊤` a.s.:
`P(𝓔_Nᶜ) ≤ exp(-c_T N/ν)`, where `𝓔_N = {∀ s ∈ [0,T], ∀ i, |X_i(s)| + |V_i(s)| ≤ C_T √N}`.
`c_T = 1/(2T)`; `C_T` depends only on `f₀, L, T, ME` and is chosen before `N, ν` and the sample.

* `occ_aux_tail_ME`: `aux_energy_tail_uniform` with `C_E = max ME 0` explicit (so it can be hoisted
  before the field `E`), reproved from `pairEnergy_tail`;
* `occ_modify_solution`: collision-free null-set modification of datum and solution (the cube
  binders give `Y₀ ∈ noColl` only a.s.);
* `occupation_energy_event`: the lemma, in the binder shape of `occupation_st`
  (`W` for the SDE, Brownian filtration for `W'`, `W' = W` a.s.).
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- Position radius of the support of `f₀`. -/
theorem occ_pos_radius {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ z, f₀ z ≠ 0 → ‖z.pos‖ ≤ r := by
  obtain ⟨r, hr⟩ := hf₀.2.2.1.isCompact.isBounded.exists_norm_le
  refine ⟨max r 0, le_max_right _ _, fun z hz => ?_⟩
  have hzs : z ∈ tsupport f₀ := subset_tsupport _ (mem_support.2 hz)
  have h1 := hr z hzs
  have h2 : ‖z.pos‖ ≤ ‖z‖ := by
    have := WithLp.norm_fst_le (p := 2) (α := Space) (β := Space) z
    simpa [Phase.pos] using this
  exact (h2.trans h1).trans (le_max_left _ _)

/-- A.s. the initial positions lie in the position radius of the support of `f₀`. -/
theorem occ_init_pos_ae {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {r : ℝ}
    (hr : ∀ z, f₀ z ≠ 0 → ‖z.pos‖ ≤ r) {η χ : ℝ → ℝ} {L R p : ℝ} (hη : IsExcessCut η L)
    (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y₀ : Ω → PS N} (hY₀ : Measurable Y₀)
    (hlaw : P.map Y₀ =
      volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) :
    ∀ᵐ ω ∂P, ∀ i, ‖(Y₀ ω).1 i‖ ≤ r := by
  have hρm : Measurable (preparedDensityPS (N := N) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  set A : Set (PS N) := {y | preparedDensityPS χ η R p f₀ y ≤ 0} with hA
  have hAm : MeasurableSet A := measurableSet_le hρm measurable_const
  have hA0 : P (Y₀ ⁻¹' A) = 0 := by
    rw [← Measure.map_apply hY₀ hAm, hlaw, withDensity_apply _ hAm]
    rw [setLIntegral_congr_fun hAm (g := fun _ => 0) (fun y hy => ?_)]
    · simp
    · exact ENNReal.ofReal_eq_zero.2 hy
  have hae : ∀ᵐ ω ∂P, ω ∉ Y₀ ⁻¹' A := measure_eq_zero_iff_ae_notMem.1 hA0
  filter_upwards [hae] with ω hω
  have hpos : 0 < preparedDensityPS χ η R p f₀ (Y₀ ω) := by simpa [hA] using hω
  intro i
  have hprod : (∏ i, f₀ (phase ((Y₀ ω).1 i) ((Y₀ ω).2 i))) ≠ 0 := by
    unfold preparedDensityPS at hpos
    intro h; simp [h] at hpos
  have h1 : f₀ (phase ((Y₀ ω).1 i) ((Y₀ ω).2 i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ _)
  have := hr _ h1
  simpa [Phase.pos, phase] using this

/-- Velocity bound from the energy: for a collision-free configuration,
`|v_i|² ≤ 2 N H(y)` (the potential `potentialLocal ≥ 0` off `0`). -/
theorem occ_vel_sq_le {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) {N : ℕ}
    (hN : 1 ≤ N) {y : PS N} (hy : y ∈ noColl N) (i : Fin N) :
    ‖y.2 i‖ ^ 2 ≤ 2 * N * pairEnergy (potentialLocal ψ a) N y := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpot : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      potentialLocal ψ a (y.1 i - y.1 j) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_)
    have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
    exact hψ.potentialLocal_nonneg ha (sub_ne_zero.2 (hy i j hij))
  have hkin : ‖y.2 i‖ ^ 2 / 2 ≤ ∑ j, ‖y.2 j‖ ^ 2 / 2 :=
    Finset.single_le_sum (f := fun j => ‖y.2 j‖ ^ 2 / 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have h1 : (N : ℝ)⁻¹ * (‖y.2 i‖ ^ 2 / 2) ≤ (N : ℝ)⁻¹ * ∑ j, ‖y.2 j‖ ^ 2 / 2 :=
    mul_le_mul_of_nonneg_left hkin (by positivity)
  have h2 : (N : ℝ)⁻¹ * (‖y.2 i‖ ^ 2 / 2) ≤ pairEnergy (potentialLocal ψ a) N y := by
    unfold pairEnergy; linarith
  have h3 : ‖y.2 i‖ ^ 2 = 2 * N * ((N : ℝ)⁻¹ * (‖y.2 i‖ ^ 2 / 2)) := by field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **`aux_energy_tail`, uniform form, with `C_E = max ME 0` explicit** (the corresponding source passage): the proof of
`aux_energy_tail_uniform`, with the bound `ME` on `E` fixed first so that the constant can be chosen
before the field. -/
theorem occ_aux_tail_ME {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {T : ℝ}
    (hT : 0 < T) {ME : ℝ} (hEb : ∀ s x, ‖E s x‖ ≤ ME) (Bbar : ℝ) (hBbar : 0 ≤ Bbar)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hbB : ∀ s ∈ Icc 0 T, b s ≤ Bbar)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ mΩ} {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    (hY₀U : ∀ ω, Y₀ ω ∈ noColl N) (hH₀ : ∀ᵐ ω ∂P, pairEnergy (potentialLocal ψ a) N (Y₀ ω) ≤ M₀)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hsol : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hmax : ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ' ω ≤ τ ω) :
    P {ω | τ ω ≤ (T : WithTop ℝ) ∨ ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧
        tailLevel M₀ (3 / 2 + max ME 0 + 2 * Bbar) T ≤ pairEnergy (potentialLocal ψ a) N (Y t ω)} ≤
      ENNReal.ofReal (Real.exp (-((N : ℝ) / (2 * ν * T)))) := by
  set CF : ℝ := max ME 0 + 2 * Bbar with hCFdef
  have hCF : 0 ≤ CF := by positivity
  have hFb : ∀ s ∈ Icc 0 T, ∀ (y : PS N) (i : Fin N),
      ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖ ≤ CF := by
    intro s hs y i
    have h1 := hEb s (y.1 i)
    have h2 := norm_clipTerm_le (ψ := ψ) hξ (hbpos s) E a N y.1 i
    have h3 : b s ≤ Bbar := hbB s hs
    calc ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖
        ≤ ‖E s (y.1 i)‖ + ‖clipTerm ψ ξ a b E N s y.1 i‖ := norm_add_le _ _
      _ ≤ CF := by rw [hCFdef]; linarith [le_max_left ME 0]
  have hL := isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N
  rw [auxDrift_eq_forceDrift] at hL hsol hmax
  have e : (3 / 2 + max ME 0 + 2 * Bbar) = 3 / 2 + CF := by rw [hCFdef]; ring
  rw [e]
  exact pairEnergy_tail hW hN hν (isPairPotential_local hψ ha) (measurable_potentialLocal hψ ha)
    (fun x hx => hψ.potentialLocal_nonneg ha hx) (hψ.tendsto_potentialLocal_atTop ha) hL hT hCF
    (by linarith) hFb hY₀ hY₀U hsol hYU hmax hM₀ hH₀

/-- **Collision-free modification of an a.s. `τ = ⊤` solution.** If a solution has `τ = ⊤` a.s. and
`Y t ∈ noColl` before `τ` (everywhere), then there is a solution with a collision-free datum
everywhere, agreeing with it a.s. and with lifetime `⊤` a.s. -/
theorem occ_modify_solution {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {ι : Type*} [Fintype ι] {W : ℝ≥0 → Ω → ι → ℝ}
    {b : ℝ → PS N → PS N} {σ : ι → PS N} {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hsol : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y) (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) :
    ∃ (Y₀' : Ω → PS N) (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      (∀ t : ℝ, Measurable[ℱ t] Y₀') ∧ (∀ ω, Y₀' ω ∈ noColl N) ∧
      HRS.IsAdditiveSDESolution P ℱ W b σ Y₀' τ' Y' ∧
      (∀ᵐ ω ∂P, τ' ω = ⊤ ∧ Y₀' ω = Y₀ ω ∧ ∀ t, Y' t ω = Y t ω) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) := by
  classical
  set G : Set (PS N) := noColl N with hG
  have hGm : IsOpen G := isOpen_noColl N
  refine ⟨fun ω => if Y₀ ω ∈ G then Y₀ ω else refPoint N,
    fun ω => if Y₀ ω ∈ G then τ ω else 0,
    fun t ω => if Y₀ ω ∈ G then Y t ω else refPoint N, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact Measurable.ite (hY₀ t hGm.measurableSet) (hY₀ t) measurable_const
  · intro ω
    by_cases h : Y₀ ω ∈ G
    · simp [h]
    · simpa [h] using refPoint_mem N
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      exact Measurable.ite (hY₀ t hGm.measurableSet) (hsol.adapted t) measurable_const
    · intro ω
      by_cases h : Y₀ ω ∈ G
      · simp [h, hsol.init ω]
      · simp [h]
    · intro ω t ht htτ
      by_cases h : Y₀ ω ∈ G
      · simp only [h, ite_true] at htτ ⊢
        exact hsol.cont ω t ht htτ
      · simp only [h, ite_false] at htτ ⊢
        exact absurd htτ (by simpa using ht)
    · filter_upwards [hsol.eq] with ω hω t ht htτ
      by_cases h : Y₀ ω ∈ G
      · simp only [h, ite_true] at htτ ⊢
        exact hω t ht htτ
      · simp only [h, ite_false] at htτ
        exact absurd htτ (by simpa using ht)
  · filter_upwards [hτ] with ω hω
    have h : Y₀ ω ∈ G := by
      rw [← hsol.init ω]
      exact hYU ω 0 le_rfl (by rw [hω]; exact WithTop.coe_lt_top _)
    simp [h, hω]
  · filter_upwards with ω t ht htτ
    by_cases h : Y₀ ω ∈ G
    · simp only [h, ite_true] at htτ ⊢
      exact hYU ω t ht htτ
    · simp only [h, ite_false] at htτ
      exact absurd htτ (by simpa using ht)

/-- Position component of the integrated equation: `X_i(t) = X_i(0) + ∫₀ᵗ V_i`. -/
theorem occ_pos_eq {N : ℕ} {ν : ℝ} {b : ℝ → PS N → PS N} (hb : ∀ s y, (b s y).1 = y.2)
    {Y₀ y : PS N} {Yp : ℝ → PS N} {w : Fin N × Fin 3 → ℝ} {t : ℝ}
    (hint : IntegrableOn (fun s => b s (Yp s)) (Icc 0 t))
    (heq : y = Y₀ + (∫ s in Icc 0 t, b s (Yp s)) + ∑ k, w k • noiseVec N ν k) (i : Fin N) :
    y.1 i = Y₀.1 i + ∫ s in Icc 0 t, (Yp s).2 i := by
  have hn : (∑ k, w k • noiseVec N ν k).1 = 0 := by
    rw [Prod.fst_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [noiseVec]
  have h1 : y.1 = Y₀.1 + (∫ s in Icc 0 t, b s (Yp s)).1 := by
    rw [heq]; simp [hn]
  let Li : PS N →L[ℝ] Space := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  have h2 : (∫ s in Icc 0 t, b s (Yp s)).1 i = ∫ s in Icc 0 t, (Yp s).2 i := by
    have := ContinuousLinearMap.integral_comp_comm Li hint
    have e : ∀ s, Li (b s (Yp s)) = (Yp s).2 i := fun s => by simp [Li, hb]
    simp only [e] at this
    rw [this]; rfl
  rw [h1]; simp [h2]

/-- The bounded-energy event `𝓔_N` of `sec:prep` (the corresponding source passage): all positions and velocities are at most
`C_T √N` on `[0, T]`. -/
def occEnergyEvent {Ω : Type*} (N : ℕ) (T CT : ℝ) (Y : ℝ → Ω → PS N) : Set Ω :=
  {ω | ∀ s ∈ Icc 0 T, ∀ i : Fin N, ‖(Y s ω).1 i‖ + ‖(Y s ω).2 i‖ ≤ CT * Real.sqrt N}

/-- **The bounded-energy event `𝓔_N`** (the corresponding source passage, Section `sec:prep`), as a separate lemma about the
auxiliary SDE. For `f₀` admissible, the excess-cut level `L ≥ 0` (cube_limits' `Lx`), a horizon `T > 0`
and a bound `ME` on the field, there are `C_T` and `c_T > 0` (chosen before `N, ν` and the sample)
such that for every `N ≥ 1`, `q ≥ 4`, `0 < ν ≤ 1`, `1 ≤ R ≤ N` and every exact auxiliary system with
`q b² ≤ ν` on `[0, T]`, started from the prepared law with `τ = ⊤` a.s.,
`P(𝓔_Nᶜ) ≤ exp(-c_T N/ν)`, with `𝓔_N = occEnergyEvent N T C_T Y`. Here `c_T = 1/(2T)`. -/
theorem occupation_energy_event {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∀ L : ℝ, 0 ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME : ℝ,
    ∃ CT cT : ℝ, 0 < cT ∧
    ∀ N : ℕ, 1 ≤ N → ∀ (q ν a Rs : ℝ), 4 ≤ q → 0 < ν → ν ≤ 1 → 0 < a → 1 ≤ Rs → Rs ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L)
        (_hχ : IsAcceptCut χ)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N)
          (noiseVec N ν) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η Rs p f₀ y)),
      (∀ s ∈ Icc 0 T, q * b s ^ 2 ≤ ν) →
      P (occEnergyEvent N T CT Y)ᶜ ≤ ENNReal.ofReal (Real.exp (-(cT * N / ν))) := by
  intro L hL T hT ME
  obtain ⟨V, hV0, hV⟩ := occ_vel_radius hf₀
  obtain ⟨r, hr0, hr⟩ := occ_pos_radius hf₀
  set M₀ : ℝ := (1 + V ^ 2 + L + 1) / 2 + 1 with hM₀
  set lev : ℝ := tailLevel M₀ (3 / 2 + max ME 0 + 2 * 1) T with hlev
  set S : ℝ := Real.sqrt (2 * lev) with hS
  refine ⟨r + (T + 1) * S, 1 / (2 * T), by positivity, ?_⟩
  intro N hN q ν a Rs hq hν hν1 ha hR hRN Ω mΩ P _ ℱ W W' hW' hae ψ ξ b E hψ hξ hb hbpos DE hE hEM
    η χ p hη hχ Y₀ hY₀ τ Y hY hτ hYU hlaw hqb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqN : 1 ≤ Real.sqrt N := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN1
  have hY' := isAdditiveSDESolution_of_ae_eq_noise hae hY
  obtain ⟨Y₀', τ', Y', hY₀'m, hY₀'U, hsol', hagree, hYU'⟩ :=
    occ_modify_solution hY₀ hY' hτ hYU
  have hYm : Measurable Y₀ := (hY₀ 0).mono (ℱ.le 0) le_rfl
  have hE0 := occ_initial_energy hf₀ hV hη hL hχ (by linarith : 0 < Rs) hN hψ ha hYm hlaw
  have hRN' : Rs / N ≤ 1 := by rw [div_le_one hN0]; exact hRN
  have hH₀ : ∀ᵐ ω ∂P, pairEnergy (potentialLocal ψ a) N (Y₀' ω) ≤ M₀ := by
    filter_upwards [hE0, hagree] with ω h1 h2
    rw [h2.2.1]; linarith
  have hbB : ∀ s ∈ Icc 0 T, b s ≤ 1 := by
    intro s hs
    have h1 := hqb s hs
    have h2 := hbpos s
    nlinarith
  have hM₀0 : 0 ≤ M₀ := by positivity
  have htail := occ_aux_tail_ME hE.toIsLipSpaceField hT hEM 1 zero_le_one hψ hξ ha hb hbpos hbB hM₀0
    hW' (by omega) hν hν1 hY₀'m hY₀'U hH₀ hsol' hYU'
    (fun τ'' Y'' _ _ => by
      filter_upwards [hagree] with ω h
      rw [h.1]; exact le_top)
  have hpos := occ_init_pos_ae hf₀ hr hη hL hχ (by linarith : 0 < Rs) hN hYm hlaw
  have hrate : (1 / (2 * T)) * N / ν = (N : ℝ) / (2 * ν * T) := by field_simp
  rw [hrate]
  refine le_trans (measure_mono_ae ?_) htail
  filter_upwards [hagree, hpos, hτ, hY'.eq] with ω hag hp hτω hEq hωE
  by_contra hnb
  apply hωE
  intro s hs i
  have hlt : ∀ u ∈ Icc (0 : ℝ) T, pairEnergy (potentialLocal ψ a) N (Y u ω) < lev := by
    intro u hu
    by_contra hge
    rw [not_lt] at hge
    apply hnb
    refine Or.inr ⟨u, hu, by rw [hag.1]; exact WithTop.coe_lt_top _, ?_⟩
    rw [hag.2.2]; exact hge
  have hvel : ∀ u ∈ Icc (0 : ℝ) T, ∀ j, ‖(Y u ω).2 j‖ ≤ S * Real.sqrt N := by
    intro u hu j
    have hnc : Y u ω ∈ noColl N := hYU ω u hu.1 (by rw [hτω]; exact WithTop.coe_lt_top _)
    have h1 := occ_vel_sq_le hψ ha hN hnc j
    have h2 := hlt u hu
    have h3 : ‖(Y u ω).2 j‖ ^ 2 ≤ 2 * N * lev := by
      have : 2 * (N : ℝ) * pairEnergy (potentialLocal ψ a) N (Y u ω) ≤ 2 * N * lev :=
        mul_le_mul_of_nonneg_left h2.le (by positivity)
      linarith
    have h4 : ‖(Y u ω).2 j‖ ≤ Real.sqrt (2 * N * lev) := by
      rw [← Real.sqrt_sq (norm_nonneg ((Y u ω).2 j))]
      exact Real.sqrt_le_sqrt h3
    have h5 : Real.sqrt (2 * N * lev) = S * Real.sqrt N := by
      rw [hS, show 2 * (N : ℝ) * lev = 2 * lev * N by ring, Real.sqrt_mul' _ hN0.le]
    linarith
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hτs : (s : WithTop ℝ) < τ ω := by rw [hτω]; exact WithTop.coe_lt_top _
  obtain ⟨hint, heq⟩ := hEq s hs.1 hτs
  have hpe := occ_pos_eq (b := auxDrift ψ ξ a b E N) (fun _ _ => rfl) hint heq i
  have hint2 : ‖∫ u in Icc 0 s, (Y u ω).2 i‖ ≤ S * Real.sqrt N * s := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) s)
      (f := fun u => (Y u ω).2 i) (C := S * Real.sqrt N) (by simp)
      (fun u hu => hvel u ⟨hu.1, hu.2.trans hs.2⟩ i)
    simpa [Real.volume_real_Icc, hs.1] using this
  have hX0 : ‖(Y₀ ω).1 i‖ ≤ r := hp i
  have hX : ‖(Y s ω).1 i‖ ≤ r + S * Real.sqrt N * s := by
    rw [hpe]
    calc ‖(Y₀ ω).1 i + ∫ u in Icc 0 s, (Y u ω).2 i‖
        ≤ ‖(Y₀ ω).1 i‖ + ‖∫ u in Icc 0 s, (Y u ω).2 i‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hV' := hvel s hs i
  have hsT : s ≤ T := hs.2
  have : S * Real.sqrt N * s ≤ S * Real.sqrt N * T :=
    mul_le_mul_of_nonneg_left hsT (by positivity)
  have hrN : r ≤ r * Real.sqrt N := by nlinarith
  nlinarith [mul_nonneg hS0 (Real.sqrt_nonneg (N : ℝ))]

/-- `θ_a(y - z) = 0` when `‖z‖ ≤ ρ` and `‖y‖ > ρ + a` (support of the mollifier in the `a`-ball). -/
theorem occ_mollScale_eq_zero {θ : Space → ℝ} (hθ : IsRadialMollifier θ) {a : ℝ} (ha : 0 < a)
    {ρ : ℝ} {y z : Space} (hz : ‖z‖ ≤ ρ) (hy : ρ + a < ‖y‖) : mollScale θ a (y - z) = 0 := by
  unfold mollScale
  have hn : 1 < ‖a⁻¹ • (y - z)‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, ← div_eq_inv_mul, lt_div_iff₀ ha, one_mul]
    have := norm_sub_norm_le y z
    linarith
  have : θ (a⁻¹ • (y - z)) = 0 := by
    by_contra h
    have hs : a⁻¹ • (y - z) ∈ tsupport θ := subset_tsupport _ (mem_support.2 h)
    have := hθ.tsupport_subset hs
    rw [mem_closedBall_zero_iff] at this
    linarith
  rw [this, mul_zero]

/-- **Far field of `A_{s,s}` on `𝓔_N`** (the corresponding source passage): if `‖x‖ > C_T √N + a` then
`A_{s,s}(x) = (1/N) Σ_i P_{s,s}[θ_a(x - ·)](Z_i(s)) = 0` on `𝓔_N`. -/
theorem occ_far_ss {Ω : Type*} {N : ℕ} {T CT : ℝ} {Y : ℝ → Ω → PS N} {ω : Ω}
    (hω : ω ∈ occEnergyEvent N T CT Y) {s : ℝ} (hs : s ∈ Icc 0 T) {θ : Space → ℝ}
    (hθ : IsRadialMollifier θ) {a : ℝ} (ha : 0 < a) {ν : ℝ} {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B' : ℝ≥0 → Ω' → Space) (hB : IsBrownian3 P' B') {x : Space}
    (hx : CT * Real.sqrt N + a < ‖x‖) :
    (1 / (N : ℝ)) * ∑ i : Fin N,
      occU P' B' ν E s s θ a x ((Y s ω).1 i, (Y s ω).2 i) = 0 := by
  have : ∀ i : Fin N, occU P' B' ν E s s θ a x ((Y s ω).1 i, (Y s ω).2 i) = 0 := by
    intro i
    rw [occU_self P' B' hB ν hE s θ a x]
    exact occ_mollScale_eq_zero hθ ha (ρ := CT * Real.sqrt N)
      (((le_add_of_nonneg_right (norm_nonneg _)).trans (hω s hs i)))
      hx
  simp [this]

/-- `C √N + 1 < N²` for all large `N` (so `N² = R_N` exceeds the support radius `C_T √N + a`,
`a ≤ 1`). -/
theorem occ_sqrt_lt_sq (C : ℝ) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → C * Real.sqrt N + 1 < (N : ℝ) ^ 2 := by
  refine ⟨⌈max C 0⌉₊ + 2, fun N hN => ?_⟩
  have hC : max C 0 ≤ ⌈max C 0⌉₊ := Nat.le_ceil _
  have hN' : (⌈max C 0⌉₊ : ℝ) + 2 ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ N := by positivity
  have hs : Real.sqrt N ≤ N := by
    have h1 : (1 : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) ⌈max C 0⌉₊]
    calc Real.sqrt N ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq h0
  have h2 : C * Real.sqrt N ≤ max C 0 * N :=
    calc C * Real.sqrt N ≤ max C 0 * Real.sqrt N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max C 0 * N := mul_le_mul_of_nonneg_left hs (le_max_right _ _)
  have h3 : max C 0 * N ≤ ((N : ℝ) - 2) * N := mul_le_mul_of_nonneg_right (by linarith) h0
  nlinarith

end TerminalFieldCoulomb.Cube
