import Mathlib
import TerminalFieldCoulomb.Hierarchy.AcceptanceReg

/-!
# `acceptance_prep` (supporting estimate; manuscript the corresponding source passage)

The independent initial sample (a standard launch `(X₀, V₀)` of i.i.d. points of law `f₀`) is
accepted with probability `χ(U/R)`, using an additional independent uniform variable `ξ`:
`𝒜 = {ξ < acceptFactor(X₀)}` (the acceptance factor is `χ(U/R)` off the diagonals and `0` on
them; the diagonals are a null set, `ae_offDiag`, advisory A7). With `U = Σ_i η(S_i)`:

* `p_N → 1`, quantitatively `P(𝒜ᶜ) ≤ C/(N R)` (rejection requires `U > R`; `E U ≤ C/N` by the
  reviewed `initial_excess`);
* `eq:path-reject-energy`: `N E[(1 + H_N(0)) 1_{𝒜ᶜ}] ≤ C/R + C/N`;
* `eq:initialbound` on `𝒜` (almost surely), for every number `k` of retained rows, and
  `H_N(0) ≤ C₀ + R/N` on `𝒜`;
* `G_N⁰ = p_N⁻¹ f₀^{⊗N} χ(U/R) ∈ C¹_c` (`prepared_density_C1c`, file `AcceptanceReg`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep

section Launch

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

/-- **The diagonals are a null set** for a standard launch. -/
theorem ae_offDiag (hf₀ : IsAdmissibleDatum f₀) (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    ∀ᵐ ω ∂P, OffDiag (X₀ ω) := by
  have hpair : ∀ i j : Fin N, i ≠ j → P {ω | X₀ ω i = X₀ ω j} = 0 := by
    intro i j hij
    have hind : IndepFun (fun ω => X₀ ω i) (fun ω => X₀ ω j) P := (iIndep_X₀ hL).indepFun hij
    have hdiag : MeasurableSet {p : Space × Space | p.1 = p.2} := measurableSet_diagonal
    set H : Space → Space → ℝ≥0∞ := fun x y => {p : Space × Space | p.1 = p.2}.indicator 1 (x, y)
    have hH : Measurable (uncurry H) := (measurable_one.indicator hdiag)
    have h1 := lintegral_indep_pair (measurable_X₀ hL i) (measurable_X₀ hL j) hind H hH
    have h2 : ∀ x, ∫⁻ ω, H x (X₀ ω j) ∂P = 0 := by
      intro x
      have hm : Measurable fun y : Space => H x y := hH.comp measurable_prodMk_left
      rw [lintegral_X₀ hf₀ hL j _ hm]
      have : (fun y => posDensity f₀ y * H x y) = ({x} : Set Space).indicator
          (fun y => posDensity f₀ y) := by
        funext y
        by_cases hy : y = x
        · subst hy; simp [H]
        · have : ¬ (x = y) := fun h => hy h.symm
          simp [H, hy, this]
      rw [this, lintegral_indicator (measurableSet_singleton x), Measure.restrict_singleton]
      simp
    have e : P {ω | X₀ ω i = X₀ ω j} = ∫⁻ ω, H (X₀ ω i) (X₀ ω j) ∂P := by
      have hf : (fun ω => H (X₀ ω i) (X₀ ω j)) = {ω | X₀ ω i = X₀ ω j}.indicator 1 := by
        funext ω; simp [H, Set.indicator]
      rw [hf, lintegral_indicator_one (measurableSet_eq_fun (measurable_X₀ hL i)
        (measurable_X₀ hL j))]
    rw [e, h1]; simp [h2]
  have : ∀ i j : Fin N, ∀ᵐ ω ∂P, i ≠ j → X₀ ω i ≠ X₀ ω j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun ω h => absurd hij h
    · have h' : ∀ᵐ ω ∂P, X₀ ω i ≠ X₀ ω j := ae_iff.2 (by simpa using hpair i j hij)
      filter_upwards [h'] with ω hω _ using hω
  have h2 : ∀ᵐ ω ∂P, ∀ i j : Fin N, i ≠ j → X₀ ω i ≠ X₀ ω j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => this i j
  filter_upwards [h2] with ω hω using hω

/-- Almost surely all initial points lie in the support of `f₀`. -/
theorem ae_mem_tsupport (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (hf₀ : IsAdmissibleDatum f₀) :
    ∀ᵐ ω ∂P, ∀ i, phase (X₀ ω i) (V₀ ω i) ∈ tsupport f₀ := by
  refine ae_all_iff.2 fun i => ?_
  have hlaw := hL.2.2.2.2.1 i
  have hm : MeasurableSet (tsupport f₀)ᶜ := (isClosed_tsupport f₀).measurableSet.compl
  have h0 : densityLaw f₀ (tsupport f₀)ᶜ = 0 := by
    unfold densityLaw
    rw [withDensity_apply _ hm]
    refine (setLIntegral_eq_zero_iff hm (ENNReal.measurable_ofReal.comp
      hf₀.2.1.continuous.measurable)).2 (Eventually.of_forall fun z hz => ?_)
    show ENNReal.ofReal (f₀ z) = 0
    rw [image_eq_zero_of_notMem_tsupport hz, ENNReal.ofReal_zero]
  have : P ((fun ω => phase (X₀ ω i) (V₀ ω i)) ⁻¹' (tsupport f₀)ᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm, hlaw.map_eq]; exact h0
  rw [ae_iff]
  exact this

end Launch

/-- **`acceptance_prep`** (the corresponding source passage). Let `f₀` be admissible. There is `L₀` such that for every
`L ≥ L₀` there are constants `C, C₀` (depending on `f₀`, `L`) with the following properties, for
every `C¹` excess cut `η` (the corresponding source passage) and acceptance cut `χ` (the corresponding source passage), every `N ≥ 1`, `R > 0`, every
standard launch `(X₀, V₀, W)` and every uniform variable `ξ` on `[0, 1]` independent of the
initial sample, with acceptance event `𝒜 = {ξ < acceptFactor χ η R N X₀}`:
1. `P(𝒜ᶜ) ≤ C/(N R)` (hence `p_N = P(𝒜) → 1`);
2. `N E[(1 + H_N(0)) 1_{𝒜ᶜ}] ≤ C/R + C/N` (`eq:path-reject-energy`);
3. almost surely on `𝒜`, `eq:initialbound` holds for every number `k` of retained rows with
   constant `C₀`, and `H_N(0) ≤ C₀ + R/N`. -/
theorem acceptance_prep {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ C C₀ : ℝ, 0 ≤ C ∧ ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ (N : ℕ), 1 ≤ N → ∀ R : ℝ, 0 < R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) (ξ : Ω → ℝ),
        IsStandardLaunch P N f₀ X₀ V₀ W → Measurable ξ →
        HasLaw ξ (volume.restrict (Icc (0 : ℝ) 1)) P →
        IndepFun ξ (fun ω => (X₀ ω, V₀ ω)) P →
        P {ω | acceptFactor χ η R N (X₀ ω) ≤ ξ ω} ≤ ENNReal.ofReal (C / (N * R)) ∧
        (N : ℝ≥0∞) * ∫⁻ ω in {ω | acceptFactor χ η R N (X₀ ω) ≤ ξ ω},
            ENNReal.ofReal (1 + fullEnergy N (X₀ ω) (V₀ ω)) ∂P ≤
          ENNReal.ofReal (C / R + C / N) ∧
        ∀ᵐ ω ∂P, ξ ω < acceptFactor χ η R N (X₀ ω) →
          (∀ k : ℕ, (k : ℝ) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < k), ‖V₀ ω i‖ ^ 2 +
              (2 / N) * ∑ i : Fin N, ∑ j : Fin N,
                (if i < j ∧ (j : ℕ) < k then coulombPotential (X₀ ω i - X₀ ω j) else 0) ≤
              C₀ * k + 2 * R) ∧
          fullEnergy N (X₀ ω) (V₀ ω) ≤ C₀ + R / N := by
  obtain ⟨L₀, hL₀⟩ := initial_excess hf₀
  -- velocity bound on the support
  obtain ⟨Vm, hVm⟩ := hf₀.2.2.1.isCompact.isBounded.subset_closedBall (0 : Phase)
  set V := max Vm 0 with hVdef
  have hV0 : 0 ≤ V := le_max_right _ _
  have hvel : ∀ z ∈ tsupport f₀, ‖z.vel‖ ≤ V := fun z hz => by
    have := hVm hz
    rw [mem_closedBall_zero_iff] at this
    exact (Glassey.norm_vel_le z).trans (this.trans (le_max_left _ _))
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨CU, hCU0, hCU⟩ := hL₀ L hLL₀
  set c₁ := (V ^ 2 + L + 1) / 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨(1 + c₁ + 1) * CU, 1 + V ^ 2 + L + 1, by positivity, ?_⟩
  intro η hη χ hχ N hN R hR Ω _ P _ X₀ V₀ W ξ hL' hξm hξ hind
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hU := hCU η (fun s => ⟨(le_max_right _ _).trans (hη.lower s), hη.upper s⟩) N hN P X₀ V₀ W hL'
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ hR hN).continuous
  have hXm : Measurable X₀ := measurable_fst.comp hL'.1
  have hUm : Measurable fun ω => excessU η N (X₀ ω) := by
    unfold excessU tagPotential coulombPotential
    exact Finset.measurable_sum _ fun i _ => hη.contDiff.continuous.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (((measurable_pi_apply i).comp hXm).sub ((measurable_pi_apply j).comp hXm)).norm.inv))
  have hU_eq : ∫⁻ ω, ENNReal.ofReal (excessU η N (X₀ ω)) ∂P ≤ ENNReal.ofReal (CU / N) := hU
  -- the uniform variable
  have hunif : ∀ c ∈ Icc (0 : ℝ) 1, P {ω | c ≤ ξ ω} = ENNReal.ofReal (1 - c) := by
    intro c hc
    have : P {ω | c ≤ ξ ω} = (P.map ξ) (Ici c) := by
      rw [Measure.map_apply hξm measurableSet_Ici]; rfl
    rw [this, hξ.map_eq, Measure.restrict_apply measurableSet_Ici,
      show Ici c ∩ Icc 0 1 = Icc c 1 by
        ext u; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor
        · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, hc.1.trans h1, h3⟩, Real.volume_Icc]
  -- conditioning on the initial sample
  have hpair : Measurable fun ω => (X₀ ω, V₀ ω) := hL'.1
  have hcond : ∀ F : (Fin N → Space) × (Fin N → Space) → ℝ≥0∞, Measurable F →
      ∫⁻ ω, F (X₀ ω, V₀ ω) * {ω | acceptFactor χ η R N (X₀ ω) ≤ ξ ω}.indicator 1 ω ∂P =
        ∫⁻ ω, F (X₀ ω, V₀ ω) * ENNReal.ofReal (1 - acceptFactor χ η R N (X₀ ω)) ∂P := by
    intro F hF
    set H : (Fin N → Space) × (Fin N → Space) → ℝ → ℝ≥0∞ := fun p u =>
      F p * {q : (Fin N → Space) × ℝ | acceptFactor χ η R N q.1 ≤ q.2}.indicator 1 (p.1, u)
    have hset : MeasurableSet {q : (Fin N → Space) × ℝ | acceptFactor χ η R N q.1 ≤ q.2} :=
      measurableSet_le (hacc_c.measurable.comp measurable_fst) measurable_snd
    have hH : Measurable (uncurry H) :=
      (hF.comp measurable_fst).mul ((measurable_one.indicator hset).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have h1 := lintegral_indep_pair hpair hξm hind.symm H hH
    have hL : ∫⁻ ω, F (X₀ ω, V₀ ω) * {ω | acceptFactor χ η R N (X₀ ω) ≤ ξ ω}.indicator 1 ω ∂P =
        ∫⁻ ω, H (X₀ ω, V₀ ω) (ξ ω) ∂P := by
      refine lintegral_congr fun ω => ?_
      simp only [H, Set.indicator, mem_setOf_eq, Pi.one_apply]
    have hinner : ∀ p : (Fin N → Space) × (Fin N → Space), ∫⁻ ω, H p (ξ ω) ∂P =
        F p * ENNReal.ofReal (1 - acceptFactor χ η R N p.1) := by
      intro p
      have hm : Measurable fun ω => {q : (Fin N → Space) × ℝ |
          acceptFactor χ η R N q.1 ≤ q.2}.indicator (1 : (Fin N → Space) × ℝ → ℝ≥0∞) (p.1, ξ ω) :=
        (measurable_one.indicator hset).comp (measurable_const.prodMk hξm)
      simp only [H]
      rw [lintegral_const_mul _ hm]
      congr 1
      have e : (fun ω => {q : (Fin N → Space) × ℝ |
          acceptFactor χ η R N q.1 ≤ q.2}.indicator (1 : (Fin N → Space) × ℝ → ℝ≥0∞) (p.1, ξ ω)) =
          {ω | acceptFactor χ η R N p.1 ≤ ξ ω}.indicator 1 := by
        funext ω; simp only [Set.indicator, mem_setOf_eq, Pi.one_apply]
      rw [e, lintegral_indicator_one (measurableSet_le measurable_const hξm)]
      exact hunif _ (acceptFactor_mem hχ _)
    rw [hL, h1]
    simp_rw [hinner]
    rw [lintegral_map (f := fun p => F p * ENNReal.ofReal (1 - acceptFactor χ η R N p.1))
      (hF.mul (ENNReal.measurable_ofReal.comp (measurable_const.sub
        (hacc_c.measurable.comp measurable_fst)))) hpair]
  -- almost sure facts
  have hoff := ae_offDiag hf₀ hL'
  have hsupp := ae_mem_tsupport hL' hf₀
  have hvb : ∀ᵐ ω ∂P, ∀ i, ‖V₀ ω i‖ ≤ V := by
    filter_upwards [hsupp] with ω hω i
    have := hvel _ (hω i)
    simpa using this
  have hξ0 : ∀ᵐ ω ∂P, 0 ≤ ξ ω := by
    have h := hunif 0 ⟨le_rfl, zero_le_one⟩
    rw [sub_zero, ENNReal.ofReal_one] at h
    have : P {ω | 0 ≤ ξ ω}ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (measurableSet_le measurable_const hξm)]; exact h
    exact ae_iff.2 this
  set A' := {ω | acceptFactor χ η R N (X₀ ω) ≤ ξ ω} with hA'
  have hA'm : MeasurableSet A' :=
    measurableSet_le (hacc_c.measurable.comp hXm) hξm
  -- rejection weight
  have hrej : ∀ᵐ ω ∂P, 1 - acceptFactor χ η R N (X₀ ω) ≤
      (if R < excessU η N (X₀ ω) then 1 else 0) := by
    filter_upwards [hoff] with ω hω using one_sub_acceptFactor_le hχ hR hω
  have hind_le : ∀ ω, (if R < excessU η N (X₀ ω) then (1 : ℝ) else 0) ≤
      excessU η N (X₀ ω) / R := by
    intro ω
    split_ifs with h
    · rw [le_div_iff₀ hR, one_mul]; exact h.le
    · exact div_nonneg (excessU_nonneg hη _) hR.le
  have hUlint : ∫⁻ ω, ENNReal.ofReal (excessU η N (X₀ ω)) ∂P ≤ ENNReal.ofReal (CU / N) := hU
  have hE : Measurable fun p : (Fin N → Space) × (Fin N → Space) => fullEnergy N p.1 p.2 := by
    unfold fullEnergy tagPotential coulombPotential
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2).div_const 2)).add
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_const.mul
        (Finset.measurable_sum _ fun j _ => (((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply j).comp measurable_fst)).norm.inv)))
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `P(𝒜ᶜ) ≤ C/(NR)`
    have e := hcond (fun _ => 1) measurable_const
    simp only [one_mul] at e
    rw [← lintegral_indicator_one hA'm, e]
    calc ∫⁻ ω, ENNReal.ofReal (1 - acceptFactor χ η R N (X₀ ω)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal R⁻¹ * ENNReal.ofReal (excessU η N (X₀ ω)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hrej] with ω hω
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]
          refine ENNReal.ofReal_le_ofReal (hω.trans ((hind_le ω).trans (le_of_eq ?_)))
          rw [div_eq_inv_mul]
      _ = ENNReal.ofReal R⁻¹ * ∫⁻ ω, ENNReal.ofReal (excessU η N (X₀ ω)) ∂P :=
          lintegral_const_mul (f := fun ω => ENNReal.ofReal (excessU η N (X₀ ω))) _
            (ENNReal.measurable_ofReal.comp hUm)
      _ ≤ ENNReal.ofReal R⁻¹ * ENNReal.ofReal (CU / N) := by gcongr
      _ ≤ ENNReal.ofReal ((1 + c₁ + 1) * CU / (N * R)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show R⁻¹ * (CU / N) = CU / (N * R) by field_simp]
          gcongr
          nlinarith
  · -- 2. `eq:path-reject-energy`
    have e := hcond (fun p => ENNReal.ofReal (1 + fullEnergy N p.1 p.2))
      (ENNReal.measurable_ofReal.comp (measurable_const.add hE))
    have e2 : ∫⁻ ω in A', ENNReal.ofReal (1 + fullEnergy N (X₀ ω) (V₀ ω)) ∂P =
        ∫⁻ ω, ENNReal.ofReal (1 + fullEnergy N (X₀ ω) (V₀ ω)) * A'.indicator 1 ω ∂P := by
      rw [← lintegral_indicator hA'm]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ A' <;> simp [Set.indicator, h]
    rw [e2, e]
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (1 + fullEnergy N (X₀ ω) (V₀ ω)) *
        ENNReal.ofReal (1 - acceptFactor χ η R N (X₀ ω)) ≤
        ENNReal.ofReal ((1 + c₁) / R + 1 / (2 * N)) *
          ENNReal.ofReal (excessU η N (X₀ ω)) := by
      filter_upwards [hrej, hvb] with ω hω hv
      have hH := energy_le hη hN hv (x := X₀ ω)
      have hH0 : 0 ≤ fullEnergy N (X₀ ω) (V₀ ω) := by
        unfold fullEnergy
        exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => tagPotential_nonneg _ _))
      have hU0 := excessU_nonneg hη (X₀ ω)
      have ha := acceptFactor_mem hχ (η := η) (R := R) (X₀ ω)
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set u := excessU η N (X₀ ω)
      have hi := hind_le ω
      have hi1 : (if R < u then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hi0 : (0 : ℝ) ≤ if R < u then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hiu : u * (if R < u then (1 : ℝ) else 0) ≤ u := by nlinarith
      calc (1 + fullEnergy N (X₀ ω) (V₀ ω)) * (1 - acceptFactor χ η R N (X₀ ω))
          ≤ (1 + c₁ + u / (2 * N)) * (if R < u then 1 else 0) := by
            apply mul_le_mul (by rw [hc₁]; linarith) hω (by linarith [ha.2]) (by positivity)
        _ = (1 + c₁) * (if R < u then 1 else 0) + (u * (if R < u then 1 else 0)) / (2 * N) := by
            ring
        _ ≤ (1 + c₁) * (u / R) + u / (2 * N) := by
            gcongr
        _ = ((1 + c₁) / R + 1 / (2 * N)) * u := by ring
    calc (N : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (1 + fullEnergy N (X₀ ω) (V₀ ω)) *
          ENNReal.ofReal (1 - acceptFactor χ η R N (X₀ ω)) ∂P
        ≤ (N : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal ((1 + c₁) / R + 1 / (2 * N)) *
          ENNReal.ofReal (excessU η N (X₀ ω)) ∂P := by gcongr 1; exact lintegral_mono_ae hpt
      _ = (N : ℝ≥0∞) * (ENNReal.ofReal ((1 + c₁) / R + 1 / (2 * N)) *
          ∫⁻ ω, ENNReal.ofReal (excessU η N (X₀ ω)) ∂P) := by
          rw [lintegral_const_mul (f := fun ω => ENNReal.ofReal (excessU η N (X₀ ω))) _
            (ENNReal.measurable_ofReal.comp hUm)]
      _ ≤ (N : ℝ≥0∞) * (ENNReal.ofReal ((1 + c₁) / R + 1 / (2 * N)) * ENNReal.ofReal (CU / N)) := by
          gcongr
      _ = ENNReal.ofReal ((1 + c₁) * CU / R + CU / (2 * N)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
      _ ≤ ENNReal.ofReal ((1 + c₁ + 1) * CU / R + (1 + c₁ + 1) * CU / N) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 + c₁) * CU / R ≤ (1 + c₁ + 1) * CU / R :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hCU0) hR.le
          have h2 : CU / (2 * N) ≤ (1 + c₁ + 1) * CU / N := by
            rw [div_le_div_iff₀ (by positivity) hN0]
            nlinarith [mul_nonneg (mul_nonneg hCU0 hN0.le) hc₁0, mul_nonneg hCU0 hN0.le]
          linarith
  · -- 3. on acceptance
    filter_upwards [hvb, hξ0] with ω hv hξω hacc
    have hpos : 0 < acceptFactor χ η R N (X₀ ω) := lt_of_le_of_lt hξω hacc
    refine ⟨initial_bound hη hL0 hχ hR hN hv hpos, ?_⟩
    have hH := energy_le hη hN hv (x := X₀ ω)
    have hU2 := (acceptFactor_pos hχ hR hpos).2
    have : excessU η N (X₀ ω) / (2 * N) ≤ R / N := by
      rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith
    have hc : c₁ ≤ 1 + V ^ 2 + L + 1 := by rw [hc₁]; nlinarith
    linarith

end TerminalFieldCoulomb.Hierarchy
