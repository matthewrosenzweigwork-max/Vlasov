import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierInitConcrete
import TerminalFieldCoulomb.Hierarchy.BarrierLevelIdentity

/-!
# The initial bound at the source weight `G_L` (`cmp_barrier`; the corresponding source passage, the corresponding source passage)

`levelNormQ_prepared_init_le` needs `G_p ≤ |x|⁻¹` everywhere, which fails for `G_L = Φ_ζ − Φ_a` at
`x = 0` under the Lean convention `coulombPotential 0 = 0`. Here the hypothesis is weakened to
`x ≠ 0`, using that retained positions are a.e. pairwise distinct.

* `ae_retained_pos_ne`, `measurableSet_retained_pos_ne`, `retEnergy_eq_offDiag`.
* `levelNormQ_prepared_init_le_offDiag`, `levelNormQ_prepared_init_le_GL`: `hinit` for both
  eq:barrier and eq:ordinary at `G_L`, with `C₀(f₀, q, L)` chosen before `ψ, ζ, a`.
* `auxDens_zero`: the time-zero link `G(0) = G₀`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- Retained positions are pairwise distinct for a.e. `Z` (each coincidence set is a proper
linear subspace). -/
theorem ae_retained_pos_ne (k : ℕ) :
    ∀ᵐ Z : Fin k → Phase1, ∀ i j : Fin k, i ≠ j → (Z i).1 ≠ (Z j).1 := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => absurd hij h
  set L : (Fin k → Phase1) →ₗ[ℝ] Space :=
    LinearMap.fst ℝ Space Space ∘ₗ LinearMap.proj i - LinearMap.fst ℝ Space Space ∘ₗ LinearMap.proj j
  have hset : {Z : Fin k → Phase1 | (Z i).1 = (Z j).1} = (LinearMap.ker L : Set _) := by
    ext Z; simp [L, sub_eq_zero]
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    set x : Space := EuclideanSpace.single 0 1
    have hx : x ≠ 0 := by simp [x]
    have hm : (Pi.single i (x, 0) : Fin k → Phase1) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    simp [L, Ne.symm hij, hx] at hm
  have h0 : volume {Z : Fin k → Phase1 | (Z i).1 = (Z j).1} = 0 := by
    have : (volume : Measure Phase1).IsAddHaarMeasure := by
      show ((volume : Measure Space).prod volume).IsAddHaarMeasure
      infer_instance
    have : (volume : Measure (Fin k → Phase1)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    rw [hset]; exact Measure.addHaar_submodule _ _ hne
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with Z hZ
  exact fun _ h => hZ h

/-- Off the diagonal, `e_k` only sees `G_p` away from `0`. -/
theorem retEnergy_eq_offDiag {N k : ℕ} (Gp : Space → ℝ) {Z : Fin k → Phase1}
    (hZ : ∀ i j : Fin k, i ≠ j → (Z i).1 ≠ (Z j).1) :
    retEnergy N Gp Z = retEnergy N (fun x => if x = 0 then 0 else Gp x) Z := by
  unfold retEnergy Comparison.energyE
  congr 2
  refine Finset.sum_congr rfl fun p hp => ?_
  have hlt := (Finset.mem_filter.1 hp).2
  have h := hZ p.1 p.2 (ne_of_lt hlt)
  have h' : (Z p.1).1 - (Z p.2).1 ≠ 0 := sub_ne_zero.mpr h
  simp only [Phase.pos]
  exact (ite_eq_right_iff.mpr fun h0 => absurd h0 h').symm

theorem measurableSet_retained_pos_ne (k : ℕ) :
    MeasurableSet {Z : Fin k → Phase1 | ∀ i j : Fin k, i ≠ j → (Z i).1 ≠ (Z j).1} := by
  have : {Z : Fin k → Phase1 | ∀ i j : Fin k, i ≠ j → (Z i).1 ≠ (Z j).1} =
      ⋂ i, ⋂ j, {Z | i ≠ j → (Z i).1 ≠ (Z j).1} := by ext; simp
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · have hm : MeasurableSet {Z : Fin k → Phase1 | (Z i).1 = (Z j).1} :=
      measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i))
        (measurable_fst.comp (measurable_pi_apply j))
    convert hm.compl using 1
    ext Z; simp [hij]

/-- **Concrete initial bound for a pair weight bounded by Coulomb only off the diagonal**
(the corresponding source passage): as `levelNormQ_prepared_init_le`, with `G_p(x) ≤ |x|⁻¹` required only for `x ≠ 0`
(true of `G_L = Φ_ζ − Φ_a`, whose value at `0` is not dominated by the Lean convention
`coulombPotential 0 = 0`). Same constant `C₀(f₀, q, L)`. -/
theorem levelNormQ_prepared_init_le_offDiag {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {q : ℝ}
    (hq : 0 < q) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (Gp : Space → ℝ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      (∀ x, 0 ≤ Gp x) → Measurable Gp → (∀ x, x ≠ 0 → Gp x ≤ coulombPotential x) →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N Gp q (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * C0 ^ k * Real.exp (16 * R) ∧
          levelNormQ N Gp q (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * C0 ^ k * ordWeight R k := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := hf₀.2.2.1.isCompact.isBounded.subset_closedBall 0
    exact ⟨r, fun z hz => by
      simpa using hr (subset_tsupport f₀ (Function.mem_support.2 hz))⟩
  have hsupp : ∀ z, f₀ z ≠ 0 → ‖z.pos‖ ≤ r ∧ ‖z.vel‖ ≤ r := fun z hz =>
    ⟨(WithLp.norm_fst_le (x := z)).trans (hr z hz), (WithLp.norm_snd_le (x := z)).trans (hr z hz)⟩
  set J : ℝ := ∫ z : Phase1, f₀ (toPhaseL z) ^ q
  have hJ : 0 ≤ J := integral_nonneg fun z => Real.rpow_nonneg (hf₀.1 _) _
  set C : ℝ := 2 + r ^ 2 + L + r ^ 2
  have hC : 0 ≤ C := by positivity
  refine ⟨(1 + C) ^ 8 * J ^ (1 / q), by positivity, ?_⟩
  intro η χ R p N Gp w hη hχ hR hN hp hGp0 hGpm hGp hwm hw0 hint hnorm k hk
  have hp0 : 0 < p := by linarith
  have hc2 : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp0 two_pos]; linarith
  have h : k + (N - k) = N := Nat.add_sub_cancel' hk
  have hG0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hp0.le
  have hGm : Measurable (preparedDensityPS (N := N) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  set S := {Z : Fin k → Phase1 | ∀ i j : Fin k, i ≠ j → (Z i).1 ≠ (Z j).1} with hS
  have hSm : MeasurableSet S := measurableSet_retained_pos_ne k
  set H := markedMarginalCast k (N - k) h (preparedDensityPS χ η R p f₀) w with hHdef
  have hHm : Measurable H := measurable_markedMarginal k (N - k) (hGm.comp (measurable_castPS h)) hwm
  have hH0 : ∀ Z, 0 ≤ H Z := markedMarginal_nonneg k (N - k) (fun _ => hG0 _) hw0
  have hHf := markedMarginalCast_prepared_le (η := η) (R := R) hχ hp0 hf₀.1 hw0 hint hnorm h
  set Gp' : Space → ℝ := fun x => if x = 0 then 0 else Gp x
  have hGp' : ∀ x, Gp' x ≤ coulombPotential x := fun x => by
    by_cases hx : x = 0
    · simp [Gp', hx, coulombPotential]
    · simpa [Gp', hx] using hGp x hx
  have hen : ∀ Z, S.indicator H Z ≠ 0 → retEnergy N Gp Z ≤ C * k + 2 * R := fun Z hZ => by
    have hZS : Z ∈ S := by
      by_contra hc; exact hZ (Set.indicator_of_notMem hc _)
    have hHZ : H Z ≠ 0 := by rwa [Set.indicator_of_mem hZS] at hZ
    rw [retEnergy_eq_offDiag Gp hZS]
    have := retEnergy_le_of_markedMarginalCast_ne_zero (Gp := Gp') (w := w) (p := p) hη hL hχ
      hR hN hGp' hsupp h Z hHZ
    simp only [C]; linarith
  have hIm : Measurable (S.indicator H) := hHm.indicator hSm
  have hI0 : ∀ Z, 0 ≤ S.indicator H Z := fun Z => Set.indicator_nonneg (fun Z _ => hH0 Z) Z
  have hIf : ∀ Z, S.indicator H Z ≤ p⁻¹ * ∏ i, f₀ (toPhaseL (Z i)) := fun Z => by
    by_cases hZ : Z ∈ S
    · rw [Set.indicator_of_mem hZ]; exact hHf Z
    · rw [Set.indicator_of_notMem hZ]
      exact mul_nonneg (inv_nonneg.2 hp0.le) (Finset.prod_nonneg fun i _ => hf₀.1 _)
  have hfq := integrable_comp_toPhaseL_rpow hf₀ hq
  have hae : ∫ Z, (retWeight N Gp Z * H Z) ^ q = ∫ Z, (retWeight N Gp Z * S.indicator H Z) ^ q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_retained_pos_ne k] with Z hZ
    rw [Set.indicator_of_mem (show Z ∈ S from hZ)]
  rw [levelNormQ_eq_rpow hGp0 hG0 hw0 h, hae]
  constructor
  · have := integral_retWeight_rpow_init_le_of_weight (N := N) (k := k) hGp0 hGpm hq
      (K := (1 + C) ^ (8 * k) * Real.exp (16 * R)) (by positivity) (inv_nonneg.2 hp0.le)
      (fun z => hf₀.1 (toPhaseL z)) hfq hIm hI0 hIf
      (fun Z hZ => retWeight_le_of_retEnergy_le hGp0 hC hR.le (hen Z hZ))
    refine this.trans ?_
    rw [← mul_assoc]
    exact init_const_bridge hc2 hC hJ (Real.exp_pos _).le k
  · have := integral_retWeight_rpow_init_le_of_weight (N := N) (k := k) hGp0 hGpm hq
      (K := (1 + C) ^ (8 * k) * ordWeight R k) (by have := ordWeight_pos hR.le k; positivity)
      (inv_nonneg.2 hp0.le)
      (fun z => hf₀.1 (toPhaseL z)) hfq hIm hI0 hIf
      (fun Z hZ => retWeight_le_ord_of_retEnergy_le hGp0 hC hR.le (hen Z hZ))
    refine this.trans ?_
    rw [← mul_assoc]
    exact init_const_bridge hc2 hC hJ (ordWeight_pos hR.le k).le k

/-- **`hinit` at the source weight `G_L`** (the corresponding source passage): `C₀(f₀, q, L)` is chosen before the mollifier,
`ζ < a`, the cuts, `R`, `p`, `N` and the mark. -/
theorem levelNormQ_prepared_init_le_GL {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {q : ℝ}
    (hq : 0 < q) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (ψ : Space → ℝ) (ζ a : ℝ), IsRadialMollifier ψ → 0 < ζ → ζ < a →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R) ∧
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤ 2 * C0 ^ k * ordWeight R k := by
  obtain ⟨C0, hC0, h⟩ := levelNormQ_prepared_init_le_offDiag hf₀ hq hL
  refine ⟨C0, hC0, fun ψ ζ a hψ hζ hζa η χ R p N w hη hχ hR hN hp hwm hw0 hint hnorm => ?_⟩
  obtain ⟨hGp, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  exact h η χ R p N _ w hη hχ hR hN hp hGp0 hGp.continuous.measurable
    (fun x hx => ((hψ.zeta_regularized hζ hζa).2.1 x hx).2) hwm hw0 hint hnorm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **Time-zero link** `G(0) = G₀`: the flow is the identity at `t = 0`, so `auxDens` at `0` is
the launch density (for `G₀ = preparedDensityPS`, `G(0)` is the prepared density). -/
theorem auxDens_zero [IsProbabilityMeasure P] {N : ℕ} {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    (hζ : 0 < ζ) (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E)
    {G₀ : PS N → ℝ} {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) :
    auxDens P G₀ Ψ 0 = G₀ := by
  funext z
  unfold auxDens
  have hid : ∀ ω, Ψ 0 ω z = z := fun ω => by
    have h := hΨ 0 le_rfl ω z
    rwa [HRS.picardLim_of_nonpos _ (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N) _
      (hW'.cont ω) (hW'.zero ω) z le_rfl] at h
  simp only [hid, integral_const, probReal_univ, one_smul]

end TerminalFieldCoulomb.Hierarchy
