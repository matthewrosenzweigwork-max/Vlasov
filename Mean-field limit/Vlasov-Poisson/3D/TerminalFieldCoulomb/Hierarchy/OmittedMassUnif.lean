import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalWeightUnif

/-!
# Uniform bound on the omitted-label mass of the transported density (used in `hier_smooth_regularity`)

Source (the corresponding source passage): at fixed noise the transported density is bounded and supported in a box of
deterministic volume, so its integral over the omitted labels is bounded uniformly in `t ≤ T`,
in the noise and in the retained variables.  Combined with the pointwise flux bounds of
`MarginalWeightUnif` (`enorm_fluxJ_le`, `enorm_srcS1_le`, `enorm_srcS2_le`, `enorm_srcS3Bound_le`,
`lintegral_enorm_markedMarginal1_le`, `lintegral_enorm_markedMarginal2_le`) this gives constant,
hence continuous, majorants for `J`, `S₁`, `S₂` and the `S₃` majorant on `[0, T] × (Phase1)^k`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Omitted-label mass of the transported density, uniformly bounded** (the corresponding source passage): for every
`t ∈ [0, T]`, every `Ψ` and every `Z_k`, `∫ |E G₀(Ψ_ω(Z_k, Z'))| dZ' ≤ C`.  Together with the
pointwise flux bounds this gives constant (hence continuous) majorants of the fluxes. -/
theorem zetaAux_omittedMass_le_unif [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀) {M₀ : ℝ} (hG₀M : ∀ y, |G₀ y| ≤ M₀) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m)),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
        (fun s => W' s ω) y t) = y) →
      (Measurable fun q : Ω × PS (k + m) => Ψ q.1 q.2) → ∀ Zk : Fin k → Phase1,
        ∫⁻ Z', ‖∫ ω, G₀ (Ψ ω ((markSplit k m).symm (Zk, Z'))) ∂P‖ₑ ≤ ENNReal.ofReal C := by
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_unif (N := k + m) hψ hξ hζ ha hb hbpos hE hEM ν
    hT hR
  have := sigmaFinite_volume_pi m
  set V : ℝ≥0∞ := volume (closedBall (0 : Space) ρ) with hV
  have hVfin : V < ∞ := measure_closedBall_lt_top
  have hfin : (V * V) ^ m < ∞ := ENNReal.pow_lt_top (ENNReal.mul_lt_top hVfin hVfin)
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hG₀M 0)
  refine ⟨M₀ * ((V * V) ^ m).toReal, by positivity, fun {t} ht Ψ hΨ hjm Zk => ?_⟩
  have hmeas : Measurable fun q : (Fin m → Phase1) × Ω =>
      ENNReal.ofReal ‖G₀ (Ψ q.2 ((markSplit k m).symm (Zk, q.1)))‖ :=
    (hG₀m.comp (hjm.comp (measurable_snd.prodMk ((markSplit k m).symm.measurable.comp
      (measurable_const.prodMk measurable_fst))))).norm.ennreal_ofReal
  have hω : ∀ ω, ∫⁻ Z', ENNReal.ofReal ‖G₀ (Ψ ω ((markSplit k m).symm (Zk, Z')))‖ ≤
      ENNReal.ofReal M₀ * (V * V) ^ m := by
    intro ω
    set a' := noiseVel ν (fun s => W' s ω) t
    set c' := ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s
    set S : Set (Fin m → Phase1) := Set.pi univ fun j =>
      closedBall (c' (Fin.natAdd k j)) ρ ×ˢ closedBall (a' (Fin.natAdd k j)) ρ with hS
    have hSm : MeasurableSet S :=
      MeasurableSet.univ_pi fun j => measurableSet_closedBall.prod measurableSet_closedBall
    have hSvol : volume S ≤ (V * V) ^ m := by
      rw [hS, volume_pi, Measure.pi_pi]
      calc ∏ j : Fin m, volume (closedBall (c' (Fin.natAdd k j)) ρ ×ˢ
            closedBall (a' (Fin.natAdd k j)) ρ)
          = ∏ _j : Fin m, (V * V) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [Measure.volume_eq_prod, Measure.prod_prod,
              Measure.addHaar_closedBall_center volume (c' (Fin.natAdd k j)) ρ,
              Measure.addHaar_closedBall_center volume (a' (Fin.natAdd k j)) ρ]
        _ ≤ (V * V) ^ m := by simp
    calc ∫⁻ Z', ENNReal.ofReal ‖G₀ (Ψ ω ((markSplit k m).symm (Zk, Z')))‖
        ≤ ∫⁻ Z', S.indicator (fun _ => ENNReal.ofReal M₀) Z' := by
          refine lintegral_mono fun Z' => ?_
          by_cases hz : G₀ (Ψ ω ((markSplit k m).symm (Zk, Z'))) = 0
          · simp [hz]
          obtain ⟨h1', h2'⟩ := hbox ht (hW'.cont ω) (hW'.zero ω) (Ψ ω) (hΨ ω) hsupp hz
          have hmem : Z' ∈ S := by
            refine mem_univ_pi.2 fun j => ?_
            obtain ⟨hp, hv⟩ := markSplit_symm_snd_pos k m Zk Z' j
            refine ⟨?_, ?_⟩
            · show (Z' j).1 ∈ closedBall (c' (Fin.natAdd k j)) ρ
              rw [mem_closedBall, dist_eq_norm, ← hp]
              exact (norm_le_pi_norm _ (Fin.natAdd k j)).trans h2'
            · show (Z' j).2 ∈ closedBall (a' (Fin.natAdd k j)) ρ
              rw [mem_closedBall, dist_eq_norm, ← hv]
              exact (norm_le_pi_norm _ (Fin.natAdd k j)).trans h1'
          rw [indicator_of_mem hmem, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (hG₀M _)
      _ = ENNReal.ofReal M₀ * volume S := lintegral_indicator_const hSm _
      _ ≤ _ := by gcongr
  calc ∫⁻ Z', ‖∫ ω, G₀ (Ψ ω ((markSplit k m).symm (Zk, Z'))) ∂P‖ₑ
      ≤ ∫⁻ Z', ∫⁻ ω, ENNReal.ofReal ‖G₀ (Ψ ω ((markSplit k m).symm (Zk, Z')))‖ ∂P := by
        refine lintegral_mono fun Z' => (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        exact lintegral_congr fun ω => (ofReal_norm _).symm
    _ = ∫⁻ ω, (∫⁻ Z' : Fin m → Phase1,
          ENNReal.ofReal ‖G₀ (Ψ ω ((markSplit k m).symm (Zk, Z')))‖) ∂P :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ _ω, ENNReal.ofReal M₀ * (V * V) ^ m ∂P := lintegral_mono hω
    _ = ENNReal.ofReal (M₀ * ((V * V) ^ m).toReal) := by
        rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul hM0,
          ENNReal.ofReal_toReal hfin.ne]

end TerminalFieldCoulomb.Hierarchy
