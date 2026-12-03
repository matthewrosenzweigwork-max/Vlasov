import Mathlib
import TerminalFieldCoulomb.Cube.PathWeightEndpoint
import TerminalFieldCoulomb.Cube.PathWeightAugTest
import TerminalFieldCoulomb.Cube.PathWeightAugSDE

/-!
# The forward equation with a scalar potential (`cube_smooth_regularity`, the corresponding source passage)

Source the corresponding source passage: the path-weighted density `F_N(s)` "satisfies the full forward equation with scalar
potential".  For an abstract continuous potential `V`, bounded by `c₀` on `[0, T]`, and the density
`F(s) = pathWeightedDens` of the weighted law `E[· exp(-d ∫₀ˢ V(σ, Y_σ) dσ)]`:

  `∫ F(t) f(t) = ∫ F(0) f(0) + ∫₀ᵗ ∫ F(s) (L f − d V f)(s) ds`

(`pathWeighted_forward_eq`).  Route: augment the system with the action
(`isAdditiveSDESolution_aug`), apply `dynkin_additive` to the bounded smooth test
`f(t, y) χ(a)` (`isC12On_aug`, `genDrift_aug`), and identify both sides by endpoint evaluation
(`expect_path_weight_eq_integral_pathWeightedDens`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Forward

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}

set_option maxHeartbeats 1600000 in
/-- **Forward equation with scalar potential** for the path-weighted density. -/
theorem pathWeighted_forward_eq [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {b : ℝ → PS N → PS N} (hb : HRS.IsLipschitzDrift b) (hbc : Continuous (uncurry b))
    {σn : Fin N × Fin 3 → PS N}
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σn Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim b σn (fun t => W t ω) y s) = y)
    (hΨμ : ∀ s, 0 ≤ s → ∀ ω, MeasurePreserving (Ψ s ω) volume volume)
    (hΨm : ∀ s, 0 ≤ s → Measurable fun p : Ω × PS N => Ψ s p.1 p.2)
    {V : ℝ → PS N → ℝ} (hVc : Continuous (uncurry V)) {T c₀ : ℝ} (hT : 0 ≤ T)
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀) (d : ℝ)
    {f : ℝ → PS N → ℝ} (hf : HRS.IsC12On T univ f) {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C)
    (hDf : ∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C)
    (hG : ∀ t ∈ Icc 0 T, ∀ y, |genDrift T f b σn t y| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ z, pathWeightedDens P G₀ (Ψ t) b σn V W d t z * f t z =
      (∫ z, pathWeightedDens P G₀ (Ψ 0) b σn V W d 0 z * f 0 z) +
      ∫ s in Icc 0 t, ∫ z, pathWeightedDens P G₀ (Ψ s) b σn V W d s z *
        (genDrift T f b σn s z - d * V s z * f s z) := by
  by_cases hT0 : T = 0
  · have ht0 : t = 0 := le_antisymm (ht.2.trans hT0.le) ht.1
    subst ht0
    simp
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hV0 0 ⟨le_rfl, hT⟩ 0)
  obtain ⟨χ, hχ, ⟨Cχ, hCχ⟩, ⟨Cχ', hCχ'⟩, hχe⟩ := exists_expCutoff d (c₀ * T) (mul_nonneg hc₀ hT)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hfC 0 ⟨le_rfl, hT⟩ 0)
  have hCχ0 : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ 0)
  have hCχ'0 : 0 ≤ Cχ' := (abs_nonneg _).trans (hCχ' 0)
  have hVm : Measurable (uncurry V) := hVc.measurable
  have hfm : ∀ s ∈ Icc 0 T, Measurable (f s) := fun s hs =>
    (continuous_iff_continuousAt.2 fun x => (hf.hasFDerivAt s hs x trivial).continuousAt).measurable
  -- endpoint evaluation at times in `[0, T]`
  have E1 : ∀ s ∈ Icc 0 T, ∀ g : PS N → ℝ, Measurable g → ∀ c : ℝ, (∀ y, |g y| ≤ c) →
      ∫ ω, g (Y s ω) * Real.exp (-d * ∫ σ in (0 : ℝ)..s, V σ (Y σ ω)) ∂P =
        ∫ z, pathWeightedDens P G₀ (Ψ s) b σn V W d s z * g z := fun s hs g hg c hc =>
    expect_path_weight_eq_integral_pathWeightedDens hW hb (hY₀ 0) hY hG₀m hG₀0 hlaw hs.1 (Ψ s)
      (hΨ s hs.1) (hΨμ s hs.1) (hΨm s hs.1) hVm (c₀ := c₀)
      (fun σ hσ y => hV0 σ ⟨hσ.1, hσ.2.trans hs.2⟩ y) hg hc d
  have hAeq : ∀ s, 0 ≤ s → ∀ ω, ∫ σ in Icc 0 s, V σ (Y σ ω) = ∫ σ in (0 : ℝ)..s, V σ (Y σ ω) :=
    fun s hs ω => by
      rw [intervalIntegral.integral_of_le hs, integral_Icc_eq_integral_Ioc]
  have hAb : ∀ s ∈ Icc 0 T, ∀ ω, |∫ σ in Icc 0 s, V σ (Y σ ω)| ≤ c₀ * T := fun s hs ω => by
    rw [hAeq s hs.1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (f := fun σ => V σ (Y σ ω)) (C := c₀) (fun σ hσ => by
        rw [Set.uIoc_of_le hs.1] at hσ
        simpa [Real.norm_eq_abs] using hV0 σ ⟨hσ.1.le, hσ.2.trans hs.2⟩ _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at this
    exact this.trans (mul_le_mul_of_nonneg_left hs.2 hc₀)
  -- the augmented system
  have hY' := isAdditiveSDESolution_aug hY₀ hY hVc
  have hb' : Continuous (uncurry fun s (p : PS N × ℝ) => (b s p.1, V s p.1)) :=
    (hbc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hVc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hY₀' : ∀ t : ℝ, Measurable[ℱ t] fun ω => (Y₀ ω, (0 : ℝ)) := fun t =>
    (hY₀ t).prodMk measurable_const
  set C' : ℝ := (C * Cχ' + Cχ * C) + (Cχ * C + C * Cχ' * c₀) + Cχ * C with hC'
  have hΘC : ∀ s ∈ Icc 0 T, ∀ p : PS N × ℝ, |f s p.1 * χ p.2| ≤ C' := fun s hs p => by
    rw [abs_mul]
    have := mul_le_mul (hfC s hs p.1) (hCχ p.2) (abs_nonneg _) hC0
    have h1 : 0 ≤ C * Cχ' + Cχ * C := by positivity
    have h2 : 0 ≤ Cχ * C + C * Cχ' * c₀ := by positivity
    nlinarith
  have hΘD : ∀ s ∈ Icc 0 T, ∀ p : PS N × ℝ,
      ‖fderiv ℝ ((fun t (p : PS N × ℝ) => f t p.1 * χ p.2) s) p‖ ≤ C' := fun s hs p => by
    have := norm_fderiv_aug_le hf hχ hs (hfC s hs) (hDf s hs) hCχ hCχ' p
    have h2 : 0 ≤ Cχ * C + C * Cχ' * c₀ := by positivity
    have h3 : 0 ≤ Cχ * C := by positivity
    show ‖fderiv ℝ (fun p : PS N × ℝ => f s p.1 * χ p.2) p‖ ≤ C'
    linarith
  have hΘG : ∀ s ∈ Icc 0 T, ∀ p : PS N × ℝ,
      |genDrift T (fun t (p : PS N × ℝ) => f t p.1 * χ p.2) (fun s p => (b s p.1, V s p.1))
        (fun k => (σn k, (0 : ℝ))) s p| ≤ C' := fun s hs p => by
    rw [genDrift_aug hTpos hf hχ hs p]
    have h1 : |χ p.2 * genDrift T f b σn s p.1| ≤ Cχ * C := by
      rw [abs_mul]; exact mul_le_mul (hCχ _) (hG s hs _) (abs_nonneg _) hCχ0
    have h2 : |f s p.1 * deriv χ p.2 * V s p.1| ≤ C * Cχ' * c₀ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hfC s hs _) (hCχ' _) (abs_nonneg _) hC0) (hV0 s hs _)
        (abs_nonneg _) (by positivity)
    have h3 : 0 ≤ C * Cχ' + Cχ * C := by positivity
    have h4 : 0 ≤ Cχ * C := by positivity
    have := (abs_add_le _ _).trans (add_le_add h1 h2)
    linarith
  have hdyn := dynkin_additive hW hb' hY₀' hY' hT (isC12On_aug hTpos hf hχ) hΘC hΘD hΘG ht
  have hχA : ∀ s ∈ Icc 0 T, ∀ ω, χ (∫ r in Icc 0 s, V r (Y r ω)) =
      Real.exp (-d * ∫ r in (0 : ℝ)..s, V r (Y r ω)) := fun s hs ω => by
    rw [← hAeq s hs.1]; exact (hχe _ (hAb s hs ω)).1
  have hχA' : ∀ s ∈ Icc 0 T, ∀ ω, deriv χ (∫ r in Icc 0 s, V r (Y r ω)) =
      -d * Real.exp (-d * ∫ r in (0 : ℝ)..s, V r (Y r ω)) := fun s hs ω => by
    rw [← hAeq s hs.1]; exact (hχe _ (hAb s hs ω)).2
  have hΘ : ∀ s ∈ Icc 0 T, ∫ ω, f s (Y s ω) * χ (∫ r in Icc 0 s, V r (Y r ω)) ∂P =
      ∫ z, pathWeightedDens P G₀ (Ψ s) b σn V W d s z * f s z := fun s hs => by
    rw [← E1 s hs (f s) (hfm s hs) C (hfC s hs)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; rw [hχA s hs ω])
  have hgen : ∀ s ∈ Icc 0 T,
      ∫ ω, genDrift T (fun t (p : PS N × ℝ) => f t p.1 * χ p.2) (fun s p => (b s p.1, V s p.1))
        (fun k => (σn k, (0 : ℝ))) s (Y s ω, ∫ r in Icc 0 s, V r (Y r ω)) ∂P =
      ∫ z, pathWeightedDens P G₀ (Ψ s) b σn V W d s z *
        (genDrift T f b σn s z - d * V s z * f s z) := fun s hs => by
    have hgc : Continuous fun y => genDrift T f b σn s y :=
      (continuousOn_genDrift hf hbc σn).comp_continuous (continuous_const.prodMk continuous_id)
        fun y => ⟨hs, mem_univ _⟩
    have hgm : Measurable fun y => genDrift T f b σn s y - d * V s y * f s y :=
      hgc.measurable.sub ((measurable_const.mul
        (hVm.comp (measurable_const.prodMk measurable_id))).mul (hfm s hs))
    have hgb : ∀ y, |genDrift T f b σn s y - d * V s y * f s y| ≤ C + |d| * c₀ * C := fun y => by
      refine (abs_sub _ _).trans (add_le_add (hG s hs y) ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hV0 s hs y) (abs_nonneg _)) (hfC s hs y)
        (abs_nonneg _) (by positivity)
    rw [← E1 s hs _ hgm _ hgb]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [genDrift_aug hTpos hf hχ hs, hχA s hs ω, hχA' s hs ω]
    ring
  have h0 : ∫ ω, f 0 (Y₀ ω) * χ 0 ∂P = ∫ z, pathWeightedDens P G₀ (Ψ 0) b σn V W d 0 z * f 0 z := by
    rw [← hΘ 0 ⟨le_rfl, hT⟩]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [hY.init ω]
  have hdyn' := hdyn
  simp only at hdyn'
  rw [setIntegral_congr_fun measurableSet_Icc (fun s hs => hgen s ⟨hs.1, hs.2.trans ht.2⟩)] at hdyn'
  rw [← h0, ← hΘ t ht]
  exact hdyn'

end Forward

end TerminalFieldCoulomb.Hierarchy
