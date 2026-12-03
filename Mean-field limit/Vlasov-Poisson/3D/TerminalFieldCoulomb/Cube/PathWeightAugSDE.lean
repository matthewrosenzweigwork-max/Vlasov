import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxDynkin

/-!
# The augmented strong solution `(Y, ∫₀ᵗ V(s, Y_s) ds)` (`cube_smooth_regularity`, the corresponding source passage)

If `Y` is a global strong solution of `dY = b ds + ∑ₖ σₖ dWᵏ`, then `(Y, A)` with
`A_t = ∫₀ᵗ V(s, Y_s) ds` (`V` jointly continuous) is a global strong solution of the augmented
system with drift `(b s y, V s y)` and noise `(σₖ, 0)` (`isAdditiveSDESolution_aug`).  This is the
augmentation used to handle the scalar potential of the corresponding source passage through Dynkin's formula.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

section Progressive


theorem measurable_setIntegral_progressive {Ω' : Type*} {m : MeasurableSpace Ω'} {t : ℝ}
    {G : Set.Iic t × Ω' → ℝ}
    (hG : Measurable[Subtype.instMeasurableSpace.prod m] G) :
    Measurable[m] fun ω => ∫ s in Ioc (0 : ℝ) t, G (⟨min s t, min_le_right s t⟩, ω) := by
  have hmap : Measurable[m.prod (inferInstance : MeasurableSpace ℝ),
      Subtype.instMeasurableSpace.prod m]
      fun q : Ω' × ℝ => ((⟨min q.2 t, min_le_right q.2 t⟩ : Set.Iic t), q.1) := by
    refine Measurable.prodMk ?_ measurable_fst
    exact (measurable_snd.min measurable_const).subtype_mk
  have hf : StronglyMeasurable[m.prod (inferInstance : MeasurableSpace ℝ)]
      fun q : Ω' × ℝ => G (⟨min q.2 t, min_le_right q.2 t⟩, q.1) :=
    (hG.comp hmap).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable

end Progressive

section AugSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

/-- **The augmented strong solution.** -/
theorem isAdditiveSDESolution_aug {b : ℝ → E → E} {σ : ι → E} {Y₀ : Ω → E}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → E}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ (fun _ => ⊤) Y)
    {V : ℝ → E → ℝ} (hVc : Continuous (uncurry V)) :
    HRS.IsAdditiveSDESolution P ℱ W (fun s (p : E × ℝ) => (b s p.1, V s p.1))
      (fun k => (σ k, (0 : ℝ))) (fun ω => (Y₀ ω, (0 : ℝ))) (fun _ => ⊤)
      (fun t ω => (Y t ω, ∫ s in Icc 0 t, V s (Y s ω))) := by
  have hYc : ∀ ω t, 0 ≤ t → ContinuousOn (fun s => Y s ω) (Icc 0 t) := fun ω t ht =>
    hY.cont ω t ht (WithTop.coe_lt_top t)
  have hVY : ∀ ω t, 0 ≤ t → ContinuousOn (fun s => V s (Y s ω)) (Icc 0 t) := fun ω t ht =>
    hVc.comp_continuousOn (continuousOn_id.prodMk (hYc ω t ht))
  have hVint : ∀ ω t, 0 ≤ t → IntegrableOn (fun s => V s (Y s ω)) (Icc 0 t) := fun ω t ht =>
    (hVY ω t ht).integrableOn_Icc
  -- adaptedness of the action
  have hA : ∀ t, Measurable[ℱ t] fun ω => ∫ s in Icc 0 t, V s (Y s ω) := by
    intro t
    by_cases ht : 0 ≤ t
    · set Yt : ℝ → Ω → E := fun s ω => Y (max s 0) ω with hYt
      have hYtc : ∀ ω, Continuous fun s => Yt s ω := fun ω =>
        continuous_comp_max_zero (hYc ω)
      have hYtm : ∀ s, Measurable[ℱ s] (Yt s) := by
        intro s
        by_cases hs : 0 ≤ s
        · simp only [hYt, max_eq_left hs]; exact hY.adapted s
        · have : Yt s = Y₀ := by
            funext ω; simp only [hYt, max_eq_right (le_of_not_ge hs)]; exact hY.init ω
          rw [this]; exact hY₀ s
      set G : ℝ → Ω → ℝ := fun s ω => V (max s 0) (Yt s ω) with hG
      have hGc : ∀ ω, Continuous fun s => G s ω := fun ω =>
        hVc.comp ((continuous_id.max continuous_const).prodMk (hYtc ω))
      have hGm : ∀ s, Measurable[ℱ s] (G s) := fun s =>
        (hVc.comp (continuous_const.prodMk continuous_id)).measurable.comp (hYtm s)
      have hprog : IsProgressive ℱ G :=
        (StronglyAdapted.isStronglyProgressive_of_continuous
          (fun s => (hGm s).stronglyMeasurable) hGc).isProgressive
      have := measurable_setIntegral_progressive (m := ℱ t) (hprog t)
      have heq : (fun ω => ∫ s in Icc 0 t, V s (Y s ω)) =
          fun ω => ∫ s in Ioc (0 : ℝ) t, G (⟨min s t, min_le_right s t⟩ : Set.Iic t).1 ω := by
        funext ω
        rw [integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        simp only [hG, hYt, min_eq_left hs.2, max_eq_left hs.1.le]
      rw [heq]
      exact this
    · rw [show Icc 0 t = ∅ from Icc_eq_empty ht]
      simp only [Measure.restrict_empty, integral_zero_measure]
      exact measurable_const
  have hAc : ∀ ω t, 0 ≤ t → ContinuousOn (fun s => ∫ r in Icc 0 s, V r (Y r ω)) (Icc 0 t) := by
    intro ω t ht
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := 0) (μ := volume)
      (b := t) (f := fun r => V r (Y r ω)) (by rw [uIcc_of_le ht]; exact hVint ω t ht)
    rw [uIcc_of_le ht] at h1
    refine h1.congr fun s hs => ?_
    show _ = ∫ r in (0 : ℝ)..s, V r (Y r ω)
    rw [intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]
  refine ⟨fun t => (hY.adapted t).prodMk (hA t), fun ω => ?_, fun ω t ht _ => ?_, ?_⟩
  · simp [hY.init ω]
  · exact (hYc ω t ht).prodMk (hAc ω t ht)
  · filter_upwards [hY.eq] with ω hω t ht _
    obtain ⟨hi, he⟩ := hω t ht (WithTop.coe_lt_top t)
    have hpair : IntegrableOn (fun s => (b s (Y s ω), V s (Y s ω))) (Icc 0 t) := hi.prodMk (hVint ω t ht)
    refine ⟨hpair, ?_⟩
    simp only [integral_pair hi (hVint ω t ht)]
    have hsum : ∑ k, HRS.ofNNRealTime W t ω k • ((σ k, (0 : ℝ)) : E × ℝ) =
        (∑ k, HRS.ofNNRealTime W t ω k • σ k, 0) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [hsum]
    ext
    · simp [he]
    · simp

end AugSolution

end TerminalFieldCoulomb.Hierarchy
