import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedTimeCont
import TerminalFieldCoulomb.Hierarchy.LipWeak
import TerminalFieldCoulomb.Hierarchy.FluxForm

/-!
# Time continuity of `H_k, DH_k` from an abstract weak continuity (weighted-density variant of
`markedMarginal_continuousOn_time`) and weak continuity for the path-weighted marked marginals
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Hierarchy

/-- **Joint continuity of `H` and `DH` from weak time continuity and uniform `C²` bounds**
(`markedMarginal_continuousOn_time` with the weak continuity step abstracted). -/
theorem continuousOn_time_of_weak (k : ℕ) {T c₁ c₂ : ℝ} {H : ℝ → (Fin k → Phase1) → ℝ}
    (hweakH : ∀ {φ : (Fin k → Phase1) → ℝ}, Continuous φ → HasCompactSupport φ →
      ContinuousOn (fun s => ∫ Zk, φ Zk * H s Zk) (Icc 0 T))
    (hH2 : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (H s))
    (h1 : ∀ s ∈ Icc (0 : ℝ) T, ∀ Zk, ‖fderiv ℝ (H s) Zk‖ ≤ c₁)
    (h2 : ∀ s ∈ Icc (0 : ℝ) T, ∀ Zk, ‖fderiv ℝ (fderiv ℝ (H s)) Zk‖ ≤ c₂) :
    ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have := isAddHaar_volume_markCarrier k
  have hlip : ∀ s ∈ Icc (0 : ℝ) T, ∀ z z', |H s z - H s z'| ≤ c₁ * ‖z - z'‖ := by
    intro s hs z z'
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := H s) (s := univ) (C := c₁)
      (fun x _ => ((hH2 s hs).differentiable (by norm_num)) x) (fun x _ => h1 s hs x) convex_univ
      (mem_univ z') (mem_univ z)
    rw [Real.norm_eq_abs] at this
    exact this
  have hA : ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ) :=
    continuousOn_uncurry_of_lipschitz_weak (volume : Measure (Fin k → Phase1)) hlip
      (fun ψ hψ hψs => hweakH hψ.continuous hψs)
  refine ⟨hA, ?_⟩
  rw [continuousOn_clm_apply]
  intro u
  have hlip2 : ∀ s ∈ Icc (0 : ℝ) T, ∀ z z',
      |fderiv ℝ (H s) z u - fderiv ℝ (H s) z' u| ≤ (c₂ * ‖u‖) * ‖z - z'‖ := by
    intro s hs z z'
    have hd : Differentiable ℝ (fderiv ℝ (H s)) :=
      ((hH2 s hs).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (H s)) (s := univ) (C := c₂)
      (fun x _ => hd x) (fun x _ => h2 s hs x) convex_univ (mem_univ z') (mem_univ z)
    calc |fderiv ℝ (H s) z u - fderiv ℝ (H s) z' u|
        = ‖(fderiv ℝ (H s) z - fderiv ℝ (H s) z') u‖ := by
          rw [← Real.norm_eq_abs]; simp
      _ ≤ ‖fderiv ℝ (H s) z - fderiv ℝ (H s) z'‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c₂ * ‖z - z'‖) * ‖u‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = (c₂ * ‖u‖) * ‖z - z'‖ := by ring
  have hweak2 : ∀ ψ : (Fin k → Phase1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ContinuousOn (fun s => ∫ z, ψ z * fderiv ℝ (H s) z u) (Icc 0 T) := by
    intro ψ hψ hψs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have hDψ : Continuous fun z => fderiv ℝ ψ z u :=
      ((hψ1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    have hDψs : HasCompactSupport fun z => fderiv ℝ ψ z u :=
      (hψs.fderiv ℝ).comp_left (g := fun L : (Fin k → Phase1) →L[ℝ] ℝ => L u) (by simp)
    have hcon := (hweakH hDψ hDψs).neg
    refine hcon.congr fun s hs => ?_
    have hHc : Continuous (H s) := (hH2 s hs).continuous
    have hHd : Continuous (fun z => fderiv ℝ (H s) z u) :=
      (((hH2 s hs).continuous_fderiv (by norm_num)).clm_apply continuous_const)
    have hI1 : Integrable (fun z => fderiv ℝ ψ z u * H s z) volume :=
      (hDψ.mul hHc).integrable_of_hasCompactSupport hDψs.mul_right
    have hI2 : Integrable (fun z => ψ z * fderiv ℝ (H s) z u) volume :=
      (hψ.continuous.mul hHd).integrable_of_hasCompactSupport hψs.mul_right
    have hI3 : Integrable (fun z => ψ z * H s z) volume :=
      (hψ.continuous.mul hHc).integrable_of_hasCompactSupport hψs.mul_right
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ) (g := H s)
      (v := u) hI1 hI2 hI3 (fun x _ => (hψ1.differentiable (by norm_num)) x)
      (fun x _ => ((hH2 s hs).differentiable (by norm_num)) x)
    rw [this]; rfl
  exact continuousOn_uncurry_of_lipschitz_weak (g := fun s z => fderiv ℝ (H s) z u)
    (volume : Measure (Fin k → Phase1)) hlip2 hweak2


section Weak

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {k m : ℕ}

/-- The action integral along a path with continuous trace on `[0,T]` is continuous in the
upper limit on `[0,T]`. -/
theorem continuousOn_pathIntegral {N : ℕ} {T c₀ : ℝ} (hT : 0 ≤ T) {V : ℝ → PS N → ℝ}
    (hVm : Measurable (uncurry V)) (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀) {y : ℝ → PS N}
    (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (fun s => ∫ σ in (0 : ℝ)..s, V σ (y σ)) (Icc 0 T) := by
  have hm : AEMeasurable (fun σ => V σ (y σ)) (volume.restrict (Icc 0 T)) :=
    hVm.comp_aemeasurable (aemeasurable_id.prodMk (hy.aemeasurable measurableSet_Icc))
  have hint : IntegrableOn (fun σ => V σ (y σ)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    refine Integrable.of_bound hm.aestronglyMeasurable c₀ ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun σ hσ => ?_)
    simpa [Real.norm_eq_abs] using hV0 σ hσ _
  have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) hint
  rwa [uIcc_of_le hT] at this

/-- Bound on the action integral. -/
theorem abs_pathIntegral_le {N : ℕ} {T c₀ : ℝ} {V : ℝ → PS N → ℝ}
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀) (y : ℝ → PS N) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |∫ σ in (0 : ℝ)..s, V σ (y σ)| ≤ c₀ * T := by
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hV0 0 ⟨le_rfl, hs.1.trans hs.2⟩ (y 0))
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := fun σ => V σ (y σ)) (C := c₀) (fun σ hσ => by
      rw [Set.uIoc_of_le hs.1] at hσ
      simpa [Real.norm_eq_abs] using hV0 σ ⟨hσ.1.le, hσ.2.trans hs.2⟩ _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at this
  exact this.trans (mul_le_mul_of_nonneg_left hs.2 hc₀)

/-- Measurability in `ω` of the action integral along a process continuous in time on `[0,T]`. -/
theorem measurable_pathIntegral_omega {T : ℝ} {N : ℕ} {V : ℝ → PS N → ℝ}
    (hVm : Measurable (uncurry V)) {Y : ℝ → Ω → PS N} (hYm : ∀ s, 0 ≤ s → Measurable (Y s))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T)) (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Measurable fun ω => ∫ σ in (0 : ℝ)..s, V σ (Y σ ω) := by
  set Y' : ℝ → Ω → PS N := fun σ ω => Y (Hierarchy.tclamp T σ) ω with hY'
  have hY'c : ∀ ω, Continuous fun σ => Y' σ ω := fun ω =>
    (hYc ω).comp_continuous (Hierarchy.continuous_tclamp T) fun σ => Hierarchy.tclamp_mem hT σ
  have hY'm : ∀ σ, Measurable (Y' σ) := fun σ =>
    hYm _ (Hierarchy.tclamp_mem hT σ).1
  have hY'j : Measurable (uncurry Y') := measurable_uncurry_of_continuous_of_measurable hY'c hY'm
  have hF : Measurable fun p : Ω × ℝ => V p.2 (Y' p.2 p.1) :=
    hVm.comp (measurable_snd.prodMk (hY'j.comp (measurable_snd.prodMk measurable_fst)))
  have hint := hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) s))
  have hfun : (fun ω => ∫ σ in (0 : ℝ)..s, V σ (Y σ ω)) =
      fun x => ∫ y in Ioc (0 : ℝ) s, V (x, y).2 (Y' (x, y).2 (x, y).1) := by
    funext ω
    rw [intervalIntegral.integral_of_le hs.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    simp only [hY', Hierarchy.tclamp_eq ⟨hσ.1.le, hσ.2.trans hs.2⟩]
  rw [hfun]
  exact hint.measurable

set_option maxHeartbeats 1600000 in
/-- **Weak time continuity of the path-weighted marked marginals.** -/
theorem continuousOn_integral_mul_markedMarginal_weighted [IsProbabilityMeasure P] {T B c₀ d : ℝ}
    {Y : ℝ → Ω → PS (k + m)} (hYm : ∀ s, 0 ≤ s → Measurable (Y s))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T))
    {V : ℝ → PS (k + m) → ℝ} (hVm : Measurable (uncurry V))
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀)
    {G : ℝ → PS (k + m) → ℝ} (hGm : ∀ s ∈ Icc 0 T, Measurable (G s))
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hdens : ∀ s ∈ Icc 0 T, ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) * Real.exp (-d * ∫ σ in (0 : ℝ)..s, V σ (Y σ ω)) ∂P =
        ∫ z, G s z * h z)
    {w : ℝ → Phase1 → ℝ} (hwm : ∀ s, Measurable (w s)) (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hwc : ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ)) (hT : 0 ≤ T)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Continuous φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    ContinuousOn (fun s => ∫ Zk, φ Zk * markedMarginal k m (G s) (w s) Zk) (Icc 0 T) := by
  set hf : ℝ → PS (k + m) → ℝ := fun s z =>
    φ (markSplit k m z).1 * ∏ j, w s ((markSplit k m z).2 j) with hhf
  have hfm : ∀ s, Measurable (hf s) := fun s =>
    (hφ.measurable.comp ((markSplit k m).measurable.fst)).mul
      ((measurable_prod_mark (hwm s)).comp (markSplit k m).measurable.snd)
  set Fw : ℝ → Ω → ℝ := fun s ω =>
    hf s (Y s ω) * Real.exp (-d * ∫ σ in (0 : ℝ)..s, V σ (Y σ ω)) with hFw
  have hbf : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, |hf s z| ≤ c * B ^ m := fun s hs z => by
    simp only [hhf, abs_mul]
    exact mul_le_mul (hφc _) (abs_prod_mark_le (hwB s hs) _) (abs_nonneg _)
      ((abs_nonneg _).trans (hφc 0))
  have hid : ∀ s ∈ Icc (0 : ℝ) T, ∫ Zk, φ Zk * markedMarginal k m (G s) (w s) Zk =
      ∫ ω, Fw s ω ∂P := by
    intro s hs
    rw [integral_mul_markedMarginal k m (hGm s hs) (hGi s hs) (hwm s) (hwB s hs) hφ.measurable
      hφc, ← hdens s hs (hf s) (hfm s) ⟨c * B ^ m, hbf s hs⟩]
  refine ContinuousOn.congr ?_ hid
  have hCw : 0 ≤ Real.exp (|d| * (c₀ * T)) := (Real.exp_pos _).le
  refine continuousOn_of_dominated (bound := fun _ => c * B ^ m * Real.exp (|d| * (c₀ * T)))
    (fun s hs => ?_) (fun s hs => ?_) (integrable_const _) (Eventually.of_forall fun ω => ?_)
  · exact (((hfm s).comp (hYm s hs.1)).mul (Real.measurable_exp.comp (measurable_const.mul
      (measurable_pathIntegral_omega hVm hYm hYc hT hs)))).aestronglyMeasurable
  · refine Eventually.of_forall fun ω => ?_
    simp only [hFw, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hbf s hs _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hbf s hs 0))
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_pathIntegral_le hV0 _ hs) (abs_nonneg _)
  · have hmk : Continuous fun z : PS (k + m) => markSplit k m z := (markSplitL k m).continuous
    have hY := hYc ω
    have h1 : ContinuousOn (fun s => (markSplit k m (Y s ω)).1) (Icc 0 T) :=
      (continuous_fst.comp hmk).comp_continuousOn hY
    have h2 : ContinuousOn (fun s => (markSplit k m (Y s ω)).2) (Icc 0 T) :=
      (continuous_snd.comp hmk).comp_continuousOn hY
    have h3 : ∀ j : Fin m, ContinuousOn (fun s => w s ((markSplit k m (Y s ω)).2 j)) (Icc 0 T) :=
      fun j => by
        have : ContinuousOn (fun s => (s, (markSplit k m (Y s ω)).2 j)) (Icc 0 T) :=
          continuousOn_id.prodMk ((continuous_apply j).comp_continuousOn h2)
        exact hwc.comp this (fun s hs => ⟨hs, mem_univ _⟩)
    have h4 := continuousOn_pathIntegral hT hVm hV0 hY
    simp only [hFw, hhf]
    exact ((hφ.comp_continuousOn h1).mul (continuousOn_finsetProd _ fun j _ => h3 j)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h4))

end Weak

end TerminalFieldCoulomb.Cube
