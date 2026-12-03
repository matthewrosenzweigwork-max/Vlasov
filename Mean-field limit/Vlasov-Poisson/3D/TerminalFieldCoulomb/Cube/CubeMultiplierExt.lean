import Mathlib
import TerminalFieldCoulomb.Cube.CubeMultiplier

/-!
# `cube_multiplier`: the bounded extension of `(∂_jK^ℓ) * ·` to `L^p`
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Convolution
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

theorem integrable_Kc_mul (w : Space) {u : Space → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) : Integrable (fun y => Kc w y * u y) := by
  have h := locallyIntegrable_coulombForce.integrable_smul_left_of_hasCompactSupport hu hc
  refine (h.norm.const_mul ‖w‖).mono' ((measurable_Kc w).mul hu.measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
  have : |Kc w y| ≤ ‖w‖ * ‖coulombForce y‖ := abs_real_inner_le_norm _ _
  calc |Kc w y| * |u y| ≤ (‖w‖ * ‖coulombForce y‖) * |u y| := by gcongr
    _ = _ := by ring

theorem continuous_fderiv_apply {g : Space → ℝ} (hg : ContDiff ℝ 1 g) (v : Space) :
    Continuous (fun z => fderiv ℝ g z v) :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_fderiv_apply {g : Space → ℝ} (hc : HasCompactSupport g) (v : Space) :
    HasCompactSupport (fun z => fderiv ℝ g z v) :=
  (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L v) (by simp)

theorem dKconv_eq_conv (j ℓ : Fin 3) {g : Space → ℝ} :
    dKconv j ℓ g = Kc (EuclideanSpace.single ℓ 1) ⋆[ContinuousLinearMap.mul ℝ ℝ]
      (fun z => fderiv ℝ g z (EuclideanSpace.single j 1)) := by
  funext x
  rw [convolution_def]
  rfl

theorem continuous_dKconv (j ℓ : Fin 3) {g : Space → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : Continuous (dKconv j ℓ g) := by
  rw [dKconv_eq_conv]
  have hl : LocallyIntegrable (Kc (EuclideanSpace.single ℓ 1)) volume := by
    intro c
    refine ⟨closedBall c 1, closedBall_mem_nhds c one_pos, ?_⟩
    have h := locallyIntegrable_coulombForce.integrableOn_isCompact (isCompact_closedBall c 1)
    refine (h.norm.const_mul ‖(EuclideanSpace.single ℓ (1 : ℝ) : Space)‖).mono'
      (measurable_Kc _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have : |Kc (EuclideanSpace.single ℓ 1) y| ≤ _ := abs_real_inner_le_norm _ _
    simpa using this
  exact (hasCompactSupport_fderiv_apply hc _).continuous_convolution_right _ hl
    (continuous_fderiv_apply hg _)

theorem dKconv_add (j ℓ : Fin 3) {g h : Space → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) :
    dKconv j ℓ (g + h) = dKconv j ℓ g + dKconv j ℓ h := by
  funext x
  simp only [dKconv, Pi.add_apply]
  rw [← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [fderiv_add (hg.differentiable one_ne_zero _) (hh.differentiable one_ne_zero _)]
    simp [mul_add]
  · exact integrable_Kc_mul _ ((continuous_fderiv_apply hg _).comp (continuous_const.sub continuous_id))
      ((hasCompactSupport_fderiv_apply hgc _).comp_homeomorph (Homeomorph.subLeft x))
  · exact integrable_Kc_mul _ ((continuous_fderiv_apply hh _).comp (continuous_const.sub continuous_id))
      ((hasCompactSupport_fderiv_apply hhc _).comp_homeomorph (Homeomorph.subLeft x))

theorem dKconv_smul (j ℓ : Fin 3) (a : ℝ) {g : Space → ℝ} (hg : ContDiff ℝ 1 g) :
    dKconv j ℓ (a • g) = a • dKconv j ℓ g := by
  funext x
  simp only [dKconv, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [fderiv_const_smul (hg.differentiable one_ne_zero _)]
  simp only [smul_apply, smul_eq_mul]
  ring

section Ext

variable (P : ℝ≥0∞) [Fact (1 ≤ P)]

/-- The (dense, for `P < ∞`) subspace of `L^P(ℝ³)` of classes with a `C¹_c` representative. -/
def testSub : Submodule ℝ (Lp ℝ P (volume : Measure Space)) where
  carrier := {f | ∃ g : Space → ℝ, ⇑f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ 1 g}
  add_mem' := by
    rintro f f' ⟨g, hg, hgc, hgd⟩ ⟨g', hg', hgc', hgd'⟩
    refine ⟨g + g', ?_, hgc.add hgc', hgd.add hgd'⟩
    filter_upwards [Lp.coeFn_add f f', hg, hg'] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; rfl
  zero_mem' := ⟨0, Lp.coeFn_zero _ _ _, HasCompactSupport.zero, contDiff_const⟩
  smul_mem' := by
    rintro c f ⟨g, hg, hgc, hgd⟩
    refine ⟨c • g, ?_, hgc.smul_left, contDiff_const.smul hgd⟩
    filter_upwards [Lp.coeFn_smul c f, hg] with x h1 h2
    rw [h1, Pi.smul_apply, h2]; rfl

theorem dense_testSub (hP : P ≠ ⊤) : Dense (testSub P : Set (Lp ℝ P (volume : Measure Space))) := by
  refine (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure Space)) (F := ℝ) hP).mono ?_
  rintro f ⟨g, hg, hgc, hgd⟩
  exact ⟨g, hg, hgc, hgd.of_le (by exact_mod_cast le_top)⟩

/-- Generic extension: if `‖(∂_jK^ℓ) * g‖_P ≤ c ‖g‖_P` for `g ∈ C¹_c` (`P < ∞`), there is a unique
bounded linear operator on `L^P` agreeing a.e. with `(∂_jK^ℓ) * g` on `C¹_c`, of norm `≤ c`. -/
theorem exists_unique_extension_dKconv (j ℓ : Fin 3) (hP : P ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm (dKconv j ℓ g) P volume ≤ ENNReal.ofReal c * eLpNorm g P volume) :
    ∃ T : Lp ℝ P (volume : Measure Space) →L[ℝ] Lp ℝ P (volume : Measure Space),
      (∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ hg : MemLp g P volume,
        ⇑(T (hg.toLp g)) =ᵐ[volume] dKconv j ℓ g) ∧ ‖T‖ ≤ c ∧
      ∀ T' : Lp ℝ P (volume : Measure Space) →L[ℝ] Lp ℝ P (volume : Measure Space),
        (∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ hg : MemLp g P volume,
          ⇑(T' (hg.toLp g)) =ᵐ[volume] dKconv j ℓ g) → T' = T := by
  have rep_eq : ∀ {g g' : Space → ℝ}, Continuous g → Continuous g' → g =ᵐ[volume] g' → g = g' :=
    fun hg hg' h => (Continuous.ae_eq_iff_eq volume hg hg').1 h
  let rep : testSub P → (Space → ℝ) := fun f => Classical.choose f.2
  have spec : ∀ f : testSub P, ⇑(f : Lp ℝ P (volume : Measure Space)) =ᵐ[volume] rep f ∧
      HasCompactSupport (rep f) ∧ ContDiff ℝ 1 (rep f) := fun f => Classical.choose_spec f.2
  have hmemrep : ∀ f : testSub P, MemLp (rep f) P volume := fun f =>
    (spec f).2.2.continuous.memLp_of_hasCompactSupport (spec f).2.1
  have hmem : ∀ f : testSub P, MemLp (dKconv j ℓ (rep f)) P volume := by
    intro f
    exact lt_of_le_of_lt (hbd _ (spec f).2.2 (spec f).2.1)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmemrep f).eLpNorm_lt_top)
  have hrep_add : ∀ f f' : testSub P, rep (f + f') = rep f + rep f' := by
    intro f f'
    refine rep_eq (spec _).2.2.continuous ((spec f).2.2.add (spec f').2.2).continuous ?_
    filter_upwards [(spec (f + f')).1, Lp.coeFn_add (f : Lp ℝ P (volume : Measure Space)) f',
      (spec f).1, (spec f').1] with x a b c d
    rw [← a]
    exact b.trans (by rw [Pi.add_apply, c, d]; rfl)
  have hrep_smul : ∀ (a : ℝ) (f : testSub P), rep (a • f) = a • rep f := by
    intro a f
    refine rep_eq (spec _).2.2.continuous (contDiff_const.smul (spec f).2.2).continuous ?_
    filter_upwards [(spec (a • f)).1, Lp.coeFn_smul a (f : Lp ℝ P (volume : Measure Space)),
      (spec f).1] with x h1 h2 h3
    rw [← h1]
    exact h2.trans (by rw [Pi.smul_apply, h3]; rfl)
  let T0 : testSub P →ₗ[ℝ] Lp ℝ P (volume : Measure Space) :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := by
        intro f f'
        apply Lp.ext
        filter_upwards [(hmem (f + f')).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem f').toLp _),
          (hmem f).coeFn_toLp, (hmem f').coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, hrep_add,
          dKconv_add j ℓ (spec f).2.2 (spec f).2.1 (spec f').2.2 (spec f').2.1]
        rfl
      map_smul' := by
        intro a f
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(hmem (a • f)).coeFn_toLp, Lp.coeFn_smul a ((hmem f).toLp _),
          (hmem f).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, hrep_smul, dKconv_smul j ℓ a (spec f).2.2]
        rfl }
  have hT0 : ∀ f : testSub P, ‖T0 f‖ ≤ c * ‖f‖ := by
    intro f
    show ‖(hmem f).toLp _‖ ≤ c * ‖f‖
    rw [Lp.norm_toLp]
    have hn : eLpNorm (rep f) P volume = eLpNorm (f : Lp ℝ P (volume : Measure Space)) P volume :=
      (eLpNorm_congr_ae (spec f).1).symm
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmemrep f).eLpNorm_ne_top)
      (hbd _ (spec f).2.2 (spec f).2.1)
    refine this.trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, hn]
    rfl
  let T1 : testSub P →L[ℝ] Lp ℝ P (volume : Measure Space) := T0.mkContinuous c hT0
  let e : testSub P →L[ℝ] Lp ℝ P (volume : Measure Space) := (testSub P).subtypeL
  have hdense : DenseRange e := by
    have := dense_testSub P hP
    simpa [e, DenseRange, Submodule.subtypeL] using this
  have hind : IsUniformInducing e := (Submodule.subtypeₗᵢ (testSub P)).isometry.isUniformInducing
  have key : ∀ (g : Space → ℝ), ContDiff ℝ 1 g → HasCompactSupport g → ∀ hg : MemLp g P volume,
      ∃ f : testSub P, (f : Lp ℝ P (volume : Measure Space)) = hg.toLp g ∧ rep f = g := by
    intro g hgd hgc hg
    have hmem' : hg.toLp g ∈ testSub P := ⟨g, hg.coeFn_toLp, hgc, hgd⟩
    refine ⟨⟨hg.toLp g, hmem'⟩, rfl, ?_⟩
    exact rep_eq (spec _).2.2.continuous hgd.continuous
      ((spec ⟨hg.toLp g, hmem'⟩).1.symm.trans hg.coeFn_toLp)
  refine ⟨T1.extend e, ?_, ?_, ?_⟩
  · intro g hgd hgc hg
    obtain ⟨f, hf, hr⟩ := key g hgd hgc hg
    rw [← hf]
    have e1 : (T1.extend e) (f : Lp ℝ P (volume : Measure Space)) = T0 f :=
      ContinuousLinearMap.extend_eq T1 hdense hind f
    rw [e1]
    refine (hmem f).coeFn_toLp.trans ?_
    rw [hr]
  · refine (ContinuousLinearMap.opNorm_extend_le T1 (N := 1) hdense (fun x => ?_)).trans ?_
    · simp [e]
    · simpa using LinearMap.mkContinuous_norm_le T0 hc hT0
  · intro T' hT'
    refine (ContinuousLinearMap.extend_unique T1 hdense hind T' ?_).symm
    ext f
    have hfe : (f : Lp ℝ P (volume : Measure Space)) = (hmemrep f).toLp (rep f) :=
      Lp.ext ((spec f).1.trans (hmemrep f).coeFn_toLp.symm)
    have h1 := hT' (rep f) (spec f).2.2 (spec f).2.1 (hmemrep f)
    have h2 : (T'.comp e) f = T' ((hmemrep f).toLp (rep f)) := by
      show T' (f : Lp ℝ P (volume : Measure Space)) = _
      rw [hfe]
    rw [h2]
    exact h1.trans (hmem f).coeFn_toLp.symm

end Ext

/-- **`cube_multiplier` (manuscript the corresponding source passage).**  There is an absolute constant `C ≥ 0` such that for
all `j, ℓ ∈ {0,1,2}` and every `p ≥ 2`:

* (test functions) for every `g ∈ C¹_c(ℝ³)`, `‖(∂_jK^ℓ) * g‖_p ≤ C p ‖g‖_p`, where
  `(∂_jK^ℓ) * g = dKconv j ℓ g` is the distributional convolution, which equals the principal value
  plus the origin term `(4π/3) δ_{jℓ} g(x)` (`dKconv_eq_pv_add_origin`);
* (extension) there is a unique bounded linear operator `T` on `L^p(ℝ³)` agreeing a.e. with
  `(∂_jK^ℓ) * g` on `C¹_c` functions, and `‖T‖ ≤ C p`; this `T` is the meaning of `(∂_jK^ℓ) * g` for
  general `g ∈ L^p`.  (The binder `[Fact (1 ≤ ENNReal.ofReal p)]` only supplies the norm on `L^p`;
  it holds for every `p ≥ 2`.) -/
theorem cube_multiplier : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ℓ : Fin 3, ∀ p : ℝ, 2 ≤ p →
    ∀ [Fact (1 ≤ ENNReal.ofReal p)],
    (∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm (dKconv j ℓ g) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * p) * eLpNorm g (ENNReal.ofReal p) volume) ∧
    ∃ T : Lp ℝ (ENNReal.ofReal p) (volume : Measure Space) →L[ℝ]
        Lp ℝ (ENNReal.ofReal p) (volume : Measure Space),
      (∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
        ∀ hg : MemLp g (ENNReal.ofReal p) volume, ⇑(T (hg.toLp g)) =ᵐ[volume] dKconv j ℓ g) ∧
      ‖T‖ ≤ C * p ∧
      ∀ T' : Lp ℝ (ENNReal.ofReal p) (volume : Measure Space) →L[ℝ]
          Lp ℝ (ENNReal.ofReal p) (volume : Measure Space),
        (∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
          ∀ hg : MemLp g (ENNReal.ofReal p) volume, ⇑(T' (hg.toLp g)) =ᵐ[volume] dKconv j ℓ g) →
        T' = T := by
  obtain ⟨C, hC0, hC⟩ := cube_multiplier_test
  refine ⟨C, hC0, fun j ℓ p hp _ => ⟨fun g hg hc => hC j ℓ p hp g hg hc, ?_⟩⟩
  exact exists_unique_extension_dKconv (ENNReal.ofReal p) j ℓ ENNReal.ofReal_ne_top
    (mul_nonneg hC0 (by linarith)) (fun g hg hc => hC j ℓ p hp g hg hc)

end TerminalFieldCoulomb.Cube



