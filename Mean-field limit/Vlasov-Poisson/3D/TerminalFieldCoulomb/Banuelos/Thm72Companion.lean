import Mathlib
import TerminalFieldCoulomb.Banuelos.Thm72Class

open MeasureTheory Set Metric Convolution ContinuousLinearMap FourierTransform
open scoped ENNReal

/-!
# Bañuelos Thm 7.2, companion form: the `L^p` operator `T_K`

the unique bounded linear operator on `L^p` (`p ≥ 2`) that agrees with
`f ↦ K ⋆ f` on `L¹ ∩ L^p`, with `‖T_K‖ ≤ C (p-1)`.  Built from the class bound
(`strong_class_ge_two`) by density of `L¹ ∩ L^p` (`C_c^∞`) and `ContinuousLinearMap.extend`.
-/

namespace TerminalFieldCoulomb.Banuelos

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

instance fact_one_le_ofReal_of_two_le (p : ℝ) [hp : Fact (2 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hp.out])⟩

theorem lintegral_enorm_ne_top_of_memLp_one {f : 𝔼 → ℝ} (hf : MemLp f 1 volume) :
    ∫⁻ t, ‖f t‖ₑ ≠ ∞ := (memLp_one_iff_integrable.1 hf).hasFiniteIntegral.ne

/-- Additivity of the convolution on `L¹` (a.e.). -/
theorem conv_add_ae {K f g : 𝔼 → ℝ} (hK : AEStronglyMeasurable K volume)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) (hf : MemLp f 1 volume) (hg : MemLp g 1 volume) :
    (K ⋆[mul ℝ ℝ] fun y => f y + g y) =ᵐ[volume] fun x => (K ⋆[mul ℝ ℝ] f) x + (K ⋆[mul ℝ ℝ] g) x := by
  filter_upwards [ae_integrable_kernel_mul_euclid hK hK2 hf.aestronglyMeasurable
      (lintegral_enorm_ne_top_of_memLp_one hf),
    ae_integrable_kernel_mul_euclid hK hK2 hg.aestronglyMeasurable
      (lintegral_enorm_ne_top_of_memLp_one hg)] with x hx1 hx2
  simp only [conv_eq_integral_euclid, mul_add]
  exact integral_add hx1 hx2

theorem conv_smul (K f : 𝔼 → ℝ) (c : ℝ) :
    (K ⋆[mul ℝ ℝ] fun y => c * f y) = fun x => c * (K ⋆[mul ℝ ℝ] f) x := by
  funext x
  simp only [conv_eq_integral_euclid]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  ring

/-- `L¹ ∩ L^p` (as a submodule of `L^p`). -/
def classSub (n : ℕ) (P : ℝ≥0∞) [Fact (1 ≤ P)] : Submodule ℝ (Lp ℝ P (volume : Measure (EuclideanSpace ℝ (Fin n)))) where
  carrier := {f | MemLp (⇑f) 1 volume}
  add_mem' := by
    intro f g hf hg
    exact (hf.add hg).ae_eq (Lp.coeFn_add f g).symm
  zero_mem' := by
    simp only [mem_setOf_eq]
    exact (MemLp.zero).ae_eq (Lp.coeFn_zero _ _ _).symm
  smul_mem' := by
    intro c f hf
    exact (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

/-- `L¹ ∩ L^p` is dense in `L^p` (`1 ≤ p < ∞`): `C_c^∞` approximation. -/
theorem dense_classSub (n : ℕ) (P : ℝ≥0∞) [Fact (1 ≤ P)] (hP : P ≠ ⊤) :
    Dense (classSub n P : Set (Lp ℝ P (volume : Measure (EuclideanSpace ℝ (Fin n))))) := by
  rw [Metric.dense_iff]
  intro f r hr
  have hP1 : 1 ≤ P := Fact.out
  obtain ⟨g, hgc, hgd, hgn⟩ := MemLp.exist_eLpNorm_sub_le hP hP1 (Lp.memLp f) (ε := r / 2) (by positivity)
  have hgm : MemLp g P volume := hgd.continuous.memLp_of_hasCompactSupport hgc
  have hg1 : MemLp g 1 volume := hgd.continuous.memLp_of_hasCompactSupport hgc
  refine ⟨hgm.toLp g, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, norm_sub_rev]
    have hsub : MemLp (⇑f - g) P volume := (Lp.memLp f).sub hgm
    have e : ⇑(f - hgm.toLp g) =ᵐ[volume] ⇑f - g := by
      filter_upwards [Lp.coeFn_sub f (hgm.toLp g), hgm.coeFn_toLp] with x h1 h2
      rw [h1]; simp [h2]
    rw [Lp.norm_def, eLpNorm_congr_ae e]
    calc (eLpNorm (⇑f - g) P volume).toReal ≤ (ENNReal.ofReal (r / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hgn
      _ = r / 2 := ENNReal.toReal_ofReal (by positivity)
      _ < r := by linarith
  · show MemLp (⇑(hgm.toLp g)) 1 volume
    exact hg1.ae_eq hgm.coeFn_toLp.symm

/-- **Extension of the class operator to `L^p`.**  If `‖K ⋆ f‖_P ≤ c ‖f‖_P` on `L¹ ∩ L^P`, there is a
unique bounded linear operator `T` on `L^P` agreeing a.e. with `K ⋆ f` on `L¹ ∩ L^P`, and `‖T‖ ≤ c`. -/
theorem exists_unique_extension {K : 𝔼 → ℝ} (hK : AEStronglyMeasurable K volume)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) {P : ℝ≥0∞} [Fact (1 ≤ P)] (hP : P ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ f : 𝔼 → ℝ, MemLp f 1 volume → MemLp f P volume →
      eLpNorm (K ⋆[mul ℝ ℝ] f) P volume ≤ ENNReal.ofReal c * eLpNorm f P volume) :
    ∃ T : Lp ℝ P (volume : Measure 𝔼) →L[ℝ] Lp ℝ P (volume : Measure 𝔼),
      (∀ f : Lp ℝ P (volume : Measure 𝔼), MemLp (⇑f) 1 volume → ⇑(T f) =ᵐ[volume] K ⋆[mul ℝ ℝ] ⇑f) ∧
      ‖T‖ ≤ c ∧
      ∀ T' : Lp ℝ P (volume : Measure 𝔼) →L[ℝ] Lp ℝ P (volume : Measure 𝔼),
        (∀ f : Lp ℝ P (volume : Measure 𝔼), MemLp (⇑f) 1 volume → ⇑(T' f) =ᵐ[volume] K ⋆[mul ℝ ℝ] ⇑f) →
        T' = T := by
  have hf1 : ∀ f : classSub n P, MemLp (⇑(f : Lp ℝ P (volume : Measure 𝔼))) 1 volume := fun f => f.2
  have hmem : ∀ f : classSub n P, MemLp (K ⋆[mul ℝ ℝ] ⇑(f : Lp ℝ P (volume : Measure 𝔼))) P volume := by
    intro f
    rw [memLp_iff]
    refine lt_of_le_of_lt (hbd _ (hf1 f) (Lp.memLp _)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (Lp.memLp _).eLpNorm_lt_top
  let T0 : classSub n P →ₗ[ℝ] Lp ℝ P (volume : Measure 𝔼) :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        have hfg : (⇑((f + g : classSub n P) : Lp ℝ P (volume : Measure 𝔼))) =ᵐ[volume]
            (fun y => (⇑(f : Lp ℝ P (volume : Measure 𝔼))) y + (⇑(g : Lp ℝ P (volume : Measure 𝔼))) y) :=
          (Lp.coeFn_add (f : Lp ℝ P (volume : Measure 𝔼)) g).mono fun x hx => by simpa using hx
        have hc' : (K ⋆[mul ℝ ℝ] ⇑((f + g : classSub n P) : Lp ℝ P (volume : Measure 𝔼))) =
            K ⋆[mul ℝ ℝ] fun y => (⇑(f : Lp ℝ P (volume : Measure 𝔼))) y + (⇑(g : Lp ℝ P (volume : Measure 𝔼))) y :=
          conv_congr_ae hfg
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, conv_add_ae hK hK2 (hf1 f) (hf1 g)] with x h1 h2 h3 h4 h5
        rw [h1, hc', h2, Pi.add_apply, h3, h4]
        exact h5
      map_smul' := by
        intro a f
        apply Lp.ext
        have hfg : (⇑((a • f : classSub n P) : Lp ℝ P (volume : Measure 𝔼))) =ᵐ[volume]
            (fun y => a * (⇑(f : Lp ℝ P (volume : Measure 𝔼))) y) :=
          (Lp.coeFn_smul a (f : Lp ℝ P (volume : Measure 𝔼))).mono fun x hx => by simpa using hx
        have hc' : (K ⋆[mul ℝ ℝ] ⇑((a • f : classSub n P) : Lp ℝ P (volume : Measure 𝔼))) =
            K ⋆[mul ℝ ℝ] fun y => a * (⇑(f : Lp ℝ P (volume : Measure 𝔼))) y := conv_congr_ae hfg
        filter_upwards [(hmem (a • f)).coeFn_toLp, Lp.coeFn_smul a ((hmem f).toLp _),
          (hmem f).coeFn_toLp] with x h1 h2 h3
        rw [h1, hc', conv_smul, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul] }
  have hT0 : ∀ f : classSub n P, ‖T0 f‖ ≤ c * ‖f‖ := by
    intro f
    show ‖(hmem f).toLp _‖ ≤ c * ‖f‖
    rw [Lp.norm_toLp]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (f : Lp ℝ P (volume : Measure 𝔼))).eLpNorm_ne_top)
      (hbd _ (hf1 f) (Lp.memLp _))
    refine this.trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
    rfl
  let T1 : classSub n P →L[ℝ] Lp ℝ P (volume : Measure 𝔼) := T0.mkContinuous c hT0
  let e : classSub n P →L[ℝ] Lp ℝ P (volume : Measure 𝔼) := (classSub n P).subtypeL
  have hdense : DenseRange e := by
    have := dense_classSub n P hP
    simpa [e, DenseRange, Submodule.subtypeL] using this
  have hind : IsUniformInducing e := (Submodule.subtypeₗᵢ (classSub n P)).isometry.isUniformInducing
  refine ⟨T1.extend e, ?_, ?_, ?_⟩
  · intro f hf
    have := ContinuousLinearMap.extend_eq T1 hdense hind (⟨f, hf⟩ : classSub n P)
    have e1 : (T1.extend e) f = T0 ⟨f, hf⟩ := this
    rw [e1]
    exact (hmem ⟨f, hf⟩).coeFn_toLp
  · refine (ContinuousLinearMap.opNorm_extend_le T1 (N := 1) hdense (fun x => ?_)).trans ?_
    · simp [e]
    · simpa using LinearMap.mkContinuous_norm_le T0 hc hT0
  · intro T' hT'
    refine (ContinuousLinearMap.extend_unique T1 hdense hind T' ?_).symm
    ext f
    filter_upwards [hT' f (hf1 f), (hmem f).coeFn_toLp] with x h1 h2
    exact h1.trans h2.symm

/-- **Bañuelos Thm 7.2 (companion form).**  For every `B` there is `C` (depending only on `n`, `B`)
such that for every admissible kernel `K` and `p ≥ 2` there is a unique bounded linear operator
`T_K` on `L^p` agreeing a.e. with `K ⋆ ·` on `L¹ ∩ L^p`, and `‖T_K‖ ≤ C (p-1)`. -/
theorem banuelos_thm_7_2_companion (n : ℕ) (hn : 0 < n) (B : ℝ) :
    ∃ C : ℝ, ∀ K : EuclideanSpace ℝ (Fin n) → ℝ, ∀ hK : MemLp K 2 volume,
      (∀ᵐ ξ, ‖(⇑(𝓕 (hK.ofReal.toLp (fun x => (K x : ℂ)) :
          Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 volume) :
          Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 volume)) ξ‖ ≤ B) →
      (∀ X, X ≠ 0 → DifferentiableAt ℝ K X) →
      (∀ X, X ≠ 0 → ‖gradient K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹) →
      ∀ (p : ℝ) [Fact (2 ≤ p)],
        ∃ T : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
            Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))),
          (∀ f : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))),
            MemLp (⇑f) 1 volume → ⇑(T f) =ᵐ[volume] K ⋆[mul ℝ ℝ] ⇑f) ∧
          ‖T‖ ≤ C * (p - 1) ∧
          ∀ T' : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
              Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))),
            (∀ f : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))),
              MemLp (⇑f) 1 volume → ⇑(T' f) =ᵐ[volume] K ⋆[mul ℝ ℝ] ⇑f) → T' = T := by
  refine ⟨cFin n B B, fun K hK hF hdiff hgrad p hp => ?_⟩
  have hp2 : 2 ≤ p := hp.out
  have hB : 0 ≤ B := nonneg_of_ae_fourier_bound hF
  have hgrad' : ∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹ :=
    (fderiv_bound_iff_gradient_bound K _).2 hgrad
  have hker : CZKernel n K B B :=
    { meas := measurable_of_differentiableAt_off_zero hdiff
      l2 := lintegral_enorm_sq_ne_top_of_memLp hK
      hA := hB
      hB := hB
      hL2 := hL2_of_fourier_bound hK Filter.EventuallyEq.rfl hF
      diff := hdiff
      grad := hgrad' }
  have hc : 0 ≤ cFin n B B * (p - 1) := by
    have hX : 0 ≤ (2 * cLt n B B (3 / 2)) ^ 3 := by
      have := cLt_nonneg n hB hB (q := 3 / 2) (by norm_num) (by norm_num)
      positivity
    have hW : 0 ≤ weakConst n B B := weakConst_nonneg n hB
    have hF1 : 0 ≤ cFin n B B := by unfold cFin; nlinarith [sq_nonneg B]
    exact mul_nonneg hF1 (by linarith)
  exact exists_unique_extension hker.meas.aestronglyMeasurable hker.l2 ENNReal.ofReal_ne_top hc
    (fun f hf1 hfp => strong_class_ge_two hn hker hp2 hf1.aestronglyMeasurable hf1 hfp)

end TerminalFieldCoulomb.Banuelos
