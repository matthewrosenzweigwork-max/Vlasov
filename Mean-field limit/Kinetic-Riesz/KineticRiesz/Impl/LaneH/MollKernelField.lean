module

public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneH.MollKernelPhase
public import KineticRiesz.Impl.LaneH.MollKernelFubini

/-!
# lem:local, node N3d-b, N3d-c4, N3d-c5: the regularised field (author H)

Interface Workers/H/shared/N3d_interface.lean.txt (v3), statements copied byte-for-byte.
Source l.9613-9633: the regularised dynamics is driven by `-∇(g_s ⋆ χ_ε) ⋆ ρ`, which is the frozen field
of the mollified density, `F[χ_ε ⋆ f] = χ_ε ⋆ F[f]`.

* `gradient_sint`: `∇ (∫ h(z) u(· - P z) dz) = ∫ h(z) ∇u(· - P z) dz`;
* `spatialDensity_mollPhase_eq_sint`: for merely integrable `h`, `ρ[mollPhase χ h] = ∫ h(z) χ(· - z.1) dz`;
* `rieszFieldSmooth_mollPhase` (c4), `continuous_iteratedFDeriv_rieszFieldSmooth_mollPhase` (c5),
  `mollKernel_field` (b).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH.MollKernel

open MeasureTheory Filter Topology Metric
open KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay
  KineticRiesz.Impl.LaneD.FieldPackage

variable {d : ℕ}

/-- `∇` commutes with the shifted integral. -/
theorem gradient_sint {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y] {h : Y → ℝ} (hh : Integrable h)
    (P : Y →L[ℝ] Pos d) {u : Pos d → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ C) :
    gradient (sint h P u) = sint h P (gradient u) := by
  funext z
  show (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (sint h P u) z) =
    sint h P (fun e => (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ u e)) z
  rw [fderiv_sint hh P hu hb]
  exact map_sint (InnerProductSpace.toDual ℝ (Pos d)).symm.toContinuousLinearEquiv h P _ z

/-- A smooth compactly supported function has bounded derivatives. -/
theorem bdd_of_hasCompactSupport {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k χ z‖ ≤ C := fun k => by
  obtain ⟨C, hC⟩ := (decayAllU_of_hasCompactSupport hχ hχc 0).2 k
  exact ⟨C, fun z => by simpa using hC () z⟩

theorem bdd_spatialDensity {f : Phase d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity f) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (spatialDensity f) z‖ ≤ C := by
  have hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ => hC⟩
  have hρ := decayAll_spatialDensity (fun _ : Unit => hf) hdec' 0
  exact ⟨hρ.1 (), fun k => by
    obtain ⟨C, hC⟩ := hρ.2 k
    exact ⟨C, fun z => by simpa using hC () z⟩⟩

/-- **N3d-c4.** The regularised field is the mollified field: `F[χ ⋆ f] = χ ⋆ F[f]`. -/
theorem rieszFieldSmooth_mollPhase {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {f : Phase d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) :
    rieszFieldSmooth s (mollPhase χ f) = conv χ (rieszFieldSmooth s f) := by
  have hd := one_le_d hs
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  set N : ℝ := ((d + 2 : ℕ) : ℝ) with hNdef
  have hN : (d : ℝ) + 1 < N := by simp only [hNdef]; push_cast; linarith
  obtain ⟨A, B, hB, -, hJ⟩ := kernelJ_le hs hN
  have hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ => hC⟩
  have hG := (decayAll_gradient_spatialDensity (fun _ : Unit => hf) hdec' (d + 2)).single ()
  obtain ⟨C, hC⟩ := hG.bound
  have hm : Integrable (fun z : Pos d => B * (‖χ z‖ * ‖(ContinuousLinearMap.id ℝ (Pos d)) z‖)) :=
    ((hχ.continuous.norm.mul continuous_norm).integrable_of_hasCompactSupport
      (hχc.norm.mul_right)).const_mul B
  obtain ⟨hρs, hρb⟩ := bdd_spatialDensity hf hdec
  have hsw := conv_sint_swap hd (measurable_rieszPotential s) hβ hc hg hN hB hJ
    (ContinuousLinearMap.id ℝ (Pos d)) hχi hm hG.continuous hC
  funext x
  rw [rieszFieldSmooth_eq_neg_conv, (spatialDensity_mollPhase hχ hχc hf hdec).1,
    conv_eq_sint χ (spatialDensity f),
    gradient_sint hχi _ hρs hρb, hsw x]
  unfold conv sint rieszFieldSmooth
  simp only [ContinuousLinearMap.id_apply, smul_neg, integral_neg]

/-- **N3d-c5.** TimeCont's joint continuity for the regularised field of a smooth solution. -/
theorem continuous_iteratedFDeriv_rieszFieldSmooth_mollPhase {d : ℕ} {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {a b : ℝ} (hab : a < b) {f : ℝ → Phase d → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C)
    {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (j : ℕ) :
    Continuous (fun p : Set.Icc a b × Pos d =>
      iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase χ (f p.1))) p.2) := by
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  set φ : Set.Icc a b → Phase d → ℝ := fun i => f i
  have hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i) := fun i => contDiff_slice i.2 hf
  have hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C :=
    fun k L => by
      obtain ⟨C, hC⟩ := hdec k L
      exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  have hK := KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth hs hab hf
    hdec j
  obtain ⟨Bj, hBj⟩ := bdd_iteratedFDeriv_rieszFieldSmooth hs hφ hdec' j
  have hcont : Continuous (fun p : Set.Icc a b × Pos d =>
      ∫ y, χ y • iteratedFDeriv ℝ j (rieszFieldSmooth s (f p.1)) (p.2 - y)) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun y => ‖χ y‖ * Bj)
      (fun p => ?_) (fun p => ae_of_all _ fun y => ?_) (hχi.norm.mul_const Bj)
      (ae_of_all _ fun y => ?_)
    · exact (hχ.continuous.smul (hK.comp ((Continuous.prodMk continuous_const
        (continuous_const.sub continuous_id))))).aestronglyMeasurable
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hBj p.1 _) (norm_nonneg _)
    · exact (continuous_const (y := χ y)).smul (hK.comp (continuous_fst.prodMk
        (continuous_snd.sub continuous_const)))
  refine hcont.congr fun p => ?_
  have hfi : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f p.1) z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hdec' k L; exact ⟨C, fun z => hC p.1 z⟩
  rw [rieszFieldSmooth_mollPhase (f := f p.1) hs hχ hχc (hφ p.1) hfi,
    conv_eq_sint χ (rieszFieldSmooth s (f p.1)),
    iteratedFDeriv_sint hχi _ j (contDiff_rieszFieldSmooth hs hφ hdec' p.1)
      (fun k => by obtain ⟨B, hB⟩ := bdd_iteratedFDeriv_rieszFieldSmooth hs hφ hdec' k
                   exact ⟨B, hB p.1⟩)]
  rfl

/-- For merely integrable `h`, the density of `mollPhase χ h` is `∫ h(z) χ(· - z.1) dz`. -/
theorem spatialDensity_mollPhase_eq_sint {χ : Pos d → ℝ} (hχc : Continuous χ) {M : ℝ}
    (hM : ∀ x, ‖χ x‖ ≤ M) {h : Phase d → ℝ} (hh : Integrable h) :
    spatialDensity (mollPhase χ h) = sint h (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) χ := by
  funext w
  set Φ : Phase d → ℝ := fun z => χ (w - z.1) * h z with hΦ
  have hΦi : Integrable Φ ((volume : Measure (Pos d)).prod volume) := by
    refine (hh.norm.const_mul M).mono'
      ((hχc.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
        hh.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    simp only [hΦ, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have h1 := integral_prod_symm Φ hΦi
  unfold spatialDensity mollPhase sint
  simp only [ContinuousLinearMap.coe_fst', smul_eq_mul]
  rw [show (∫ z : Phase d, h z * χ (w - z.1)) = ∫ z : Phase d, Φ z from
    integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)]
  exact h1.symm

/-- **N3d-b.** The field of `regFlow` along a measure-preserving bijection `Ψ` is the regularised field
`rieszFieldSmooth s (mollPhase χ (f₀ ∘ Ψi))` of the pushforward density `f₀ ∘ Ψi`. -/
theorem mollKernel_field {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {f₀ : Phase d → ℝ} (hf₀ : Integrable f₀) {Ψ Ψi : Phase d → Phase d}
    (hΨ : MeasurePreserving Ψ) (hΨi : Measurable Ψi) (hl : Function.LeftInverse Ψi Ψ)
    (hr : Function.RightInverse Ψi Ψ)
    (hmom : s = 0 → Integrable (fun z => f₀ z * ‖(Ψ z).1‖)) (x : Pos d) :
    ∫ z', f₀ z' • mollKernel s χ (x - (Ψ z').1) = rieszFieldSmooth s (mollPhase χ (f₀ ∘ Ψi)) x := by
  have hd := one_le_d hs
  set e : Phase d ≃ᵐ Phase d := ⟨⟨Ψ, Ψi, hl, hr⟩, hΨ.measurable, hΨi⟩ with he
  have hΨe : MeasurePreserving e := hΨ
  set h : Phase d → ℝ := f₀ ∘ Ψi with hhdef
  have hcomp : ∀ z', h (Ψ z') = f₀ z' := fun z' => by simp only [hhdef, Function.comp, hl z']
  have hh : Integrable h := by
    refine (hΨe.integrable_comp_emb e.measurableEmbedding).1 ?_
    exact hf₀.congr (ae_of_all _ fun z' => (hcomp z').symm)
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  set N : ℝ := ((d + 2 : ℕ) : ℝ) with hNdef
  have hN : (d : ℝ) + 1 < N := by simp only [hNdef]; push_cast; linarith
  obtain ⟨A, B, hB, hB0, hJ⟩ := kernelJ_le hs hN
  have hm : Integrable (fun z : Phase d =>
      B * (‖h z‖ * ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) z‖)) := by
    by_cases hs0 : 0 < s
    · simp only [hB0 hs0, zero_mul]
      exact integrable_zero _ _ _
    · have hs00 : s = 0 := by
        rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hs0
        · exact h1
      have hmo : Integrable (fun z : Phase d => h z * ‖z.1‖) := by
        refine (hΨe.integrable_comp_emb e.measurableEmbedding).1 ?_
        exact (hmom hs00).congr (ae_of_all _ fun z' => by
          simp only [Function.comp, he, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hcomp z'])
      refine (hmo.norm.const_mul B).congr (ae_of_all _ fun z => ?_)
      simp only [norm_mul, norm_norm, ContinuousLinearMap.coe_fst']
  have hGd := (decayAll_gradient (decayAllU_of_hasCompactSupport hχ hχc N)).single ()
  obtain ⟨C, hC⟩ := hGd.bound
  have hsw := conv_sint_swap hd (measurable_rieszPotential s) hβ hc hg hN hB hJ
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) hh hm hGd.continuous hC x
  obtain ⟨M, hM⟩ := bdd_of_hasCompactSupport hχ hχc 0
  have hM' : ∀ x, ‖χ x‖ ≤ M := fun x => by simpa using hM x
  have hL : ∫ z', f₀ z' • mollKernel s χ (x - (Ψ z').1) = ∫ z, h z • mollKernel s χ (x - z.1) := by
    rw [← hΨe.integral_comp' (fun z => h z • mollKernel s χ (x - z.1))]
    refine integral_congr_ae (ae_of_all _ fun z' => ?_)
    simp only [he, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hcomp z']
  rw [hL, rieszFieldSmooth_eq_neg_conv,
    spatialDensity_mollPhase_eq_sint hχ.continuous hM' hh,
    gradient_sint hh _ hχ (bdd_of_hasCompactSupport hχ hχc), hsw]
  unfold sint conv mollKernel
  simp only [ContinuousLinearMap.coe_fst', smul_neg, integral_neg]

end KineticRiesz.Impl.LaneH.MollKernel
