module

public import KineticRiesz.Impl.LaneE.X5dSuperDerE
public import KineticRiesz.Impl.LaneE.X5dInterp
public import KineticRiesz.Impl.LaneE.X5dLipV
public import KineticRiesz.Impl.LaneE.X5dSuper
public import KineticRiesz.Impl.LaneA.Liouville
public import KineticRiesz.Impl.LaneE.N6Shared

/-!
# th:main approximation chain, X5d.7 (part H): Eulerian core of eq:superder (PRD-51)

Three spatial densities: `ρ` (data `f₀`, flow `Φ`), `ρ''` (data `f₀`, flow `Φ'`) and `ρ'` (data `F₀`,
flow `Φ'`). With `|ρ - ρ''| ≤ G₀ D` (density gap, or `2R` when `D > 1`), `∫ |ρ'' - ρ'| ≤ δ`, unit-scale
Lipschitz constants `ΛA` (for `ρ, ρ''`) and `ΛB` (for `ρ'`), bounds `ρ, ρ' ≤ R` and `‖E - E'‖ ≤ Q`,
the field difference `E - E'` is Lipschitz at unit scale with constant
`(ΛA + ΛB) innerC + (G₀ D + interpConst (δ + δ^{1/(d+1)})) outerC + 8Q/r`.
The pointwise bound `ρ ≤ R` comes from the measure bound by Lane E's staged `N6.le_of_withDensity_le`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Unit-scale Lipschitz functions are continuous. -/
theorem continuous_of_unitLip {f : Pos d → ℝ} {Λ : ℝ}
    (h : ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 → |f x - f x'| ≤ Λ * ‖x - x'‖) : Continuous f := by
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  have hL : 0 < |Λ| + 1 := by positivity
  refine ⟨min 1 (ε / (|Λ| + 1)), lt_min one_pos (by positivity), fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  rw [Real.dist_eq]
  have h1 := h y x (hy.le.trans (min_le_left _ _))
  have h2 : ‖y - x‖ < ε / (|Λ| + 1) := hy.trans_le (min_le_right _ _)
  have h3 : Λ * ‖y - x‖ ≤ (|Λ| + 1) * ‖y - x‖ :=
    mul_le_mul_of_nonneg_right ((le_abs_self Λ).trans (by linarith)) (norm_nonneg _)
  have h4 : (|Λ| + 1) * ‖y - x‖ < ε := by
    rw [lt_div_iff₀ hL] at h2; linarith
  linarith

/-- A nonnegative density of a finite measure is integrable. -/
theorem integrable_of_withDensity_univ {ρ : Pos d → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hm : Measurable ρ)
    {M : ℝ≥0} (hM : volume.withDensity (fun y => ENNReal.ofReal (ρ y)) univ ≤ M) :
    Integrable ρ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hρ0)]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hM
  exact hM.trans_lt ENNReal.coe_lt_top

/-- X5d.7 part H: the Eulerian core of eq:superder. -/
theorem superder_core (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    (hsd2 : (d : ℝ) < s + 2) {ρ ρ' ρ'' : Pos d → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ'0 : ∀ y, 0 ≤ ρ' y)
    (hρm : Measurable ρ) (hρ'm : Measurable ρ') (hρi : Integrable ρ) (hρ'i : Integrable ρ')
    {R : ℝ} (hρR : ∀ y, ρ y ≤ R) (hρ'R : ∀ y, ρ' y ≤ R) {ΛA ΛB : ℝ} (hΛA : 0 ≤ ΛA) (hΛB : 0 ≤ ΛB)
    (hlρ : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ y - ρ y'| ≤ ΛA * ‖y - y'‖)
    (hlρ'' : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ'' y - ρ'' y'| ≤ ΛA * ‖y - y'‖)
    (hlρ' : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ' y - ρ' y'| ≤ ΛB * ‖y - y'‖)
    {G : ℝ} (hgap : ∀ y, |ρ y - ρ'' y| ≤ G) (hi'' : Integrable (fun y => ρ'' y - ρ' y))
    {δ : ℝ} (hL1 : ∫ y, |ρ'' y - ρ' y| ≤ δ) {Q : ℝ}
    (hQ : ∀ z, ‖rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) z -
      rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ' y)) z‖ ≤ Q)
    {r : ℝ} (hr : 0 < r) {x x' : Pos d} (hxx : ‖x - x'‖ ≤ 1) :
    ‖(rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) x -
        rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ' y)) x) -
      (rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) x' -
        rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ' y)) x')‖ ≤
      ((ΛA + ΛB) * innerC d s r +
        (G + interpConst d (ΛA + ΛB) * (δ + δ ^ ((1 : ℝ) / (d + 1)))) * outerC d s r +
        8 * Q / r) * ‖x - x'‖ := by
  have hconv := fun z => rieszField_sub_eq_conv hd hs hsd hρ0 hρ'0 hρm hρ'm hρi hρ'i hρR hρ'R z
  rw [hconv x, hconv x']
  simp only [hconv] at hQ
  set σ : Pos d → ℝ := fun y => ρ y - ρ' y with hσ
  have hlip'' : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 →
      |(ρ'' y - ρ' y) - (ρ'' y' - ρ' y')| ≤ (ΛA + ΛB) * ‖y - y'‖ := fun y y' h => by
    have e : (ρ'' y - ρ' y) - (ρ'' y' - ρ' y') = (ρ'' y - ρ'' y') - (ρ' y - ρ' y') := by ring
    rw [e]
    calc _ ≤ |ρ'' y - ρ'' y'| + |ρ' y - ρ' y'| := abs_sub _ _
      _ ≤ ΛA * ‖y - y'‖ + ΛB * ‖y - y'‖ := add_le_add (hlρ'' y y' h) (hlρ' y y' h)
      _ = _ := by ring
  have hσS : ∀ y, |σ y| ≤ G + interpConst d (ΛA + ΛB) * (δ + δ ^ ((1 : ℝ) / (d + 1))) := fun y => by
    have e : σ y = (ρ y - ρ'' y) + (ρ'' y - ρ' y) := by simp only [hσ]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hgap y) (abs_le_interp hi'' hlip'' hL1 y))
  have hσl : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |σ y - σ y'| ≤ (ΛA + ΛB) * ‖y - y'‖ :=
    fun y y' h => by
      have e : σ y - σ y' = (ρ y - ρ y') - (ρ' y - ρ' y') := by simp only [hσ]; ring
      rw [e]
      calc _ ≤ |ρ y - ρ y'| + |ρ' y - ρ' y'| := abs_sub _ _
        _ ≤ ΛA * ‖y - y'‖ + ΛB * ‖y - y'‖ := add_le_add (hlρ y y' h) (hlρ' y y' h)
        _ = _ := by ring
  exact norm_conv_sub_le_unit hd hs hsd hsd2 (hρi.sub hρ'i) hσS (by positivity) hσl hQ hr hxx

/-- `∫ₓ |∫ᵥ a∘Ψ - ∫ᵥ b∘Ψ| ≤ ∫ |a - b|` for a measure-preserving `Ψ`. -/
theorem integral_abs_slice_sub_le {Ψ : Phase d → Phase d} (hΨm : Measurable Ψ)
    (hmp : MeasurePreserving Ψ volume volume) {a b : Phase d → ℝ} (ha : Integrable a)
    (hb : Integrable b) (hsa : ∀ x, Integrable (fun v => a (Ψ (x, v))))
    (hsb : ∀ x, Integrable (fun v => b (Ψ (x, v)))) :
    ∫ x : Pos d, |(∫ v, a (Ψ (x, v))) - ∫ v, b (Ψ (x, v))| ≤ ∫ z, |a z - b z| := by
  have hh : Integrable (fun z => |a z - b z|) := (ha.sub hb).abs
  have hhΨ : Integrable (fun z => |a (Ψ z) - b (Ψ z)|)
      ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))) :=
    hmp.integrable_comp_of_integrable hh
  have hR : Integrable (fun x : Pos d => ∫ v, |a (Ψ (x, v)) - b (Ψ (x, v))|) :=
    hhΨ.integral_prod_left
  calc ∫ x : Pos d, |(∫ v, a (Ψ (x, v))) - ∫ v, b (Ψ (x, v))|
      ≤ ∫ x : Pos d, ∫ v, |a (Ψ (x, v)) - b (Ψ (x, v))| :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hR
          (Eventually.of_forall fun x => by
            dsimp only
            rw [← integral_sub (hsa x) (hsb x), ← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
            simp only [Real.norm_eq_abs])
    _ = ∫ z, |a (Ψ z) - b (Ψ z)| ∂((volume : Measure (Pos d)).prod volume) :=
        (integral_prod _ hhΨ).symm
    _ = ∫ z, |a z - b z| ∂(Measure.map Ψ volume) :=
        (integral_map hΨm.aemeasurable (by rw [hmp.map_eq]; exact hh.aestronglyMeasurable)).symm
    _ = ∫ z, |a z - b z| := by rw [hmp.map_eq]

/-- The eq:lipV constant with the slab-Lipschitz sum replaced by an upper bound `Λ`. -/
noncomputable def lipVBound (d : ℕ) (Λ : ℝ≥0∞) (L B : ℝ≥0) (T : ℝ) : ℝ :=
  Real.exp ((max 1 L : ℝ≥0) * T) * (Λ.toReal *
    (volume (Metric.closedBall (0 : Pos d)
      (Real.sqrt (∑ _i : Fin d, (B * T + Real.exp ((max 1 L : ℝ≥0) * T) + 1) ^ 2)))).toReal)

theorem lipVBound_nonneg (d : ℕ) (Λ : ℝ≥0∞) (L B : ℝ≥0) (T : ℝ) : 0 ≤ lipVBound d Λ L B T := by
  unfold lipVBound; positivity

theorem lipVConst_le_lipVBound {F : Phase d → ℝ} {Λ : ℝ≥0∞} (hΛ : Λ ≠ ⊤)
    (h : (∑' ν, KineticRiesz.Impl.IntFlow.slabLip F ν) ≤ Λ) (L B : ℝ≥0) (T : ℝ) :
    lipVConst F L B T ≤ lipVBound d Λ L B T := by
  unfold lipVConst lipVBound
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hΛ h)
    ENNReal.toReal_nonneg) (Real.exp_pos _).le

/-- Final arithmetic of eq:superder. -/
theorem superder_arith {C ΛA ΛB G0 I Cs D δ δe δβ iC oC r : ℝ} (hr : 0 < r) (hiC : 0 ≤ iC)
    (hoC : 0 ≤ oC) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hδe : 0 ≤ δe) (hδβ : 0 ≤ δβ)
    (hAB : ΛA + ΛB ≤ C) (hG : G0 ≤ C) (hI : I ≤ C) (hCs : Cs ≤ C) (hCs0 : 0 ≤ Cs) :
    (ΛA + ΛB) * iC + (G0 * D + I * (δ + δe)) * oC + 8 * (Cs * (δβ + D)) / r ≤
      C * iC + C * (oC + 8 / r) * (δ + δe + δβ + D) := by
  have hS : 0 ≤ δ + δe + δβ + D := by positivity
  have h1 : (ΛA + ΛB) * iC ≤ C * iC := mul_le_mul_of_nonneg_right hAB hiC
  have h2 : G0 * D + I * (δ + δe) ≤ C * (δ + δe + δβ + D) := by
    have := mul_le_mul_of_nonneg_right hG hD
    have := mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ δ + δe)
    have : 0 ≤ C * δβ := mul_nonneg (hCs0.trans hCs) hδβ
    nlinarith
  have h3 : G0 * D + I * (δ + δe) ≤ C * (δ + δe + δβ + D) := h2
  have h4 : (G0 * D + I * (δ + δe)) * oC ≤ C * (δ + δe + δβ + D) * oC :=
    mul_le_mul_of_nonneg_right h3 hoC
  have h5 : Cs * (δβ + D) ≤ C * (δ + δe + δβ + D) := by
    have := mul_le_mul_of_nonneg_right hCs (by positivity : 0 ≤ δβ + D)
    have : 0 ≤ C * (δ + δe) := mul_nonneg (hCs0.trans hCs) (by positivity)
    nlinarith
  have h6 : 8 * (Cs * (δβ + D)) / r ≤ 8 * (C * (δ + δe + δβ + D)) / r :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  have e : C * iC + C * (oC + 8 / r) * (δ + δe + δβ + D) =
      C * iC + C * (δ + δe + δβ + D) * oC + 8 * (C * (δ + δe + δβ + D)) / r := by
    field_simp
    ring
  rw [e]; linarith

/-- X5d.7, eq:superder (PRD-51 form), above Coulomb. `C` depends only on `f₀, g, T, R, L, M` and the
slab-Lipschitz bound `ΛF` of the second datum (uniform in the approximation index, PRD-51 C2), not on
`r, F₀, Φ, Φ', t, δ, D`. The difference of the two fields is Lipschitz at unit scale with constant
`C · innerC d s r + C (outerC d s r + 8/r)(δ + δ^{1/(d+1)} + δ^{1-(s+1)/d} + D)`; `innerC d s r → 0`
as `r → 0`. All `D > 0` are covered (PRD-51 C3). -/
theorem norm_rieszField_sub_lip_superder (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (R L M : ℝ≥0) (ΛF : ℝ≥0∞) (hΛF : ΛF ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ (F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ F₀ z) →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (F₀ z)) < ⊤ →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
        ⨆ (_ : z ≠ z'), edist (F₀ z) (F₀ z') / edist z z') ≤ ΛF →
      IsRieszCharSol s f₀ T Φ → IsRieszCharSol s F₀ T Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity F₀ Φ' t).map Prod.fst))) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ δ : ℝ, 0 < δ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ D : ℝ, 0 < D → (∀ z, ‖Φ t z - Φ' t z‖ ≤ D) → ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
      ‖(rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x) -
        (rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x' -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x')‖ ≤
        (C * innerC d s r + C * (outerC d s r + 8 / r) *
          (δ + δ ^ ((1 : ℝ) / (d + 1)) + δ ^ (1 - (s + 1) / d) + D)) * ‖x - x'‖ := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  have hsd2' : (d : ℝ) < s + 2 := by linarith
  set B : ℝ≥0 := ⟨superB d s R M, superB_nonneg hs1 R M⟩ with hBdef
  obtain ⟨C₀, hC₀⟩ := KineticRiesz.Impl.IntFlow.density_gap hf₀0 hgf hsup hlipg T L B
  obtain ⟨Cs, hCs0, hCs⟩ := norm_rieszField_sub_le_super hd hs0 hsd hsd2 hf₀0 hgf hsup hlipg T R L M
  have hgc := LaneA.continuous_of_slabLip_sum hlipg
  have hg0 := KineticRiesz.Impl.IntFlow.nonneg_of_continuous hgc hf₀0 hgf
  set ΛA := lipVConst g L B T with hΛAdef
  set ΛB := lipVBound d ΛF L B T with hΛBdef
  have hΛA0 : 0 ≤ ΛA := lipVConst_nonneg _ _ _ _
  have hΛB0 : 0 ≤ ΛB := lipVBound_nonneg _ _ _ _ _
  set G0 := max C₀ 0 + 2 * (R : ℝ) with hG0def
  have hG00 : 0 ≤ G0 := by positivity
  set I := interpConst d (ΛA + ΛB) with hIdef
  have hI0 : 0 ≤ I := interpConst_nonneg _ _
  set C := ΛA + ΛB + G0 + I + Cs with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro r hr F₀ Φ Φ' hf₀ hF₀ hF₀0 hsupF hlipF h h' hMf hMF hρ hρ' hρF hLip hLip' t ht δ hδ hfF
    D hD0 hsupD x x' hxx
  have hlipF' : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (F₀ z) (F₀ z') / edist z z') < ⊤ := lt_of_le_of_lt hlipF hΛF.lt_top
  have hFc := LaneA.continuous_of_slabLip_sum hlipF'
  have hc : Continuous (Φ t) := LaneA.rieszCharSol_continuous_slice h ht
  have hc' : Continuous (Φ' t) := LaneA.rieszCharSol_continuous_slice h' ht
  have hBf : ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) y‖ ≤ B :=
    fun u hu y => LaneA.field_bound hd1 hs0 hs1 (hρ u hu)
      (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h hu).measurable hMf) y
  have hBF : ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖rieszField s ((pushDensity F₀ Φ' u).map Prod.fst) y‖ ≤ B :=
    fun u hu y => LaneA.field_bound hd1 hs0 hs1 (hρF u hu)
      (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h' hu).measurable hMF) y
  have hint := h.field_integrable
  have hint' := h'.field_integrable
  have heq := h.flow_eq
  have heq' := h'.flow_eq
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h y
  have hmeas' := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h' y
  obtain ⟨Ψ, -, hΨ, hΨL⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip hBf hmeas hint heq t ht
  obtain ⟨Ψ', -, hΨ', hΨL'⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip' hBF hmeas' hint' heq' t ht
  obtain ⟨-, -, -, hΨm', hmp'⟩ :=
    KineticRiesz.LaneA.flow_inv_props hLip' hBF hmeas' hint' heq' ht hΨ'
  have hρr := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip hBf hmeas
    hint heq ht hΨ
  have hρr'' := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip' hBF hmeas'
    hint' heq' ht hΨ'
  have hρr' := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hF₀0 (EventuallyEq.refl _ _) hsupF
    hlipF' hLip' hBF hmeas' hint' heq' ht hΨ'
  set ρ : Pos d → ℝ := fun y => ∫ v, g (Ψ (y, v)) with hρdef
  set ρ'' : Pos d → ℝ := fun y => ∫ v, g (Ψ' (y, v)) with hρ''def
  set ρ' : Pos d → ℝ := fun y => ∫ v, F₀ (Ψ' (y, v)) with hρ'def
  have hrm : Measurable ρ :=
    ((hgc.comp hΨL.continuous).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Pos d)))).measurable
  have hrm'' : Measurable ρ'' :=
    ((hgc.comp hΨL'.continuous).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Pos d)))).measurable
  have hrm' : Measurable ρ' :=
    ((hFc.comp hΨL'.continuous).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Pos d)))).measurable
  have hr0 : ∀ y, 0 ≤ ρ y := fun y => integral_nonneg (fun v => hg0 _)
  have hr0'' : ∀ y, 0 ≤ ρ'' y := fun y => integral_nonneg (fun v => hg0 _)
  have hr0' : ∀ y, 0 ≤ ρ' y := fun y => integral_nonneg (fun v => hF₀0 _)
  -- unit-scale Lipschitz bounds (eq:lipV)
  have hlρ : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ y - ρ y'| ≤ ΛA * ‖y - y'‖ := fun y y' hyy =>
    abs_slice_sub_le_lipV hf₀0 hgf hsup hlipg hLip hBf hint heq ht hΨ hyy
  have hlρ'' : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ'' y - ρ'' y'| ≤ ΛA * ‖y - y'‖ := fun y y' hyy =>
    abs_slice_sub_le_lipV hf₀0 hgf hsup hlipg hLip' hBF hint' heq' ht hΨ' hyy
  have hlρ' : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ' y - ρ' y'| ≤ ΛB * ‖y - y'‖ := fun y y' hyy =>
    (abs_slice_sub_le_lipV hF₀0 (EventuallyEq.refl _ _) hsupF hlipF' hLip' hBF hint' heq' ht hΨ'
      hyy).trans (mul_le_mul_of_nonneg_right (lipVConst_le_lipVBound hΛF hlipF L B T)
        (norm_nonneg _))
  -- masses, integrability, pointwise bounds
  have hMρ : volume.withDensity (fun y => ENNReal.ofReal (ρ y)) univ ≤ M := by
    rw [← hρr]; exact pushDensity_map_fst_univ_le hc.measurable hMf
  have hMρ'' : volume.withDensity (fun y => ENNReal.ofReal (ρ'' y)) univ ≤ M := by
    rw [← hρr'']; exact pushDensity_map_fst_univ_le hc'.measurable hMf
  have hMρ' : volume.withDensity (fun y => ENNReal.ofReal (ρ' y)) univ ≤ M := by
    rw [← hρr']; exact pushDensity_map_fst_univ_le hc'.measurable hMF
  have hri := integrable_of_withDensity_univ hr0 hrm hMρ
  have hri'' := integrable_of_withDensity_univ hr0'' hrm'' hMρ''
  have hri' := integrable_of_withDensity_univ hr0' hrm' hMρ'
  have hRρ : ∀ y, ρ y ≤ R := N6.le_of_withDensity_le (continuous_of_unitLip hlρ)
    (by rw [← hρr]; exact hρ t ht)
  have hRρ'' : ∀ y, ρ'' y ≤ R := N6.le_of_withDensity_le (continuous_of_unitLip hlρ'')
    (by rw [← hρr'']; exact hρ' t ht)
  have hRρ' : ∀ y, ρ' y ≤ R := N6.le_of_withDensity_le (continuous_of_unitLip hlρ')
    (by rw [← hρr']; exact hρF t ht)
  -- density gap, all `D > 0` (C3)
  have hgap : ∀ y, |ρ y - ρ'' y| ≤ G0 * D := fun y => by
    rcases le_or_gt D 1 with hD1 | hD1
    · have h1 := hC₀ _ _ Φ Φ' hLip hBf hint heq hLip' hBF hint' heq' t ht Ψ Ψ' hΨ hΨ' D hD1
        hsupD y
      have h2 : C₀ * D ≤ G0 * D :=
        mul_le_mul_of_nonneg_right (by rw [hG0def]; linarith [le_max_left C₀ 0, R.coe_nonneg])
          hD0.le
      exact h1.trans h2
    · have h1 : |ρ y - ρ'' y| ≤ R := by
        rw [abs_le]; constructor <;> linarith [hr0 y, hr0'' y, hRρ y, hRρ'' y]
      have h2 : (R : ℝ) ≤ G0 * D := by
        have : (R : ℝ) ≤ 2 * R := by linarith [R.coe_nonneg]
        have : 2 * (R : ℝ) ≤ G0 := by rw [hG0def]; linarith [le_max_right C₀ 0]
        nlinarith
      exact h1.trans h2
  -- `L¹` gap of the data along `Φ'`
  have hgi : Integrable g := hf₀.congr hgf.symm
  have hL1 : ∫ y, |ρ'' y - ρ' y| ≤ δ := by
    refine (integral_abs_slice_sub_le hΨm' hmp' hgi hF₀
      (fun y => integrable_slice_of_sup hf₀0 hgf hsup
        (ENNReal.ne_top_of_tsum_ne_top hlipg.ne) hLip' hBF hint' heq' ht hΨ' y)
      (fun y => integrable_slice_of_sup hF₀0 (EventuallyEq.refl _ _) hsupF
        (ENNReal.ne_top_of_tsum_ne_top hlipF'.ne) hLip' hBF hint' heq' ht hΨ' y)).trans ?_
    refine le_of_eq_of_le (integral_congr_ae ?_) hfF
    filter_upwards [hgf] with z hz
    rw [hz]
  -- sup bound (eq:super)
  have hQ : ∀ z, ‖rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) z -
      rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ' y)) z‖ ≤
      Cs * (δ ^ (1 - (s + 1) / d) + D) := fun z => by
    have := hCs F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' t ht δ hδ hfF D hD0
      hsupD z z (by rw [sub_self, norm_zero]; exact hD0.le)
    rwa [hρr, hρr'] at this
  rw [hρr, hρr']
  have hcore := superder_core hd1 hs0 hs1 hsd2' hr0 hr0' hrm hrm' hri hri' hRρ hRρ' hΛA0 hΛB0
    hlρ hlρ'' hlρ' hgap (hri''.sub hri') hL1 hQ hr hxx
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact superder_arith hr (innerC_nonneg hs1 hr) (outerC_nonneg hs0 hsd2' hr) hD0.le hδ.le
    (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hδ.le _) (by rw [hCdef]; linarith)
    (by rw [hCdef]; linarith) (by rw [hCdef]; linarith) (by rw [hCdef]; linarith) hCs0

end KineticRiesz.Impl.LaneE.X5d
