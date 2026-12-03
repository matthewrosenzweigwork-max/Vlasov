import Mathlib
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Glassey.Classical.LipAprioriAssembly

/-!
# Rescaling Glassey's normalization to the manuscript's (supporting estimate `vp_rescaling`)

Manuscript the corresponding source passage: apply Glassey's Theorem 4.1.1 (eq. (4.1), repulsive sign, coupling `1/(4π)`)
to the datum `4π f₀` and divide the solution by `4π`; this gives exactly `E = K * ρ`.

* `spatialDensity_smul`, `coulombField_smul`: the density and the field are linear in `f`.
* `isC1VlasovPoissonSolution_smul`: for `μ ≠ 0`, if `F` solves the system with coupling `c` and
  datum `F₀`, then `μ • F` solves it with coupling `c / μ` and datum `μ • F₀`;
  `isC1VlasovPoissonSolution_smul_iff` is the two-sided version (contract of `vp_rescaling`).
* `hasLocallyBoundedSupport_smul_iff`: the support predicate is scale-invariant.
* `exists_unique_classicalVP_main`: the frozen statement `exists_unique_classicalVP`, derived
  from the internal proof of Glassey's theorem. Existence uses the scaling `μ = (4π)⁻¹`;
  uniqueness (not spelled out at the corresponding source passage, recorded as SOURCE_GAP) uses the reverse scaling
  `μ = 4π` of a competitor, which then solves Glassey's system with datum `4π f₀`.
-/

namespace TerminalFieldCoulomb.Wellposed

open Set MeasureTheory
open scoped TerminalFieldCoulomb.Glassey

/-- The density is linear in the phase-space density. -/
theorem spatialDensity_smul (μ : ℝ) (F : ℝ → Phase → ℝ) (t : ℝ) (y : Space) :
    spatialDensity (μ • F) t y = μ * spatialDensity F t y := by
  unfold spatialDensity
  simp only [Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul μ _

/-- The field is linear in the phase-space density. -/
theorem coulombField_smul (μ : ℝ) (F : ℝ → Phase → ℝ) (t : ℝ) (x : Space) :
    coulombField (μ • F) t x = μ • coulombField F t x := by
  unfold coulombField
  simp_rw [spatialDensity_smul, mul_smul]
  exact integral_smul μ _

theorem uniqueDiffOn_Ici_prod_univ : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set Phase)) :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- **Rescaling (forward direction).** If `F` is a `C¹` VP solution with coupling `c` and datum
`F₀`, then `μ • F` is one with coupling `c / μ` and datum `μ • F₀`, for any `μ ≠ 0`. -/
theorem isC1VlasovPoissonSolution_smul {c μ : ℝ} (hμ : μ ≠ 0) {F₀ : Phase → ℝ}
    {F : ℝ → Phase → ℝ} (h : IsC1VlasovPoissonSolution c F₀ F) :
    IsC1VlasovPoissonSolution (c / μ) (μ • F₀) (μ • F) := by
  obtain ⟨hC1, h0, hρ, hE, heq⟩ := h
  have hfun : (fun p : ℝ × Phase => (μ • F) p.1 p.2) = μ • fun p : ℝ × Phase => F p.1 p.2 := by
    funext p; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]; exact hC1.const_smul μ
  · rw [Pi.smul_apply, h0]
  · intro t ht x
    simpa only [Pi.smul_apply, smul_eq_mul] using (hρ t ht x).const_mul μ
  · intro t ht x
    convert (hE t ht x).smul μ using 1
    funext y
    simp only [spatialDensity_smul, mul_smul, Pi.smul_apply]
  · intro t ht x v
    rw [hfun, fderivWithin_const_smul_field μ
      (uniqueDiffOn_Ici_prod_univ _ ⟨mem_Ici.2 ht, mem_univ _⟩),
      FunLike.coe_smul, Pi.smul_apply, coulombField_smul, smul_smul, div_mul_cancel₀ c hμ,
      heq t ht x v, smul_zero]

/-- **Rescaling (both directions; contract of `vp_rescaling`).** -/
theorem isC1VlasovPoissonSolution_smul_iff {c μ : ℝ} (hμ : μ ≠ 0) {F₀ : Phase → ℝ}
    {F : ℝ → Phase → ℝ} :
    IsC1VlasovPoissonSolution (c / μ) (μ • F₀) (μ • F) ↔ IsC1VlasovPoissonSolution c F₀ F := by
  refine ⟨fun h => ?_, fun h => isC1VlasovPoissonSolution_smul hμ h⟩
  have := isC1VlasovPoissonSolution_smul (inv_ne_zero hμ) h
  rwa [div_div, mul_inv_cancel₀ hμ, div_one, inv_smul_smul₀ hμ,
    inv_smul_smul₀ hμ] at this

/-- The support predicate is scale-invariant. -/
theorem hasLocallyBoundedSupport_smul_iff {μ : ℝ} (hμ : μ ≠ 0) {F : ℝ → Phase → ℝ} :
    HasLocallyBoundedSupport (μ • F) ↔ HasLocallyBoundedSupport F := by
  have key : ∀ t z, (μ • F) t z ≠ 0 ↔ F t z ≠ 0 := fun t z => by
    simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hμ, false_or]
  unfold HasLocallyBoundedSupport
  simp_rw [key]

/-- `4π f₀` meets the data hypotheses of Glassey's theorem. -/
theorem glasseyData_of_isAdmissibleDatum {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    (∀ z, 0 ≤ ((4 * Real.pi) • f₀) z) ∧ ContDiff ℝ 1 ((4 * Real.pi) • f₀) ∧
      HasCompactSupport ((4 * Real.pi) • f₀) := by
  obtain ⟨h0, h1, hc, -⟩ := hf₀
  refine ⟨fun z => ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (h0 z)
  · show ContDiff ℝ 1 fun z => (4 * Real.pi) • f₀ z
    exact h1.const_smul _
  · exact hc.comp_left (g := fun y : ℝ => (4 * Real.pi) • y) (smul_zero _)

/-- **Well-posedness in the manuscript's normalization** (frozen `exists_unique_classicalVP`). -/
theorem exists_unique_classicalVP_main (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      ∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g →
          ∀ t, 0 ≤ t → g t = f t := by
  have hl : (4 * Real.pi) ≠ 0 := by positivity
  obtain ⟨h0, h1, hc⟩ := glasseyData_of_isAdmissibleDatum hf₀
  obtain ⟨F, ⟨hF, hFs⟩, huniq⟩ :=
    Glassey.glassey_thm_4_1_1_plasma_proof ((4 * Real.pi) • f₀) h0 h1 hc
  refine ⟨(4 * Real.pi)⁻¹ • F, ⟨?_, (hasLocallyBoundedSupport_smul_iff (inv_ne_zero hl)).2 hFs⟩,
    fun g hg hgs t ht => ?_⟩
  · have := isC1VlasovPoissonSolution_smul (inv_ne_zero hl) hF
    rwa [inv_smul_smul₀ hl, div_inv_eq_mul, one_div_mul_cancel hl] at this
  · -- reverse scaling: `4π • g` solves Glassey's system with datum `4π • f₀`
    have hG : IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) ((4 * Real.pi) • f₀)
        ((4 * Real.pi) • g) := isC1VlasovPoissonSolution_smul hl hg
    have hGs : HasLocallyBoundedSupport ((4 * Real.pi) • g) :=
      (hasLocallyBoundedSupport_smul_iff hl).2 hgs
    have := huniq _ hG hGs t ht
    rw [Pi.smul_apply] at this
    rw [Pi.smul_apply, ← this, inv_smul_smul₀ hl]

end TerminalFieldCoulomb.Wellposed
