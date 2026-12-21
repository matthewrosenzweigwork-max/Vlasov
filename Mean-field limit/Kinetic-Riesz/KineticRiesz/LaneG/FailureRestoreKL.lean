module

public import KineticRiesz.LaneG.FailureRestore
public import KineticRiesz.LaneG.FailurePotential
public import KineticRiesz.Impl.LaneF.LemRestore
public import KineticRiesz.Impl.LaneF.RestoreEnergy
public import KineticRiesz.Frozen.Shared.particleEnergy
public import KineticRiesz.Frozen.Shared.marg

/-!
# th:failure, node F15b: entropy and energy under restoration (PRD-30; F's staged helpers)

Consumer: F20. Proof of th:failure: "In eq:correctentropy the two errors tend to zero for fixed `k`,
and for `k = N` they are `o(N)` … The lemma also preserves the energy convergence."
Uses F's `restore_entropy_clause` (no dimension restriction) and `restore_energy_small` with
`hd : 1 ≤ d`, with our `rieszPotential_ball_ne_top` as `hW1` (all `d ≥ 1`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter KineticRiesz.LaneG KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d : ℕ}

theorem margLE_add_eq_marg {k n : ℕ} (μ : Measure (Config d (k + n))) :
    margLE k (Nat.le_add_right k n) μ = marg k n μ := by
  unfold margLE marg
  rfl

theorem inv_smul_smul_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α) {γ : ℝ}
    (hγ1 : γ < 1) : (ENNReal.ofReal (1 - γ))⁻¹ • (ENNReal.ofReal (1 - γ) • μ) = μ := by
  rw [smul_smul, ENNReal.inv_mul_cancel (by simpa using hγ1) ENNReal.ofReal_ne_top, one_smul]

/-- **F15b, entropy** (eq:correctentropy) for every split `k + n = N`. -/
theorem restore_marg_klDiv {k n : ℕ} (h1 : 1 ≤ k + n) {f : Phase d → ℝ} (hf : IsProbDensity f)
    {P₀ : Measure (Config d (k + n))} [IsProbabilityMeasure P₀] {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f)
    (hKL : InformationTheory.klDiv (marg k n P₀) (prodLaw f k) ≠ ⊤) :
    InformationTheory.klDiv (marg k n (restoreQ h1 f (ENNReal.ofReal (1 - γ) • P₀) γ))
        (prodLaw f k) ≤
      ENNReal.ofReal (1 - γ) * InformationTheory.klDiv (marg k n P₀) (prodLaw f k) +
        ENNReal.ofReal (k * γ * Real.log (1 / γ)) ∧
    ENNReal.ofReal (1 - γ) * InformationTheory.klDiv (marg k n P₀) (prodLaw f k) ≤
      InformationTheory.klDiv (marg k n (restoreQ h1 f (ENNReal.ofReal (1 - γ) • P₀) γ))
        (prodLaw f k) + ENNReal.ofReal (Real.binEntropy γ) := by
  have hPu : (ENNReal.ofReal (1 - γ) • P₀) univ = ENNReal.ofReal (1 - γ) := by
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h := restore_entropy_clause h1 hf hγ0 hγ1 hPu hdom (Nat.le_add_right k n)
    (by rwa [inv_smul_smul_ofReal _ hγ1, margLE_add_eq_marg])
  rw [inv_smul_smul_ofReal _ hγ1, margLE_add_eq_marg, margLE_add_eq_marg] at h
  exact h

/-- **F15b, energy**: the restoring component contributes at most `ε` once `γ` is small,
uniformly in `N` and `P₀`. -/
theorem restore_energy {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f : Phase d → ℝ}
    (hf : IsProbDensity f) {Mρ : ℝ≥0∞} (hMρ : Mρ ≠ ⊤)
    (hρ : ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ) (hkin : kineticPart f ≠ ⊤)
    (hlog : ∫⁻ z, ENNReal.ofReal (Real.log (1 + ‖z.1‖)) ∂(densMeas f) ≠ ⊤) (E : ℝ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → γ < 1 → ∀ (N : ℕ) (h1 : 1 ≤ N)
      (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀],
      (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f →
      ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E|
          ∂(restoreQ h1 f (ENNReal.ofReal (1 - γ) • P₀) γ) ≤
        ENNReal.ofReal (1 - γ) * ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E| ∂P₀ + ε := by
  have hd : 1 ≤ d := by
    rcases hs with ⟨h0, hsd⟩ | ⟨_, h2⟩
    · by_contra h
      have : d = 0 := by omega
      subst this; simp at hsd; linarith
    · omega
  have hs0 : 0 ≤ s := by rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h.le; exact h.ge]
  have hkin' : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(densMeas f) ≠ ⊤ := by
    rwa [restore_kinetic_eq hf]
  obtain ⟨γ₀, hγ₀, hsmall⟩ : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∀ (N : ℕ)
      (r : Measure (Phase d)), IsProbabilityMeasure r → ENNReal.ofReal γ • r ≤ densMeas f →
      ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
        ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          rieszPotential s ((Z p.1).1 - (Z p.2).1) - E| ∂(Measure.pi fun _ : Fin N => r) ≤ ε := by
    rcases id hs with ⟨hs0', _⟩ | ⟨hs0', _⟩
    · exact restore_energy_small hd hf hMρ hρ hkin' (restore_measurable_rieszPotential s)
        (rieszPotential_ball_ne_top hs) (fun R hR => restore_rieszPotential_far hs0 hR)
        (G := fun _ => 0) measurable_const (by simp)
        (fun z w => restore_rieszPotential_neg_pos hs0' z w) E hε
    · subst hs0'
      exact restore_energy_small hd hf hMρ hρ hkin' (restore_measurable_rieszPotential 0)
        (rieszPotential_ball_ne_top hs) (fun R hR => restore_rieszPotential_far le_rfl hR)
        (G := fun z => ENNReal.ofReal (Real.log (1 + ‖z.1‖)))
        (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
          (measurable_const.add measurable_fst.norm))) hlog
        (fun z w => restore_rieszPotential_neg_zero z w) E hε
  refine ⟨γ₀, hγ₀, fun γ hγ0 hγ hγ1 N h1 P₀ _ hdom => ?_⟩
  have hPu : (ENNReal.ofReal (1 - γ) • P₀) univ = ENNReal.ofReal (1 - γ) := by
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hr := restore_restoreR_isProb h1 hf hγ0 hγ1 hPu hdom
  have hrle := restore_smul_restoreR_le h1 f (ENNReal.ofReal (1 - γ) • P₀) hγ0
  rw [restoreQ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  simp only [smul_eq_mul]
  exact add_le_add_right (hsmall γ hγ0 hγ N _ hr hrle) _

end KineticRiesz.Impl.LaneG.Failure
