module

public import KineticRiesz.LaneH.Gibbs

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open scoped ENNReal

/-- The entropy identity is valid for signed potentials. The partition estimate and
the mean modulation are checked separately, and the law is never changed. -/
theorem eqGibbs_of_signed_entropy {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hW : ModEnergyWellDefined s f₀)
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hKL : ∀ᶠ N : ℕ in atTop, klDiv (Q N) (prodLaw f₀ N) ≠ ⊤)
    (hDP : ∀ N : ℕ, AEStronglyMeasurable (modEnergy (N := N) s f₀) (prodLaw f₀ N))
    (hDQ : ∀ᶠ N : ℕ in atTop, Integrable (modEnergy (N := N) s f₀) (Q N))
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (1 / (N : ℝ)) * |∫ Z, modEnergy s f₀ Z ∂(Q N)| ≤ ε)
    (B : ℝ)
    (hZ : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
      partitionFn s N f₀ β ≠ 0 ∧ partitionFn s N f₀ β ≠ ⊤ ∧
      (1 / (N : ℝ)) * |Real.log (partitionFn s N f₀ β).toReal| ≤ ε) :
    EqGibbs s f₀ Q B := by
  refine ⟨hW, fun ε hε => ?_⟩
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hε2 : 0 < ε / 2 := by linarith
  have hε' : 0 < ε / (2 * (max B 0 + 1)) := div_pos hε (by linarith)
  filter_upwards [hZ (ε / 2) hε2, hKL, hDQ,
    hE _ hε', eventually_ge_atTop 1] with N hlog hKLN hDQN hEN hN β hβ
  obtain ⟨h0, htop, hlogN⟩ := hlog β hβ
  obtain ⟨hKLG, hid⟩ := klDiv_gibbsRef hf (Q N) hKLN hDQN (hDP N) h0 htop
  refine ⟨h0, htop, hKLG, hKLN, ?_⟩
  rw [hid]
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinv : (0 : ℝ) ≤ 1 / N := by positivity
  set E := ∫ Z, modEnergy s f₀ Z ∂(Q N)
  set L := Real.log (partitionFn s N f₀ β).toReal
  have h1 : |(klDiv (Q N) (prodLaw f₀ N)).toReal + β * E + L - (klDiv (Q N) (prodLaw f₀ N)).toReal|
      ≤ max B 0 * |E| + |L| := by
    rw [show (klDiv (Q N) (prodLaw f₀ N)).toReal + β * E + L - (klDiv (Q N) (prodLaw f₀ N)).toReal
      = β * E + L by ring]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_of_nonneg hβ.1]
    exact mul_le_mul_of_nonneg_right (hβ.2.trans (le_max_left _ _)) (abs_nonneg _)
  have h2 : max B 0 * ((1 / (N : ℝ)) * |E|) ≤ max B 0 * (ε / (2 * (max B 0 + 1))) :=
    mul_le_mul_of_nonneg_left hEN hB
  have h3 : max B 0 * (ε / (2 * (max B 0 + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  calc (1 / (N : ℝ)) * |(klDiv (Q N) (prodLaw f₀ N)).toReal + β * E + L -
        (klDiv (Q N) (prodLaw f₀ N)).toReal|
      ≤ (1 / (N : ℝ)) * (max B 0 * |E| + |L|) := mul_le_mul_of_nonneg_left h1 hinv
    _ = max B 0 * ((1 / (N : ℝ)) * |E|) + (1 / (N : ℝ)) * |L| := by ring
    _ ≤ ε := by linarith

end KineticRiesz.Impl.LaneH.GibbsUltra
