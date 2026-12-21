module

public import KineticRiesz.LaneH.Gibbs
public import KineticRiesz.LaneH.Observed

/-! # Lane H checked helpers: `observed_fill` combined with `klDiv_gibbsRef` (proof of pr:gibbs, l.8407-8411)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
`H((D^N)_#Q | (D^N)_#Γ_{N,β}) ≤ H(Q̂|Γ_{N,β}) = H((D^N)_#Q | (D_#f₀)^{⊗N}) + β E_{Q̂} 𝒟_N + log Z_{N,β}`,
and the eventual `o(N)` form of pr_gibbs_round's observed-Gibbs clause, given the construction-specific
energy input `N⁻¹ E_{Q̂_N} 𝒟_N → 0` (th_round-chain obligation, l.8381-8406). -/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneH

open MeasureTheory Filter Topology InformationTheory KineticRiesz
open scoped ENNReal NNReal

/-- One `N`, one `β`: the observed Gibbs entropy is finite and bounded by
`H_obs + β E_{Q̂} 𝒟_N + log Z_{N,β}`. -/
theorem observedGibbsEntropy_le {d N : ℕ} {s β : ℝ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    {D : Phase d → Phase d} (hD : Measurable D) (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hobs : observedEntropy D μ f₀ ≠ ⊤)
    (hDQ : Integrable (modEnergy (N := N) s f₀) (fillLaw (prodLaw f₀ N) (fun Z i => D (Z i)) μ))
    (hDP : AEStronglyMeasurable (modEnergy (N := N) s f₀) (prodLaw f₀ N))
    (h0 : partitionFn s N f₀ β ≠ 0) (htop : partitionFn s N f₀ β ≠ ⊤) :
    observedGibbsEntropy s D μ f₀ β ≠ ⊤ ∧
      (observedGibbsEntropy s D μ f₀ β).toReal ≤ (observedEntropy D μ f₀).toReal +
        β * ∫ Z, modEnergy s f₀ Z ∂(fillLaw (prodLaw f₀ N) (fun Z i => D (Z i)) μ) +
        Real.log (partitionFn s N f₀ β).toReal := by
  obtain ⟨hprob, -, hkl, hle⟩ := observed_fill (s := s) (β := β) hf hD μ hobs
  have := hprob
  obtain ⟨hne, hid⟩ := klDiv_gibbsRef hf (fillLaw (prodLaw f₀ N) (fun Z i => D (Z i)) μ)
    (hkl ▸ hobs) hDQ hDP h0 htop
  have hle' := hle h0 htop
  refine ⟨ne_top_of_le_ne_top hne hle', ?_⟩
  rw [← hkl, ← hid]
  exact ENNReal.toReal_mono hne hle'

/-- pr_gibbs_round's observed-Gibbs clause (l.8407-8411) for one observation sequence `D N`, `0 < s < d`:
from `H_obs(Q_N) = o(N)` (eq:round) and the energy input `𝒟_N ∈ L¹(Q̂_N)`, `N⁻¹ E_{Q̂_N} 𝒟_N → 0`,
for every `B`: eventually, for all `β ∈ [0,B]`, `observedGibbsEntropy ≤ ε N`.
Helper premises on `f₀` are discharged by `gibbs_premises_of_Cc` for C_c^∞ data. -/
theorem observedGibbs_eventually {d : ℕ} {s M : ℝ} (hs : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hf : IsProbDensity f₀) (hfm : Measurable f₀) (hM : ∀ x, spatialDensity f₀ x ≤ M)
    (hW : ModEnergyWellDefined s f₀) (D : ℕ → Phase d → Phase d) (hD : ∀ N, Measurable (D N))
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hobs : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      observedEntropy (D N) (Q N) f₀ ≤ ENNReal.ofReal (ε * N))
    (hDQ : ∀ᶠ N : ℕ in atTop,
      Integrable (modEnergy (N := N) s f₀) (fillLaw (prodLaw f₀ N) (fun Z i => D N (Z i)) (Q N)))
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (1 / (N : ℝ)) *
      |∫ Z, modEnergy s f₀ Z ∂(fillLaw (prodLaw f₀ N) (fun Z i => D N (Z i)) (Q N))| ≤ ε)
    (B : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
      observedGibbsEntropy s (D N) (Q N) f₀ β ≤ ENNReal.ofReal (ε * N) := by
  intro ε hε
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hε3 : 0 < ε / 3 := by linarith
  have hε' : 0 < ε / (3 * (max B 0 + 1)) := div_pos hε (by linarith)
  filter_upwards [log_partitionFn_div_tendsto hs hsd hf hfm hM hW B (ε / 3) hε3, hobs _ hε3, hDQ,
    hE _ hε', eventually_ge_atTop 1] with N hlog hobsN hDQN hEN hN β hβ
  obtain ⟨h0, htop, hlogN⟩ := hlog β hβ
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hDP := (integral_modEnergy_prodLaw hs hf hW hN).1.aestronglyMeasurable
  have hobs_ne : observedEntropy (D N) (Q N) f₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hobsN
  obtain ⟨hne, hle⟩ := observedGibbsEntropy_le hf (hD N) (Q N) hobs_ne hDQN hDP h0 htop
  set E := ∫ Z, modEnergy s f₀ Z ∂(fillLaw (prodLaw f₀ N) (fun Z i => D N (Z i)) (Q N))
  set L := Real.log (partitionFn s N f₀ β).toReal
  have h1 : (observedEntropy (D N) (Q N) f₀).toReal ≤ ε / 3 * N :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hobsN
  have h2 : β * E ≤ max B 0 * |E| :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg hβ.1]
      exact mul_le_mul_of_nonneg_right (hβ.2.trans (le_max_left _ _)) (abs_nonneg _))
  have h3 : max B 0 * |E| ≤ ε / 3 * N := by
    have hEN' : |E| ≤ ε / (3 * (max B 0 + 1)) * N := by
      have := mul_le_mul_of_nonneg_left hEN hn.le
      rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_comm] at this
    have hk : max B 0 * (ε / (3 * (max B 0 + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    calc max B 0 * |E| ≤ max B 0 * (ε / (3 * (max B 0 + 1)) * N) :=
          mul_le_mul_of_nonneg_left hEN' hB
      _ = max B 0 * (ε / (3 * (max B 0 + 1))) * N := by ring
      _ ≤ ε / 3 * N := mul_le_mul_of_nonneg_right hk hn.le
  have h4 : L ≤ ε / 3 * N := by
    have := mul_le_mul_of_nonneg_left hlogN hn.le
    rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at this
    linarith [le_abs_self L]
  rw [ENNReal.le_ofReal_iff_toReal_le hne (by positivity)]
  linarith

end KineticRiesz.LaneH
