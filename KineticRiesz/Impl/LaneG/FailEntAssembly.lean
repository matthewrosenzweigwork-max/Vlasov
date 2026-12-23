module

public import KineticRiesz.Impl.LaneG.FailEntJensen
public import KineticRiesz.Impl.LaneG.FailEntSymm

/-!
# th:failure (iv), node Fiv2 (part b): entropy of a label average, upper and lower (lane F)

Source: sec:jointentropy, l.6447-6463: "The upper density bound after permutation is therefore divided
by `M_N` ... Conversely the total volume of the central support is at most `C^N M_N N^{-d(m-1)n/s}` ...
By Jensen's inequality on the union, `-log V - N log‖f°‖∞ ≤ H(Q°_N | (f°)^{⊗N}) ≤ log M + N log(1/b_N)`."

Generic, over a permutation-invariant probability reference `ν` and a probability law
`ν.withDensity h` before the label average:
* `klDiv_symmLaw_le`: if `0 ≤ h ≤ K` and at every `Z` at most `G` relabellings lie in the support of
  `h`, then `KL(symmLaw (ν.withDensity h) | ν) ≤ log (G K / N!)`;
* `neg_log_le_klDiv_symmLaw`: if `h` vanishes off `T`, and the relabelled copies of `T` are among
  `|R|` sets `T ∘ ρ⁻¹` (`ρ ∈ R`), then `KL(symmLaw (ν.withDensity h) | ν) ≥ -log (|R| ν(T))`.

In the application `G = n! (m!)^n` and `|R| = M_N`, the number of partitions into groups.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat

variable {d N : ℕ} {ν : Measure (Config d N)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem integral_symmDens_eq_one (hν : IsSymmetric ν) {h : Config d N → ℝ} (hm : Measurable h)
    (h0 : ∀ Z, 0 ≤ h Z) [IsProbabilityMeasure (ν.withDensity fun Z => ENNReal.ofReal (h Z))] :
    ∫ Z, symmDens h Z ∂ν = 1 := by
  have hP := isProbabilityMeasure_symmLaw (ν.withDensity fun Z => ENNReal.ofReal (h Z))
  rw [symmLaw_withDensity_ofReal hν hm h0] at hP
  have h1 := hP.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (symmDens_nonneg h0))
    (measurable_symmDens hm).aestronglyMeasurable, h1, ENNReal.toReal_one]

/-- Upper bound for the label average. -/
theorem klDiv_symmLaw_le (hν : IsSymmetric ν) {h : Config d N → ℝ} (hm : Measurable h)
    (h0 : ∀ Z, 0 ≤ h Z) [IsProbabilityMeasure (ν.withDensity fun Z => ENNReal.ofReal (h Z))]
    {K : ℝ} (hK : ∀ Z, h Z ≤ K) {G : ℕ}
    (hG : ∀ Z : Config d N,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => h (Z ∘ σ) ≠ 0).card ≤ G) :
    klDiv (symmLaw (ν.withDensity fun Z => ENNReal.ofReal (h Z))) ν ≤
      ENNReal.ofReal (log (G * K / (N ! : ℕ))) := by
  rw [symmLaw_withDensity_ofReal hν hm h0]
  exact klDiv_withDensity_le_log (measurable_symmDens hm) (symmDens_nonneg h0)
    (symmDens_le h0 hK hG) (integral_symmDens_eq_one hν hm h0)

/-- Lower bound for the label average. -/
theorem neg_log_le_klDiv_symmLaw (hν : IsSymmetric ν) {h : Config d N → ℝ} (hm : Measurable h)
    (h0 : ∀ Z, 0 ≤ h Z) [IsProbabilityMeasure (ν.withDensity fun Z => ENNReal.ofReal (h Z))]
    {T : Set (Config d N)} (hT : MeasurableSet T) (hoff : ∀ Z ∉ T, h Z = 0)
    (R : Finset (Equiv.Perm (Fin N)))
    (hR : ∀ σ : Equiv.Perm (Fin N), ∃ ρ ∈ R,
      (fun Z : Config d N => Z ∘ σ.symm) ⁻¹' T = (fun Z : Config d N => Z ∘ ρ.symm) ⁻¹' T) :
    ENNReal.ofReal (-log (R.card * ν.real T)) ≤
      klDiv (symmLaw (ν.withDensity fun Z => ENNReal.ofReal (h Z))) ν := by
  set Ts : Set (Config d N) := ⋃ σ : Equiv.Perm (Fin N), (fun Z : Config d N => Z ∘ σ.symm) ⁻¹' T
    with hTs
  have hTsm : MeasurableSet Ts :=
    MeasurableSet.iUnion fun σ => (measurable_comp_perm σ.symm) hT
  have hoff' : ∀ Z ∉ Ts, symmDens h Z = 0 := fun Z hZ => by
    rw [symmDens, Finset.sum_eq_zero fun σ _ => hoff _ fun hσ => hZ (mem_iUnion.2 ⟨σ, hσ⟩),
      mul_zero]
  have hint := integral_symmDens_eq_one hν hm h0
  -- the copies of `T`
  have hle : ν Ts ≤ R.card * ν T := by
    have hsub : Ts ⊆ ⋃ ρ ∈ R, (fun Z : Config d N => Z ∘ ρ.symm) ⁻¹' T := by
      intro Z hZ
      obtain ⟨σ, hσ⟩ := mem_iUnion.1 hZ
      obtain ⟨ρ, hρ, he⟩ := hR σ
      rw [he] at hσ
      exact mem_biUnion hρ hσ
    calc ν Ts ≤ ν (⋃ ρ ∈ R, (fun Z : Config d N => Z ∘ ρ.symm) ⁻¹' T) := measure_mono hsub
      _ ≤ ∑ ρ ∈ R, ν ((fun Z : Config d N => Z ∘ ρ.symm) ⁻¹' T) := measure_biUnion_finset_le _ _
      _ = ∑ _ρ ∈ R, ν T := Finset.sum_congr rfl fun ρ _ => by
          rw [← Measure.map_apply (measurable_comp_perm ρ.symm) hT, hν]
      _ = R.card * ν T := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < ν.real Ts := by
    rcases (measureReal_nonneg (μ := ν) (s := Ts)).eq_or_lt with h' | h'
    · exfalso
      have hz : ν Ts = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h'.symm
      have : ∫ Z, symmDens h Z ∂ν = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with Z hZ using hoff' Z hZ
      rw [hint] at this
      exact one_ne_zero this
    · exact h'
  have hle' : ν.real Ts ≤ R.card * ν.real T := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) hle
  rw [symmLaw_withDensity_ofReal hν hm h0]
  refine le_trans ?_ (neg_log_le_klDiv_withDensity (measurable_symmDens hm) (symmDens_nonneg h0)
    hint hTsm hoff' hpos)
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (log_le_log hpos hle'))

end KineticRiesz.Impl.LaneG.FailEnt
