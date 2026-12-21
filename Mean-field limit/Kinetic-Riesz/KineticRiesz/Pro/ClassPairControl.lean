module

public import KineticRiesz.Pro.ClassControlled
public import KineticRiesz.Pro.ClassRetainedData

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


variable {n : ℕ} {E : Type*} [MeasurableSpace E] {b p a B C : ℝ}

theorem pair_control (E : Type*) [MeasurableSpace E] {L ε : ℝ} (ξ : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (U : Fin n → Fin n → E → E → ℝ),
      PairData μ U B (L * (1 + Real.log n)^L) ((n : ℝ)^(1-ε)) →
      Controlled (Measure.pi μ) (fun x => |ustatNonident U (fun i x => x i) x|)
        c C ((n:ℝ)^(-ξ)) := by
  obtain ⟨c,hc,ht⟩ := pair_tails E
  obtain ⟨C,hC,h⟩ := ht B hB L ε hε
  refine ⟨c/B,2*C+B^2,by positivity,by positivity,?_⟩
  filter_upwards [h, squarelog_exp_small (ξ := ξ) (div_pos hc hB), eventually_gt_atTop 0] with n hn he hn0
  intro μ _ U hU
  exact (hn μ U hU).controlled (by positivity) hC.le hB.le (by positivity) he.1 he.2
    (ustat_second_moment μ U hU.centered hB.le hU.normB hn0)

theorem small_pair_control {μ : Fin n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
    {U : Fin n → Fin n → E → E → ℝ} {L M c r : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hU : PairData μ U (B*r) L M) :
    Controlled (Measure.pi μ) (fun x => |ustatNonident U (fun i x => x i) x|)
      c (B+1) r := by
  have h := ustat_second_moment μ U hU.centered (mul_nonneg hB hr) hU.normB hn
  refine Controlled.small hU.stat_meas.abs (fun _ => abs_nonneg _) ?_ hB hr
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := Measure.pi μ)
    (f := ustatNonident U (fun i x => x i)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [eLpNorm_one_eq_lintegral_enorm hU.stat_meas.aestronglyMeasurable] at h1
  simp_rw [Real.enorm_eq_ofReal_abs] at h1
  exact h1.trans h

theorem small_dyad_control (E : Type*) [MeasurableSpace E]
    (hb : 0 < b) (hp : 0 < p) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (U : ℕ → Fin n → Fin n → E → E → ℝ), DyadData μ U b p a C →
      ∀ (S : Finset ℕ) (ζ ξ c : ℝ), ξ ≤ ζ*(p/2) → (∀ k ∈ S, b/2^k ≤ (n:ℝ)^(-ζ)) →
      Controlled (Measure.pi μ) (fun x => |statSum S U x|) c D ((n:ℝ)^(-ξ)) := by
  obtain ⟨D,hD,h⟩ := dyad_small hb hp
  refine ⟨C*D+1,by positivity,?_⟩
  intro n hn μ _ U hU S ζ ξ c hξ hS
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : ∑ k ∈ S, C * (b/2^k)^p ≤ C*D * (n:ℝ)^(-ξ) := by
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h _ S (by positivity) hS).trans ?_) hC.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn0 (by linarith)) hD.le
  exact small_pair_control hn (by positivity) (by positivity)
    ((hU.sum hb hC S).mono hh le_rfl le_rfl)

end KineticRiesz.Pro.Class
