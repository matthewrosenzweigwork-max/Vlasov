module

public import KineticRiesz.Impl.LaneB.LemStatsA
public import KineticRiesz.Pro.ClassTripleBase

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open ProbabilityTheory KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {n : ℕ}


/-- The coordinate replacement argument of LemStatsA for nonidentical laws. -/
theorem nonident_orthogonal (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (b : Fin n → Fin n → E → E → ℝ) (hc : ∀ i j, i < j → IsCentered (μ i) (μ j) (b i j))
    (p q : Fin n × Fin n) (hp : p.1 < p.2) (hq : q.1 < q.2) (hpq : p ≠ q)
    (hint : Integrable (fun z => b p.1 p.2 (z p.1) (z p.2) * b q.1 q.2 (z q.1) (z q.2))
      (Measure.pi μ)) :
    ∫ z, b p.1 p.2 (z p.1) (z p.2) * b q.1 q.2 (z q.1) (z q.2) ∂Measure.pi μ = 0 := by
  have ht := hc _ _ hp
  by_cases h1 : p.1 ≠ q.1 ∧ p.1 ≠ q.2
  · refine integral_mul_eq_zero_of_centered μ p.1 (f := fun z => b p.1 p.2 (z p.1) (z p.2))
      (g := fun z => b q.1 q.2 (z q.1) (z q.2)) hint ?_ ?_
    · intro z x
      simp only [Function.update_of_ne (Ne.symm h1.1), Function.update_of_ne (Ne.symm h1.2)]
    · filter_upwards [(measurePreserving_eval μ p.2).quasiMeasurePreserving.ae ht.2.2] with z hz
      simp only [Function.update_self, Function.update_of_ne hp.ne.symm]
      exact hz
  by_cases h2 : p.2 ≠ q.1 ∧ p.2 ≠ q.2
  · refine integral_mul_eq_zero_of_centered μ p.2 (f := fun z => b p.1 p.2 (z p.1) (z p.2))
      (g := fun z => b q.1 q.2 (z q.1) (z q.2)) hint ?_ ?_
    · intro z x
      simp only [Function.update_of_ne (Ne.symm h2.1), Function.update_of_ne (Ne.symm h2.2)]
    · filter_upwards [(measurePreserving_eval μ p.1).quasiMeasurePreserving.ae ht.2.1] with z hz
      simp only [Function.update_self, Function.update_of_ne hp.ne]
      exact hz
  exfalso
  apply hpq
  simp only [not_and_or, not_not, Fin.ext_iff] at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem moment_sq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → ℝ}
    (hm : MemLp X 2 ν) : eLpNorm X 2 ν ^ 2 = ENNReal.ofReal (∫ x, X x ^ 2 ∂ν) := by
  rw [← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hm.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem ustat_second_moment (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (b : Fin n → Fin n → E → E → ℝ) (hc : ∀ i j, i < j → IsCentered (μ i) (μ j) (b i j))
    {C : ℝ} (hC : 0 ≤ C) (hB : kernelB μ b ≤ ENNReal.ofReal C) (hn : 0 < n) :
    eLpNorm (ustatNonident b (fun i (x : Fin n → E) => x i)) 2 (Measure.pi μ) ≤ ENNReal.ofReal C := by
  classical
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let P := Measure.pi μ
  let X := fun (p : Fin n × Fin n) (z : Fin n → E) => b p.1 p.2 (z p.1) (z p.2)
  have hlt (p) (hp : p ∈ S) : p.1 < p.2 := (Finset.mem_filter.1 hp).2
  have hXm (p) (hp : p ∈ S) : MemLp (X p) 2 P ∧ eLpNorm (X p) 2 P ≤ ENNReal.ofReal C := by
    have hmp := Triple.mp_pair μ (hlt p hp).ne
    have hm := (hc _ _ (hlt p hp)).1.aestronglyMeasurable
    have h : eLpNorm (Function.uncurry (b p.1 p.2)) 2 ((μ p.1).prod (μ p.2)) ≤ ENNReal.ofReal C :=
      iSup_le_iff.mp (iSup_le_iff.mp (iSup_le_iff.mp hB p.1) p.2) (hlt p hp)
    have he : eLpNorm (X p) 2 P ≤ ENNReal.ofReal C :=
      (eLpNorm_comp_measurePreserving (p := 2) hm hmp).trans_le h
    exact ⟨lt_of_le_of_lt he ENNReal.ofReal_lt_top, he⟩
  have hsq : ∫ z, (∑ p ∈ S, X p z) ^ 2 ∂P ≤ S.card * C ^ 2 := by
    have e : ∀ z, (∑ p ∈ S, X p z) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, X p z * X q z := by
      intro z; rw [sq, Finset.sum_mul_sum]
    simp_rw [e]
    rw [integral_finsetSum S (f := fun p z => ∑ q ∈ S, X p z * X q z) fun p hp =>
      integrable_finsetSum S fun q hq => (hXm p hp).1.integrable_mul (hXm q hq).1]
    refine (Finset.sum_le_sum (g := fun _ => C ^ 2) fun p hp => ?_).trans (by
      rw [Finset.sum_const,nsmul_eq_mul])
    rw [integral_finsetSum S (f := fun q z => X p z * X q z)
      fun q hq => (hXm p hp).1.integrable_mul (hXm q hq).1]
    rw [Finset.sum_eq_single p (fun q hq hqp =>
      nonident_orthogonal μ b hc p q (hlt p hp) (hlt q hq) hqp.symm
        ((hXm p hp).1.integrable_mul (hXm q hq).1)) (fun h => absurd hp h)]
    have hh := pow_le_pow_left₀ (by exact bot_le : (0 : ℝ≥0∞) ≤ _) (hXm p hp).2 2
    rw [moment_sq (hXm p hp).1, ← ENNReal.ofReal_pow hC] at hh
    simpa only [sq] using (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hh
  have hcard : (S.card : ℝ) ≤ (n : ℝ)^2 := by
    have h : S.card ≤ n ^ 2 := by
      simpa [sq] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p => p.1 < p.2)
    exact_mod_cast h
  let U := ustatNonident b (fun i (x : Fin n → E) => x i)
  have hum : MemLp U 2 P := (memLp_finsetSum S fun p hp => (hXm p hp).1).const_mul _
  have hu : ∫ z, U z ^ 2 ∂P ≤ C ^ 2 := by
    change ∫ z, ((n : ℝ)⁻¹ * ∑ p ∈ S, X p z) ^ 2 ∂P ≤ C ^ 2
    simp_rw [mul_pow]
    rw [integral_const_mul, inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact hsq.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
  have hu2 : eLpNorm U 2 P ^ 2 ≤ ENNReal.ofReal C ^ 2 := by
    rw [moment_sq hum, ← ENNReal.ofReal_pow hC]
    exact ENNReal.ofReal_le_ofReal hu
  have hroot : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    intro x; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  exact (hroot _).symm.trans_le ((ENNReal.rpow_le_rpow hu2 (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (hroot _))

end KineticRiesz.Pro.Class
