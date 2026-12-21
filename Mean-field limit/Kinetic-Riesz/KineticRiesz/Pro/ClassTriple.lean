module
public import KineticRiesz.Pro.ClassTripleBlock

/-! TC-7, distinct labels. The argument of LemStatsD2 generalizes to different
coordinate laws and a different kernel on each triple. For p > 3/2 the full
force admits a conditional p moment, so no second-moment truncation is needed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable (μ : Fin N → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

variable (G : Fin N → Fin N → Fin N → E → E → E → ℝ)

theorem nonident_triple {p : ℝ} {Eg : ℝ≥0∞}
    (hG : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Term μ G p Eg i j k)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (fun Z : Fin N → E => ((N : ℝ) ^ 2)⁻¹ *
        ∑ r ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
          (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2),
          G r.1 r.2.1 r.2.2 (Z r.1) (Z r.2.1) (Z r.2.2))
        (ENNReal.ofReal p) (Measure.pi μ) ≤
      ENNReal.ofReal (216 * (N : ℝ) ^ (3 / p - 2)) * Eg := by
  have hp0 : 0 < p := by linarith
  set T := (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
    (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2) with hT
  rcases lt_or_ge N 3 with hN | hN
  · have hT0 : T = ∅ := by
      ext r
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2, h3⟩
      have := r.1.isLt; have := r.2.1.isLt; have := r.2.2.isLt
      rw [Ne, Fin.ext_iff] at h1 h2 h3
      omega
    rw [hT0]; simp
  set P := Measure.pi μ with hP
  have hpE : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set X : ℝ := (N : ℝ) ^ (3 / p) with hX
  have hX0 : 0 ≤ X := by positivity
  set R : ℝ≥0∞ := 8 * ENNReal.ofReal X * Eg with hR
  -- one colouring
  have hRc : ∀ c : Fin N → Fin 3, eLpNorm (block G c) (ENNReal.ofReal p) P ≤ R := by
    intro c
    have hb := Triple.fixed_coloring_bound μ G hG c hp1 hp2
    have hcard : ∀ t, ((cls c t).card : ℝ≥0∞) ≤ N := fun t => by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    have hb' : ∫⁻ z, ‖block G c z‖ₑ ^ p ∂P ≤ R ^ p := by
      refine hb.trans ?_
      have h8 : (8 : ℝ≥0∞) ^ p = 2 ^ p * (2 ^ p * 2 ^ p) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        norm_num
      have hN3 : ENNReal.ofReal X ^ p = (N : ℝ≥0∞) * (N * N) := by
        rw [hX, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hp0.ne',
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        ring
      rw [hR, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, h8,
        hN3]
      calc 2 ^ p * ((cls c 0).card * (2 ^ p * ((cls c 1).card * (2 ^ p * ((cls c 2).card *
            Eg ^ p)))))
          ≤ 2 ^ p * ((N : ℝ≥0∞) * (2 ^ p * (N * (2 ^ p * (N * Eg ^ p))))) := by
            gcongr
            · exact (Finset.card_le_univ _).trans (by simp)
            · exact (Finset.card_le_univ _).trans (by simp)
            · exact (Finset.card_le_univ _).trans (by simp)
        _ = 2 ^ p * (2 ^ p * 2 ^ p) * (N * (N * N)) * Eg ^ p := by ring
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
      (block_aesm μ G hG c), hpE]
    calc (∫⁻ z, ‖block G c z‖ₑ ^ p ∂P) ^ (1 / p) ≤ (R ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hb' (by positivity)
      _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  -- decoupling identity
  set c1 : ℝ := ((N : ℝ) ^ 2)⁻¹ with hc1
  set c2 : ℝ := ((3 : ℝ) ^ (N - 3))⁻¹ with hc2
  have hN1' : (0 : ℝ) < N - 1 := by linarith
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  have hc20 : 0 < c2 := by positivity
  have hfun : (fun Z : Fin N → E => c1 * ∑ r ∈ T, G r.1 r.2.1 r.2.2 (Z r.1) (Z r.2.1) (Z r.2.2)) =
      c1 • (c2 • ∑ c : Fin N → Fin 3, block G c) := by
    funext Z
    have h := decouple3 (fun i j k => G i j k (Z i) (Z j) (Z k))
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, block]
    rw [h, hc2, ← mul_assoc ((3 : ℝ) ^ (N - 3))⁻¹,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [hfun, eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal hc10.le,
    Real.enorm_eq_ofReal hc20.le]
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hsum : eLpNorm (∑ c : Fin N → Fin 3, block G c) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((3 : ℝ) ^ N) * R := by
    refine (eLpNorm_sum_le h1p).trans ?_
    refine (Finset.sum_le_sum fun c _ => hRc c).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_pow (by norm_num)]
    push_cast
    simp
  calc ENNReal.ofReal c1 * (ENNReal.ofReal c2 *
        eLpNorm (∑ c : Fin N → Fin 3, block G c) (ENNReal.ofReal p) P)
      ≤ ENNReal.ofReal c1 * (ENNReal.ofReal c2 * (ENNReal.ofReal ((3 : ℝ) ^ N) * R)) := by
        gcongr
    _ = ENNReal.ofReal (c1 * c2 * (3 : ℝ) ^ N * 8 * X) * Eg := by
        rw [hR, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
        rw [show ENNReal.ofReal c1 * (ENNReal.ofReal c2 * (ENNReal.ofReal ((3 : ℝ) ^ N) *
            (ENNReal.ofReal 8 * ENNReal.ofReal X * Eg))) =
            ENNReal.ofReal c1 * ENNReal.ofReal c2 * ENNReal.ofReal ((3 : ℝ) ^ N) *
              ENNReal.ofReal 8 * ENNReal.ofReal X * Eg by ring]
        rw [← ENNReal.ofReal_mul hc10.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (216 * (N : ℝ) ^ (3 / p - 2)) * Eg := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hN0 : (0 : ℝ) < N := by linarith
        have e3 : c2 * (3 : ℝ) ^ N = 27 := by
          rw [hc2, show N = (N - 3) + 3 by omega, pow_add]
          rw [show N - 3 + 3 - 3 = N - 3 by omega]
          field_simp
          norm_num
        have eX : (N : ℝ) ^ (3 / p - 2) = X / (N : ℝ) ^ 2 := by
          rw [Real.rpow_sub hN0, hX, Real.rpow_two]
        rw [eX]
        apply le_of_eq

        calc c1 * c2 * (3 : ℝ) ^ N * 8 * X = c1 * (c2 * (3 : ℝ) ^ N) * 8 * X := by ring
          _ = 216 * (X / (N : ℝ) ^ 2) := by rw [e3, hc1]; ring

#print axioms nonident_triple
end KineticRiesz.Pro.Class.Triple
