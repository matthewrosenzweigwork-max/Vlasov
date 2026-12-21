module
public import KineticRiesz.Impl.LaneB.LemStatsB
public import KineticRiesz.Pro.MainCMidSum

/-! Lemma stats (b), with arbitrary retained labels and the original
denominator. The proof follows Impl/LaneB/LemStatsB, applying nonident to
a symmetrized kernel multiplied by the indicator of two retained indices. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneB.LemStats
namespace KineticRiesz.Pro.MainC

theorem pairAggr_nonident {d N : ℕ} (hN : 2 ≤ N)
    (I : Finset (Fin N)) (b : Phase d → Phase d → ℝ) :
    (fun z : Config d N => pairAggr I (fun i j => b (z i) (z j))) =
    ustatNonident (fun i k => symK (if i ∈ I ∧ k ∈ I then (N:ℝ) / (N-1) else 0) b)
      (fun i (z : Config d N) => z i) := by
  funext z
  let F := fun q : Fin N × Fin N => if q.1 ∈ I ∧ q.2 ∈ I then b (z q.1) (z q.2) else 0
  have he : pairAggr I (fun i j => b (z i) (z j)) =
      ((N:ℝ)-1)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N => q.1 ≠ q.2), F q := by
    unfold pairAggr
    congr 1
    simp only [Finset.sum_filter, F, Fintype.sum_prod_type]
    have hI : I = Finset.univ.filter (fun j => j ∈ I) := by ext j; simp
    conv_lhs => rw [hI]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · simp only [hi, true_and, ite_true]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ I <;> simp [hj,ne_comm]
    · simp [hi]
  rw [he,sum_ne_eq_sum_lt]
  unfold ustatNonident
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hpos : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h1 : (N:ℝ)-1 ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  by_cases hi : q.1 ∈ I <;> by_cases hj : q.2 ∈ I <;> simp [F,symK,hi,hj]
  field_simp

theorem deleted_moment {d : ℕ} :
    ∀ j : ℕ, Even j → 2 ≤ j → ∃ C_j : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ (I : Finset (Fin N)) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (b : Phase d → Phase d → ℝ), IsCentered μ μ b →
      eLpNorm (fun z : Config d N => pairAggr I (fun i k => b (z i) (z k))) j (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal C_j * (eLpNorm (Function.uncurry b) 2 (μ.prod μ) +
          ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
            max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
              (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ) +
          ENNReal.ofReal ((N : ℝ)⁻¹) * eLpNorm (Function.uncurry b) ∞ (μ.prod μ)) := by
  intro j hj hj2
  set K : ℝ := 1 + Real.sqrt (2 * j) + j with hK
  refine ⟨48 * j * 4 * K, fun N hN2 I μ _ b hb => ?_⟩
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  set c : ℝ := (N : ℝ) / ((N : ℝ) - 1) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hc2 : c ≤ 2 := by rw [hc, div_le_iff₀ (by linarith)]; linarith
  have hc2' : ENNReal.ofReal c ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hc2
  have hbm : AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) := hb.1.1
  set β := eLpNorm (Function.uncurry b) 2 (μ.prod μ)
  set dd := max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
    (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ)
  set mm := eLpNorm (Function.uncurry b) ∞ (μ.prod μ)
  -- apply eq:nonident
  have hind : iIndepFun (fun i (z : Config d N) => z i) (Measure.pi fun _ : Fin N => μ) := by
    have h := iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ => (id : Phase d → Phase d))
      (fun _ => aemeasurable_id)
    simpa using h
  let a₀ := fun i k => if i ∈ I ∧ k ∈ I then c else 0
  have hmain := KineticRiesz.Impl.LemMom.nonident (Measure.pi fun _ : Fin N => μ) N
    (fun i (z : Config d N) => z i) (fun _ => μ) (fun i k => symK (a₀ i k) b)
    (fun i => measurable_pi_apply i)
    hind
    (fun i => (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq)
    (fun i k _ => symK_centered hb (a₀ i k)) j hj hj2
  rw [← pairAggr_nonident hN2 I b] at hmain
  refine hmain.trans ?_
  set Bk := kernelB (fun _ : Fin N => μ) (fun i k => symK (a₀ i k) b)
  set Lk := kernelL (fun _ : Fin N => μ) (fun i k => symK (a₀ i k) b)
  set Mk := kernelM (fun _ : Fin N => μ) (fun i k => symK (a₀ i k) b)
  have hB : Bk ≤ 4 * β := le_trans (b := kernelB (fun _ : Fin N => μ)
      (fun _ _ => symK c b)) (by
    unfold Bk kernelB
    refine iSup_mono fun i => iSup_mono fun k => iSup_mono fun _ => ?_
    unfold a₀
    dsimp only
    split
    · exact le_rfl
    · rw [show symK 0 b = 0 from by funext x y; simp [symK]]
      simp [Function.uncurry_def]) ((kernelB_symK_le hbm hc0).trans (by
    calc ENNReal.ofReal c * (2 * β) ≤ 2 * (2 * β) := by gcongr
      _ = 4 * β := by rw [← mul_assoc]; norm_num))
  have hL : Lk ≤ 4 * dd := le_trans (b := kernelL (fun _ : Fin N => μ)
      (fun _ _ => symK c b)) (by
    unfold Lk kernelL
    refine iSup_mono fun i => iSup_mono fun k => iSup_mono fun _ => ?_
    unfold a₀
    dsimp only
    split
    · exact le_rfl
    · rw [show symK 0 b = 0 from by funext x y; simp [symK]]
      simp [Function.uncurry_def]) ((kernelL_symK_le b hc0).trans (by
    calc ENNReal.ofReal c * (2 * dd) ≤ 2 * (2 * dd) := by gcongr
      _ = 4 * dd := by rw [← mul_assoc]; norm_num))
  have hM : Mk ≤ 4 * mm := le_trans (b := kernelM (fun _ : Fin N => μ)
      (fun _ _ => symK c b)) (by
    unfold Mk kernelM
    refine iSup_mono fun i => iSup_mono fun k => iSup_mono fun _ => ?_
    unfold a₀
    dsimp only
    split
    · exact le_rfl
    · rw [show symK 0 b = 0 from by funext x y; simp [symK]]
      simp [Function.uncurry_def]) ((kernelM_symK_le hbm hc0).trans (by
    calc ENNReal.ofReal c * (2 * mm) ≤ 2 * (2 * mm) := by gcongr
      _ = 4 * mm := by rw [← mul_assoc]; norm_num))
  -- rewrite the bracket as a sum of squares
  have hNpos : (0 : ℝ) < N := by linarith
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * j)) * ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ)))
  set e : ℝ≥0∞ := ENNReal.ofReal (j : ℝ) * ENNReal.ofReal ((N : ℝ)⁻¹)
  have hinvN : ENNReal.ofReal ((N : ℝ)⁻¹) = (N : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  have hhalf : ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hNpos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hNpos.le]
    norm_num
    rw [Real.rpow_neg_one, hinvN]
  have ha2 : a ^ 2 = 2 * j * (N : ℝ≥0∞)⁻¹ := by
    rw [mul_pow, hhalf, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    simp
  have he2 : e ^ 2 = (j : ℝ≥0∞) ^ 2 * ((N : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [mul_pow, hinvN, ENNReal.ofReal_natCast, ENNReal.inv_pow]
  have hS : Bk ^ 2 + 2 * j * Lk ^ 2 / N + (j : ℝ≥0∞) ^ 2 * Mk ^ 2 / N ^ 2 =
      Bk ^ 2 + (a * Lk) ^ 2 + (e * Mk) ^ 2 := by
    rw [mul_pow a, mul_pow e, ha2, he2, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hS]
  have hsq := sqrt_sum_sq_le Bk (a * Lk) (e * Mk)
  set KE := ENNReal.ofReal K
  have hK1 : (1 : ℝ≥0∞) ≤ KE := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal (by
      rw [hK]; linarith [Real.sqrt_nonneg (2 * (j : ℝ)), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hKs : ENNReal.ofReal (Real.sqrt (2 * j)) ≤ KE :=
    ENNReal.ofReal_le_ofReal (by rw [hK]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hKj : ENNReal.ofReal (j : ℝ) ≤ KE :=
    ENNReal.ofReal_le_ofReal (by rw [hK]; linarith [Real.sqrt_nonneg (2 * (j : ℝ))])
  have hT : Bk + a * Lk + e * Mk ≤ 4 * KE * (β + ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd +
      ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by
    have t1 : Bk ≤ 4 * KE * β := hB.trans (by
      calc 4 * β = 4 * 1 * β := by ring
        _ ≤ 4 * KE * β := by gcongr)
    have t2 : a * Lk ≤ 4 * KE * (ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd) := by
      calc a * Lk ≤ a * (4 * dd) := by gcongr
        _ = 4 * ENNReal.ofReal (Real.sqrt (2 * j)) *
              (ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd) := by ring
        _ ≤ 4 * KE * (ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd) := by gcongr
    have t3 : e * Mk ≤ 4 * KE * (ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by
      calc e * Mk ≤ e * (4 * mm) := by gcongr
        _ = 4 * ENNReal.ofReal (j : ℝ) * (ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by ring
        _ ≤ 4 * KE * (ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by gcongr
    calc Bk + a * Lk + e * Mk ≤ 4 * KE * β +
          4 * KE * (ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd) +
          4 * KE * (ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by gcongr
      _ = _ := by ring
  calc ENNReal.ofReal (48 * j) * (Bk ^ 2 + (a * Lk) ^ 2 + (e * Mk) ^ 2) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (48 * j) * (4 * KE * (β + ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd +
          ENNReal.ofReal ((N : ℝ)⁻¹) * mm)) := by gcongr; exact hsq.trans hT
    _ = ENNReal.ofReal (48 * j * 4 * K) * (β + ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * dd +
          ENNReal.ofReal ((N : ℝ)⁻¹) * mm) := by
        have hK0 : 0 ≤ K := by rw [hK]; positivity
        have e1 : ENNReal.ofReal (48 * j * 4 * K) = ENNReal.ofReal (48 * j) * 4 * KE := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 48 * j * 4),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 48 * j)]
          simp [KE]
        rw [e1]
        ring

#print axioms deleted_moment
end KineticRiesz.Pro.MainC
