module
public import KineticRiesz.Impl.LaneB.LemStatsA
public import KineticRiesz.Pro.MainCDeletedMoment

/-! The orthogonality proof in Impl/LaneB/LemStatsA still works
after arbitrary deletions. Only the number of diagonal terms decreases. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneB.LemStats
namespace KineticRiesz.Pro.MainC


theorem deleted_second {d N : ℕ} (hN2 : 2 ≤ N) (I : Finset (Fin N)) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (b : Phase d → Phase d → ℝ) (hb : IsCentered μ μ b) :
    eLpNorm ((fun z : Config d N => pairAggr I (fun i k => b (z i) (z k)))) 2 (Measure.pi fun _ : Fin N => μ) ≤
      2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ) := by
  classical
  by_cases htop : eLpNorm (Function.uncurry b) 2 (μ.prod μ) = ∞
  · rw [htop]; simp
  set P := Measure.pi fun _ : Fin N => μ with hP
  have hbm : AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) := hb.1.1
  have hb2 : MemLp (Function.uncurry b) 2 (μ.prod μ) := lt_top_iff_ne_top.2 htop
  have hbs2 : MemLp (Function.uncurry b ∘ Prod.swap) 2 (μ.prod μ) :=
    hb2.comp_measurePreserving Measure.measurePreserving_swap
  set t : Phase d → Phase d → ℝ := fun x y => b x y + b y x with ht_def
  have ht : IsCentered μ μ t := by
    have h := symK_centered hb 1
    unfold symK at h
    simpa only [one_mul] using h
  have htu : Function.uncurry t = Function.uncurry b + Function.uncurry b ∘ Prod.swap := by
    funext q; rfl
  have ht2 : MemLp (Function.uncurry t) 2 (μ.prod μ) := by rw [htu]; exact hb2.add hbs2
  let D := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  let S := D.filter (fun p => p.1 ∈ I ∧ p.2 ∈ I)
  have hsub : S ⊆ D := Finset.filter_subset _ _
  have hlt (p) (hp : p ∈ S) : p.1 < p.2 := (Finset.mem_filter.mp (hsub hp)).2
  set X : Fin N × Fin N → Config d N → ℝ := fun p z => t (z p.1) (z p.2) with hX
  have hne : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp => (hlt p hp).ne
  have hU : (fun z : Config d N => pairAggr I (fun i k => b (z i) (z k))) = fun z => ((N : ℝ) - 1)⁻¹ * ∑ p ∈ S, X p z := by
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
    congr 1
    unfold S
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hi : q.1 ∈ I <;> by_cases hj : q.2 ∈ I <;> simp [F,hX,ht_def,hi,hj]
  have hXm : ∀ p ∈ S, MemLp (X p) 2 P := fun p hp =>
    ht2.comp_measurePreserving (measurePreserving_pair μ (hne p hp))
  -- orthogonality
  have horth : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∫ z, X p z * X q z ∂P = 0 := by
    intro p hp q hq hpq
    have hint : Integrable (fun z => X p z * X q z) P := (hXm p hp).integrable_mul (hXm q hq)
    have hp12 := hne p hp
    by_cases h1 : p.1 ≠ q.1 ∧ p.1 ≠ q.2
    · refine integral_mul_eq_zero_of_centered (fun _ : Fin N => μ) p.1 hint ?_ ?_
      · intro z x
        simp only [hX, Function.update_of_ne (Ne.symm h1.1), Function.update_of_ne (Ne.symm h1.2)]
      · filter_upwards [ae_coord μ p.2 ht.2.2] with z hz
        simp only [hX, Function.update_self, Function.update_of_ne (Ne.symm hp12)]
        exact hz
    by_cases h2 : p.2 ≠ q.1 ∧ p.2 ≠ q.2
    · refine integral_mul_eq_zero_of_centered (fun _ : Fin N => μ) p.2 hint ?_ ?_
      · intro z x
        simp only [hX, Function.update_of_ne (Ne.symm h2.1), Function.update_of_ne (Ne.symm h2.2)]
      · filter_upwards [ae_coord μ p.1 ht.2.1] with z hz
        simp only [hX, Function.update_self, Function.update_of_ne hp12]
        exact hz
    exfalso
    have hpl := (hlt p hp)
    have hql := (hlt q hq)
    apply hpq
    simp only [not_and_or, not_not] at h1 h2
    rw [Fin.lt_def] at hpl hql
    have e1 : p.1 = q.1 := by
      rcases h1 with h | h
      · exact h
      · rcases h2 with h' | h'
        · exfalso; rw [Fin.ext_iff] at h h'; omega
        · exfalso; rw [Fin.ext_iff] at h h'; omega
    have e2 : p.2 = q.2 := by
      rcases h2 with h' | h'
      · exfalso; rw [Fin.ext_iff] at e1 h'; omega
      · exact h'
    exact Prod.ext e1 e2
  -- diagonal terms
  have hdiag : ∀ p ∈ S, ∫ z, X p z * X p z ∂P =
      ∫ q, Function.uncurry t q * Function.uncurry t q ∂(μ.prod μ) := by
    intro p hp
    have hmp := measurePreserving_pair μ (hne p hp)
    have h := integral_map (μ := P) hmp.measurable.aemeasurable
      (f := fun q => Function.uncurry t q * Function.uncurry t q)
      (by rw [hmp.map_eq]; exact (ht2.integrable_mul ht2).aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h.symm
  set T2 := ∫ q, Function.uncurry t q * Function.uncurry t q ∂(μ.prod μ) with hT2
  set B2 := ∫ q, Function.uncurry b q * Function.uncurry b q ∂(μ.prod μ) with hB2
  have hB2n : 0 ≤ B2 := integral_nonneg fun q => mul_self_nonneg _
  have hT2le : T2 ≤ 4 * B2 := by
    have hbb : Integrable (fun q => Function.uncurry b q * Function.uncurry b q) (μ.prod μ) :=
      hb2.integrable_mul hb2
    have hss : Integrable (fun q => (Function.uncurry b ∘ Prod.swap) q *
        (Function.uncurry b ∘ Prod.swap) q) (μ.prod μ) := hbs2.integrable_mul hbs2
    have hsw : ∫ q, (Function.uncurry b ∘ Prod.swap) q * (Function.uncurry b ∘ Prod.swap) q
        ∂(μ.prod μ) = B2 :=
      Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun q => Function.uncurry b q * Function.uncurry b q)
    calc T2 ≤ ∫ q, (2 * (Function.uncurry b q * Function.uncurry b q) +
          2 * ((Function.uncurry b ∘ Prod.swap) q * (Function.uncurry b ∘ Prod.swap) q))
            ∂(μ.prod μ) := by
          refine integral_mono (ht2.integrable_mul ht2) ((hbb.const_mul 2).add (hss.const_mul 2))
            fun q => ?_
          simp only [htu, Pi.add_apply]
          nlinarith [sq_nonneg (Function.uncurry b q - (Function.uncurry b ∘ Prod.swap) q)]
      _ = 4 * B2 := by
          rw [integral_add (hbb.const_mul 2) (hss.const_mul 2), integral_const_mul,
            integral_const_mul, hsw]
          ring
  -- second moment of the sum
  have hsq : ∫ z, (∑ p ∈ S, X p z) ^ 2 ∂P = S.card * T2 := by
    have e : ∀ z, (∑ p ∈ S, X p z) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, X p z * X q z := by
      intro z; rw [sq, Finset.sum_mul_sum]
    simp_rw [e]
    rw [integral_finsetSum S (f := fun p z => ∑ q ∈ S, X p z * X q z) fun p hp =>
      integrable_finsetSum S fun q hq => (hXm p hp).integrable_mul (hXm q hq)]
    have e2 : ∀ p ∈ S, ∫ z, ∑ q ∈ S, X p z * X q z ∂P = T2 := by
      intro p hp
      rw [integral_finsetSum S (f := fun q z => X p z * X q z)
        fun q hq => (hXm p hp).integrable_mul (hXm q hq)]
      rw [Finset.sum_eq_single p (fun q hq hqp => horth p hp q hq (Ne.symm hqp))
        (fun h => absurd hp h)]
      exact hdiag p hp
    rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul]
  have hUm : MemLp ((fun z : Config d N => pairAggr I (fun i k => b (z i) (z k)))) 2 P := by
    rw [hU]
    exact (memLp_finsetSum S hXm).const_mul _
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hcard : (2 : ℝ) * S.card ≤ (N : ℝ) * N - N := by
    have hc : (S.card : ℝ) ≤ D.card := by exact_mod_cast Finset.card_le_card hsub
    refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    have h := two_mul_card_lt N
    have h' : ((2 * D.card : ℕ) : ℝ) = ((N * N - N : ℕ) : ℝ) := by rw [h]
    rw [Nat.cast_sub (Nat.le_mul_self N)] at h'
    push_cast at h'
    exact h'
  have hU2 : ∫ z, (fun z : Config d N => pairAggr I (fun i k => b (z i) (z k))) z ^ 2 ∂P ≤ 4 * B2 := by
    rw [hU]
    simp_rw [mul_pow]
    rw [integral_const_mul, hsq]
    have hT0 : 0 ≤ T2 := integral_nonneg fun q => mul_self_nonneg _
    have hN1 : (0 : ℝ) < N - 1 := by linarith
    have hcoef : ((N : ℝ) - 1)⁻¹ ^ 2 * S.card ≤ 1 := by
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    calc ((N : ℝ) - 1)⁻¹ ^ 2 * (S.card * T2) = (((N : ℝ) - 1)⁻¹ ^ 2 * S.card) * T2 := by ring
      _ ≤ 1 * T2 := by gcongr
      _ ≤ 4 * B2 := by linarith
  -- convert to `eLpNorm`
  have hsq_le : eLpNorm ((fun z : Config d N => pairAggr I (fun i k => b (z i) (z k)))) 2 P ^ 2 ≤
      (2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ)) ^ 2 := by
    rw [mul_pow, ← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hUm.aestronglyMeasurable,
      ← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hbm]
    have e : ∀ (ν : Measure (Config d N)) (f : Config d N → ℝ), MemLp f 2 ν →
        ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ x, f x ^ 2 ∂ν) := by
      intro ν f hf
      rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
        (Eventually.of_forall fun x => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have e' : ∫⁻ q, ‖Function.uncurry b q‖ₑ ^ 2 ∂(μ.prod μ) = ENNReal.ofReal B2 := by
      rw [show B2 = ∫ q, (Function.uncurry b * Function.uncurry b) q ∂(μ.prod μ) from rfl,
        ofReal_integral_eq_lintegral_ofReal (hb2.integrable_mul hb2)
        (Eventually.of_forall fun x => mul_self_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]; rfl
    rw [e P _ hUm, e', show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hU2
  have hroot : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    intro x; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [← hroot (eLpNorm ((fun z : Config d N => pairAggr I (fun i k => b (z i) (z k)))) 2 P), ← hroot (2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ))]
  exact ENNReal.rpow_le_rpow hsq_le (by norm_num)


#print axioms deleted_second
end KineticRiesz.Pro.MainC
