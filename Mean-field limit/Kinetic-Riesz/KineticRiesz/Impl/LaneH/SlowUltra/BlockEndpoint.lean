module
public import KineticRiesz.Impl.LaneH.SlowUltra.BlockCounting
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyBlockLimit
public import KineticRiesz.Impl.LaneH.SlowUltra.WeakEndpoints

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz InformationTheory
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d k : ℕ}

/-- All fixed blocks of a symmetric sequence are tight once their one-label
marginals converge narrowly. -/
theorem fixed_block_tight_of_eval_tendsto {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : ℕ → ProbabilityMeasure (Fin k → X))
    (μ : ProbabilityMeasure X) (h : ∀ i : Fin k, Tendsto (fun n => (P n).map (Function.eval i)) atTop (𝓝 μ)) :
    IsTightMeasureSet (Set.range fun n => ((P n : ProbabilityMeasure (Fin k → X)) : Measure (Fin k → X))) := by
  let S (i : Fin k) := Set.range (fun n => (P n).map (Function.eval i))
  have ht (i : Fin k) : IsTightMeasureSet (Set.range fun n => (P n : Measure (Fin k → X)).map (Function.eval i)) := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable X
    have hK : IsCompact (closure (S i)) :=
      (h i).isCompact_insert_range.of_isClosed_subset isClosed_closure
        (closure_minimal (subset_insert _ _) ((h i).isCompact_insert_range.isClosed))
    have he : {↑x | x ∈ S i} = Set.range (fun n => (P n : Measure (Fin k → X)).map (Function.eval i)) := by
      ext x
      constructor
      · rintro ⟨q,⟨n,rfl⟩,rfl⟩
        exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩
        exact ⟨(P n).map (Function.eval i),⟨n,rfl⟩,rfl⟩
    rw [← he]
    exact isTightMeasureSet_of_isCompact_closure hK
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  classical
  let δ : ℝ≥0∞ := ε / (k+1 : ℕ)
  have hδ : 0 < δ := ENNReal.div_pos hε.ne' (by simp)
  choose K hK hPm using (fun i => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (ht i) δ hδ)
  let G := Set.pi (univ : Set (Fin k)) K
  refine ⟨G,isCompact_univ_pi hK,?_⟩
  rintro _ ⟨n,rfl⟩
  have hU : Gᶜ = ⋃ i : Fin k, Function.eval i ⁻¹' (K i)ᶜ := by ext Z; simp [G,Set.mem_pi]
  rw [hU]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin k, δ := by
      exact Finset.sum_le_sum fun i _ => by
        rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl]
        exact hPm i _ (Set.mem_range_self n)
    _ = (k:ℝ≥0∞)*δ := by simp [nsmul_eq_mul]
    _ ≤ (k+1:ℝ≥0∞)*δ := by gcongr; exact le_self_add
    _ = ε := by
      change (k+1:ℝ≥0∞) * (ε / ((k+1:ℕ):ℝ≥0∞)) = ε
      rw [← Nat.cast_succ,mul_comm,ENNReal.div_mul_cancel (by simp) (by simp)]

theorem tendsto_div_block_ratio {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ≥0∞)⁻¹*(N:ℝ≥0∞)) atTop (𝓝 (k:ℝ≥0∞)) := by
  have hK : (0:ℝ) < k := by exact_mod_cast hk
  have hlo : Tendsto (fun N : ℕ => (1-(k:ℝ)/(N:ℝ))/(k:ℝ)) atTop (𝓝 (1/(k:ℝ))) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))
    simpa only [sub_zero] using h.div_const (k:ℝ)
  have hdiv : Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ)/(N:ℝ)) atTop (𝓝 (1/(k:ℝ))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have hn : (0:ℝ) < N := by exact_mod_cast hN
      have h₀ : ((N % k : ℕ):ℝ) + ((N / k : ℕ):ℝ)*(k:ℝ) = N := by exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.mod_add_div N k : N % k + (N / k) * k = N)
      have hm : ((N % k : ℕ):ℝ) < k := by exact_mod_cast Nat.mod_lt N hk
      have hm' : (N:ℝ)-(k:ℝ) ≤ ((N / k : ℕ):ℝ)*(k:ℝ) := by linarith
      apply (div_le_div_iff₀ hK hn).2
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
      exact hm'
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have hn : (0:ℝ) < N := by exact_mod_cast hN
      have h₀ : ((N / k : ℕ):ℝ)*(k:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N k
      rw [div_le_iff₀ hn]
      nlinarith [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 1/(k:ℝ) by positivity),div_mul_cancel₀ (1:ℝ) hK.ne']
  have hinv := hdiv.inv₀ (one_div_ne_zero hK.ne')
  have hh : Tendsto (fun N : ℕ => ENNReal.ofReal ((((N / k : ℕ):ℝ)/(N:ℝ))⁻¹)) atTop
      (𝓝 (k:ℝ≥0∞)) := by
    simpa only [inv_div,one_div,inv_inv,ENNReal.ofReal_natCast] using ENNReal.tendsto_ofReal hinv
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  have hq : 0 < N / k := Nat.div_pos hN hk
  rw [inv_div,ENNReal.ofReal_div_of_pos (by exact_mod_cast hq),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
    div_eq_mul_inv,mul_comm]

/-- Sharp disjoint-block bound with the exact floor, not a fixed loose multiple. -/
theorem block_entropy_eventually_le {P : (N : ℕ) → Measure (Config d N)}
    [∀ N, IsProbabilityMeasure (P N)] (hP : ∀ N, IsSymmetric (P N)) (hk : 0 < k)
    {f : Phase d → ℝ} (hf : IsProbDensity f)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hEnt : Tendsto (fun N : ℕ => (N:ℝ≥0∞)⁻¹ * klDiv (P N) (prodLaw f N)) atTop (𝓝 C))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ hkN : k ≤ N,
      klDiv (margLE k hkN (P N)) (prodLaw f k) ≤ (k:ℝ≥0∞)*C + ε := by
  have h := ENNReal.Tendsto.mul (tendsto_div_block_ratio hk) (Or.inr hC) hEnt (Or.inr (ENNReal.natCast_ne_top k))
  have hfC : (k:ℝ≥0∞)*C < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hC.lt_top
  have hδ : (k:ℝ≥0∞)*C < (k:ℝ≥0∞)*C + ε :=
    ENNReal.lt_add_right hfC.ne hε.ne'
  filter_upwards [eventually_ge_atTop k,h.eventually (eventually_lt_nhds hδ)] with N hN hn hkN
  have hq : 0 < N / k := Nat.div_pos hN hk
  have hB := div_times_block_kl_le (hP N) hf hkN
  have hq0 : (((N/k : ℕ):ℝ≥0∞)) ≠ 0 := by exact_mod_cast hq.ne'
  have hN0 : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (hk.trans_le hN).ne'
  let c : ℝ≥0∞ := ((N/k : ℕ):ℝ≥0∞)⁻¹
  calc
    _ = c * (((N/k : ℕ):ℝ≥0∞) * klDiv (margLE k hkN (P N)) (prodLaw f k)) := by
      dsimp only [c]
      rw [← mul_assoc,ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top _),one_mul]
    _ ≤ c * klDiv (P N) (prodLaw f N) := mul_le_mul_right hB _
    _ ≤ _ := by
      apply le_of_lt
      rw [mul_assoc, ← mul_assoc (N:ℝ≥0∞), ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _),
        one_mul] at hn
      exact hn

end KineticRiesz.Impl.LaneH.SlowUltra
