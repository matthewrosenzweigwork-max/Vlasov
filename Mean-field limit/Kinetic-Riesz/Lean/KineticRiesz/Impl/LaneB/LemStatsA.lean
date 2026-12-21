module

public import KineticRiesz.Impl.LaneB.LemStatsB

/-!
# lem:stats, clause (a), node S-a (lane B)

Source l.773, proof l.792-796: for canonical `b`, `‖𝒰(b)‖₂ ≤ 2‖b‖₂`. Terms in which an index occurs
only once integrate to zero (`integral_mul_eq_zero_of_centered`, via the measure-preserving map
`(z, x) ↦ update z m x`), so `E 𝒰(b)² = (N-1)⁻² ∑_{i<k} E (b_{ik} + b_{ki})² ≤ 2N/(N-1) ‖b‖₂²`.
Consumed by: lem:stats (a) directly, and by eq:tail (clause (c), the L¹ comparison step l.811-814).
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.LemStats

section upd

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
  (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

/-- Replacing one coordinate by an independent sample preserves the product law. -/
lemma measurePreserving_update (m : ι) :
    MeasurePreserving (fun w : (ι → E) × E => Function.update w.1 m w.2)
      ((Measure.pi μ).prod (μ m)) (Measure.pi μ) := by
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : (ι → E) × E => Function.update w.1 m w.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s m Set.univ)) ×ˢ s m := by
    ext ⟨z, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h m⟩
      by_cases hi : i = m
      · subst hi; simp
      · have := h i
        rw [Function.update_of_ne hi] at this
        rwa [Function.update_of_ne hi]
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = m
      · subst hi; simpa using h2
      · rw [Function.update_of_ne hi]
        have := h1 i
        rwa [Function.update_of_ne hi] at this
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ m),
    ← Finset.mul_prod_erase Finset.univ (fun i => μ i (Function.update s m Set.univ i))
      (Finset.mem_univ m)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Integrate out the coordinate `m` first. -/
lemma integral_eq_integral_update (m : ι) {F : (ι → E) → ℝ}
    (hF : Integrable F (Measure.pi μ)) :
    ∫ z, F z ∂Measure.pi μ = ∫ z, ∫ x, F (Function.update z m x) ∂μ m ∂Measure.pi μ := by
  have hmp := measurePreserving_update μ m
  have hFi : Integrable (fun w : (ι → E) × E => F (Function.update w.1 m w.2))
      ((Measure.pi μ).prod (μ m)) := hmp.integrable_comp_of_integrable hF
  rw [← integral_prod _ hFi]
  have h := integral_map (μ := (Measure.pi μ).prod (μ m)) hmp.measurable.aemeasurable (f := F)
    (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h

/-- A product in which the first factor is centered in a coordinate on which the second factor
does not depend has integral zero. -/
lemma integral_mul_eq_zero_of_centered (m : ι) {f g : (ι → E) → ℝ}
    (hfg : Integrable (fun z => f z * g z) (Measure.pi μ))
    (hg : ∀ z x, g (Function.update z m x) = g z)
    (hf : ∀ᵐ z ∂Measure.pi μ, ∫ x, f (Function.update z m x) ∂μ m = 0) :
    ∫ z, f z * g z ∂Measure.pi μ = 0 := by
  rw [integral_eq_integral_update μ m hfg]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf] with z hz
  simp only [hg, integral_mul_const, hz, zero_mul, Pi.zero_apply]

end upd

section pair

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

lemma iIndepFun_coord :
    iIndepFun (fun i (z : Fin N → E) => z i) (Measure.pi fun _ : Fin N => μ) := by
  have h := iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ => (id : E → E))
    (fun _ => aemeasurable_id)
  simpa using h

lemma measurePreserving_pair {i k : Fin N} (hik : i ≠ k) :
    MeasurePreserving (fun z : Fin N → E => (z i, z k)) (Measure.pi fun _ : Fin N => μ)
      (μ.prod μ) :=
  ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply k),
    KineticRiesz.Impl.LemMom.map_pair _ (fun i (z : Fin N → E) => z i) (fun _ => μ)
      (fun i => measurable_pi_apply i) (iIndepFun_coord μ)
      (fun i => (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq) hik⟩

lemma ae_coord (k : Fin N) {p : E → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin N => μ), p (z k) := by
  have hmp := measurePreserving_eval (fun _ : Fin N => μ) k
  rw [← hmp.map_eq] at h
  exact ae_of_ae_map hmp.measurable.aemeasurable h

end pair

lemma two_mul_card_lt (N : ℕ) :
    2 * ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)).card = N * N - N := by
  classical
  have h := sum_ne_eq_sum_lt (n := N) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hoff : (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2) =
      Finset.offDiag Finset.univ := by
    ext p; simp [Finset.mem_offDiag]
  rw [hoff, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h
  have h' : (((N * N - N : ℕ)) : ℝ) = ((2 * ((Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => p.1 < p.2)).card : ℕ) : ℝ) := by
    rw [h]; push_cast; ring
  exact_mod_cast h'.symm

/-- **lem:stats (a)**. -/
theorem lem_stats_a {d : ℕ} (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (b : Phase d → Phase d → ℝ) (hb : IsCentered μ μ b) :
    eLpNorm (ustat (N := N) b) 2 (Measure.pi fun _ : Fin N => μ) ≤
      2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ) := by
  classical
  rcases le_or_gt N 1 with hN1 | hN2
  · rw [ustat_eq_zero_of_le_one hN1]; simp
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
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2) with hS
  set X : Fin N × Fin N → Config d N → ℝ := fun p z => t (z p.1) (z p.2) with hX
  have hne : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp => (Finset.mem_filter.1 hp).2.ne
  have hU : ustat (N := N) b = fun z => ((N : ℝ) - 1)⁻¹ * ∑ p ∈ S, X p z := by
    funext z; unfold ustat; rw [sum_ne_eq_sum_lt]; rfl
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
    have hpl := (Finset.mem_filter.1 hp).2
    have hql := (Finset.mem_filter.1 hq).2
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
  have hUm : MemLp (ustat (N := N) b) 2 P := by
    rw [hU]
    exact (memLp_finsetSum S hXm).const_mul _
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hcard : (2 : ℝ) * S.card = (N : ℝ) * N - N := by
    have h := two_mul_card_lt N
    have h' : ((2 * S.card : ℕ) : ℝ) = ((N * N - N : ℕ) : ℝ) := by rw [h]
    rw [Nat.cast_sub (Nat.le_mul_self N)] at h'
    push_cast at h'
    exact h'
  have hU2 : ∫ z, ustat (N := N) b z ^ 2 ∂P ≤ 4 * B2 := by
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
  have hsq_le : eLpNorm (ustat (N := N) b) 2 P ^ 2 ≤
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
  rw [← hroot (eLpNorm (ustat (N := N) b) 2 P), ← hroot (2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ))]
  exact ENNReal.rpow_le_rpow hsq_le (by norm_num)

end KineticRiesz.Impl.LaneB.LemStats
