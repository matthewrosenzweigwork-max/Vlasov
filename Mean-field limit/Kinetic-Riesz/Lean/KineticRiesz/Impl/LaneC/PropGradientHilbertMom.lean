module

public import KineticRiesz.Impl.LaneB.LemStatsA

/-!
# prop:gradient G2 (c): moments of centered i.i.d. sums (generic)

* `integral_inner_eq_zero_of_centered`: vector form of `LemStats.integral_mul_eq_zero_of_centered`.
* `sum_centered_sq`: `E‖Σ_{k∈I} R(Z_k)‖² = |I| E‖R‖²` for centered bounded `R` (orthogonality).
* `offDiag_sum_sq_le`: degenerate `U`-statistic over `I`, `E(Σ_{k≠l} g(Z_k,Z_l))² ≤ 2|I|²G²`.
* `weighted_sum_sq_sq`: `E(∫ ω ‖Σ_{k∈I} F(·,Z_k)‖² dν)² ≤ 6|I|²V²`, via the Gram kernel
  `gram(y,y') = ∫ ω ⟪F(·,y),F(·,y')⟫` (centered in each variable, `|gram| ≤ V`) and the diagonal /
  off-diagonal split. Used for the `L⁴_I(ℋ)` clauses of G2 (source l.2423-2462).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

section Generic

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

theorem integral_inner_eq_zero_of_centered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (m : ι) {f g : (ι → X) → E}
    (hfg : Integrable (fun z => ⟪f z, g z⟫) (Measure.pi μ))
    (hg : ∀ z x, g (Function.update z m x) = g z)
    (hf : ∀ z, Integrable (fun x => f (Function.update z m x)) (μ m))
    (hf0 : ∀ z, ∫ x, f (Function.update z m x) ∂μ m = 0) :
    ∫ z, ⟪f z, g z⟫ ∂Measure.pi μ = 0 := by
  rw [KineticRiesz.Impl.LaneB.LemStats.integral_eq_integral_update μ m hfg]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
  show ∫ x, ⟪f (Function.update z m x), g (Function.update z m x)⟫ ∂μ m = 0
  simp only [hg]
  have e : (fun x => ⟪f (Function.update z m x), g z⟫) =
      fun x => ⟪g z, f (Function.update z m x)⟫ := funext fun x => real_inner_comm _ _
  rw [e, integral_inner (hf z), hf0 z, inner_zero_right]

theorem integral_comp_eval {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (k : Fin N)
    {G : X → ℝ} (hG : StronglyMeasurable G) :
    ∫ Z, G (Z k) ∂(Measure.pi fun _ : Fin N => μ) = ∫ y, G y ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin N => μ) k
  have h := integral_map (μ := Measure.pi fun _ : Fin N => μ) hmp.measurable.aemeasurable (f := G)
    (by rw [hmp.map_eq]; exact hG.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

/-- Orthogonality of a centered i.i.d. sum. -/
theorem sum_centered_sq {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] {R : X → E}
    (hRm : StronglyMeasurable R) {b : ℝ} (hRb : ∀ y, ‖R y‖ ≤ b) (hR0 : ∫ y, R y ∂μ = 0)
    (I : Finset (Fin N)) :
    ∫ Z, ‖∑ k ∈ I, R (Z k)‖ ^ 2 ∂(Measure.pi fun _ : Fin N => μ) =
      I.card * ∫ y, ‖R y‖ ^ 2 ∂μ := by
  classical
  set P : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ with hP
  have hRk : ∀ k : Fin N, StronglyMeasurable fun Z : Fin N → X => R (Z k) := fun k =>
    hRm.comp_measurable (measurable_pi_apply k)
  have hint : ∀ k l : Fin N, Integrable (fun Z : Fin N → X => ⟪R (Z k), R (Z l)⟫) P := fun k l =>
    Integrable.of_bound ((hRk k).inner (hRk l)).aestronglyMeasurable (b * b)
      (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hRb _) (hRb _) (norm_nonneg _) ((norm_nonneg _).trans (hRb (Z k)))))
  have hexp : ∀ Z : Fin N → X, ‖∑ k ∈ I, R (Z k)‖ ^ 2 =
      ∑ k ∈ I, ∑ l ∈ I, ⟪R (Z k), R (Z l)⟫ := fun Z => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun k _ => inner_sum _ _ _
  simp only [hexp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  have hoff : ∀ k l : Fin N, l ≠ k → ∫ Z, ⟪R (Z k), R (Z l)⟫ ∂P = 0 := fun k l hlk =>
    integral_inner_eq_zero_of_centered (fun _ : Fin N => μ) k (hint k l)
      (fun z x => by rw [Function.update_of_ne hlk])
      (fun z => by
        simp only [Function.update_self]
        exact Integrable.of_bound hRm.aestronglyMeasurable b (Filter.Eventually.of_forall hRb))
      (fun z => by simp only [Function.update_self]; exact hR0)
  have hdiag : ∀ k ∈ I, ∫ Z, ∑ l ∈ I, ⟪R (Z k), R (Z l)⟫ ∂P = ∫ y, ‖R y‖ ^ 2 ∂μ := fun k hk => by
    rw [integral_finsetSum _ fun l _ => hint k l,
      Finset.sum_eq_single k (fun l _ hlk => hoff k l hlk) (fun h => absurd hk h)]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_comp_eval μ k ((hRm.norm).pow 2)
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]

/-- Degenerate (canonical) `U`-statistic over `I`: `E(Σ_{k≠l∈I} g(Z_k,Z_l))² ≤ 2|I|²G²`. -/
theorem offDiag_sum_sq_le {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] {g : X → X → ℝ}
    (hgm : StronglyMeasurable (Function.uncurry g)) {G : ℝ} (hG : 0 ≤ G)
    (hgb : ∀ y y', |g y y'| ≤ G) (hg1 : ∀ y', ∫ y, g y y' ∂μ = 0) (hg2 : ∀ y, ∫ y', g y y' ∂μ = 0)
    (I : Finset (Fin N)) :
    ∫ Z, (∑ p ∈ I.offDiag, g (Z p.1) (Z p.2)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤
      2 * (I.card : ℝ) ^ 2 * G ^ 2 := by
  classical
  set P : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ with hP
  have hYm : ∀ p : Fin N × Fin N, StronglyMeasurable fun Z : Fin N → X => g (Z p.1) (Z p.2) :=
    fun p => (hgm.comp_measurable ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)) :
      StronglyMeasurable (Function.uncurry g ∘ fun Z : Fin N → X => (Z p.1, Z p.2)))
  have hYY : ∀ p q : Fin N × Fin N, ∀ Z : Fin N → X,
      ‖g (Z p.1) (Z p.2) * g (Z q.1) (Z q.2)‖ ≤ G * G := fun p q Z => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hgb _ _) (hgb _ _) (abs_nonneg _) hG
  have hint : ∀ p q : Fin N × Fin N,
      Integrable (fun Z : Fin N → X => g (Z p.1) (Z p.2) * g (Z q.1) (Z q.2)) P := fun p q =>
    Integrable.of_bound ((hYm p).mul (hYm q)).aestronglyMeasurable (G * G)
      (Filter.Eventually.of_forall (hYY p q))
  have hle : ∀ p q : Fin N × Fin N, ∫ Z, g (Z p.1) (Z p.2) * g (Z q.1) (Z q.2) ∂P ≤ G * G :=
    fun p q => by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_const (G * G))
        (Filter.Eventually.of_forall (hYY p q))).trans (le_of_eq ?_)
      simp
  have hzero : ∀ p ∈ I.offDiag, ∀ q ∈ I.offDiag, q ≠ p → q ≠ p.swap →
      ∫ Z, g (Z p.1) (Z p.2) * g (Z q.1) (Z q.2) ∂P = 0 := by
    intro p hp q hq hqp hqs
    have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
    have hq' : q.1 ≠ q.2 := (Finset.mem_offDiag.1 hq).2.2
    have key : (p.1 ≠ q.1 ∧ p.1 ≠ q.2) ∨ (p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
      by_contra hc
      simp only [not_or, not_and_or, not_not] at hc
      obtain ⟨h1 | h1, h2 | h2⟩ := hc
      · exact hp' (h1.trans h2.symm)
      · exact hqp (Prod.ext h1.symm h2.symm)
      · exact hqs (Prod.ext h2.symm h1.symm)
      · exact hp' (h1.trans h2.symm)
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine KineticRiesz.Impl.LaneB.LemStats.integral_mul_eq_zero_of_centered
        (fun _ : Fin N => μ) p.1 (hint p q) (fun z x => ?_) (Filter.Eventually.of_forall fun z => ?_)
      · rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
      · simp only [Function.update_self, Function.update_of_ne (Ne.symm hp')]
        exact hg1 _
    · refine KineticRiesz.Impl.LaneB.LemStats.integral_mul_eq_zero_of_centered
        (fun _ : Fin N => μ) p.2 (hint p q) (fun z x => ?_) (Filter.Eventually.of_forall fun z => ?_)
      · rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
      · simp only [Function.update_self, Function.update_of_ne hp']
        exact hg2 _
  have hrow : ∀ p ∈ I.offDiag,
      ∑ q ∈ I.offDiag, ∫ Z, g (Z p.1) (Z p.2) * g (Z q.1) (Z q.2) ∂P ≤ 2 * (G * G) := by
    intro p hp
    calc ∑ q ∈ I.offDiag, ∫ Z, g (Z p.1) (Z p.2) * g (Z q.1) (Z q.2) ∂P
        ≤ ∑ q ∈ I.offDiag, (if q = p ∨ q = p.swap then G * G else 0) := by
          refine Finset.sum_le_sum fun q hq => ?_
          split_ifs with hc
          · exact hle p q
          · rw [not_or] at hc
            exact le_of_eq (hzero p hp q hq hc.1 hc.2)
      _ = ((I.offDiag.filter fun q => q = p ∨ q = p.swap).card : ℝ) * (G * G) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (G * G) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hG hG)
          have hsub : (I.offDiag.filter fun q => q = p ∨ q = p.swap) ⊆ {p, p.swap} := fun q hq => by
            rcases (Finset.mem_filter.1 hq).2 with h | h <;> simp [h]
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
  have hexp : ∀ Z : Fin N → X, (∑ p ∈ I.offDiag, g (Z p.1) (Z p.2)) ^ 2 =
      ∑ p ∈ I.offDiag, ∑ q ∈ I.offDiag, g (Z p.1) (Z p.2) * g (Z q.1) (Z q.2) := fun Z => by
    rw [sq, Finset.sum_mul_sum]
  simp only [hexp]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  calc ∑ p ∈ I.offDiag, ∫ Z, ∑ q ∈ I.offDiag, g (Z p.1) (Z p.2) * g (Z q.1) (Z q.2) ∂P
      ≤ ∑ p ∈ I.offDiag, 2 * (G * G) := Finset.sum_le_sum fun p hp => by
        rw [integral_finsetSum _ fun q _ => hint p q]; exact hrow p hp
    _ = (I.offDiag.card : ℝ) * (2 * (G * G)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (I.card : ℝ) ^ 2 * (2 * (G * G)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : I.offDiag.card ≤ I.card ^ 2 := by
          rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
        exact_mod_cast this
    _ = 2 * (I.card : ℝ) ^ 2 * G ^ 2 := by ring

section Weighted

variable {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure X) [SFinite ν]
  {ω : X → ℝ} {F : X → X → E}

/-- The Gram kernel `g(y,y') = ∫ ω ⟪F(·,y), F(·,y')⟫ dν`. -/
def gram (ν : Measure X) (ω : X → ℝ) (F : X → X → E) (y y' : X) : ℝ :=
  ∫ z, ω z * ⟪F z y, F z y'⟫ ∂ν

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem sm_fst_slice (hFm : StronglyMeasurable (Function.uncurry F)) (y : X) :
    StronglyMeasurable fun z => F z y :=
  (hFm.comp_measurable (measurable_id.prodMk measurable_const) :
    StronglyMeasurable (Function.uncurry F ∘ fun z : X => (z, y)))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem sm_snd_slice (hFm : StronglyMeasurable (Function.uncurry F)) (z : X) :
    StronglyMeasurable fun y => F z y :=
  (hFm.comp_measurable (measurable_const.prodMk measurable_id) :
    StronglyMeasurable (Function.uncurry F ∘ fun y : X => (z, y)))

omit [SFinite ν] [CompleteSpace E] in
theorem gram_integrable (hω0 : ∀ z, 0 ≤ ω z) (hωm : Measurable ω) (hωi : Integrable ω ν)
    (hFm : StronglyMeasurable (Function.uncurry F)) {b : ℝ} (hFb : ∀ z y, ‖F z y‖ ≤ b)
    (y y' : X) : Integrable (fun z => ω z * ⟪F z y, F z y'⟫) ν := by
  refine (hωi.mul_const (b * b)).mono'
    (hωm.stronglyMeasurable.mul ((sm_fst_slice hFm y).inner (sm_fst_slice hFm y'))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hb : 0 ≤ b := (norm_nonneg _).trans (hFb z y)
  rw [norm_mul, Real.norm_of_nonneg (hω0 z)]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (hFb _ _) (hFb _ _) (norm_nonneg _) hb)) (hω0 z)

omit [SFinite ν] [CompleteSpace E] in
theorem gram_abs_le (hω0 : ∀ z, 0 ≤ ω z) (hωm : Measurable ω) (hωi : Integrable ω ν)
    (hFm : StronglyMeasurable (Function.uncurry F)) {b : ℝ} (hFb : ∀ z y, ‖F z y‖ ≤ b) {V : ℝ}
    (hV : ∀ y, ∫ z, ω z * ‖F z y‖ ^ 2 ∂ν ≤ V) (y y' : X) : |gram ν ω F y y'| ≤ V := by
  have hsq : ∀ y, Integrable (fun z => ω z * ‖F z y‖ ^ 2) ν := fun y => by
    have h := gram_integrable ν hω0 hωm hωi hFm hFb y y
    simpa only [real_inner_self_eq_norm_sq] using h
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((hsq y).div_const 2).add ((hsq y').div_const 2))
    (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · rw [norm_mul, Real.norm_of_nonneg (hω0 z)]
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (F z y) (F z y')
    have h2 : ‖F z y‖ * ‖F z y'‖ ≤ ‖F z y‖ ^ 2 / 2 + ‖F z y'‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg (‖F z y‖ - ‖F z y'‖)]
    calc ω z * ‖⟪F z y, F z y'⟫‖ ≤ ω z * (‖F z y‖ ^ 2 / 2 + ‖F z y'‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (hω0 z)
      _ = ω z * ‖F z y‖ ^ 2 / 2 + ω z * ‖F z y'‖ ^ 2 / 2 := by ring
  · show ∫ z, (ω z * ‖F z y‖ ^ 2 / 2 + ω z * ‖F z y'‖ ^ 2 / 2) ∂ν ≤ V
    rw [integral_add ((hsq y).div_const 2) ((hsq y').div_const 2), integral_div, integral_div]
    linarith [hV y, hV y']

theorem gram_centered (hω0 : ∀ z, 0 ≤ ω z) (hωm : Measurable ω) (hωi : Integrable ω ν)
    (hFm : StronglyMeasurable (Function.uncurry F)) {b : ℝ} (hFb : ∀ z y, ‖F z y‖ ≤ b)
    (hF0 : ∀ z, ∫ y, F z y ∂μ = 0) (y : X) : ∫ y', gram ν ω F y y' ∂μ = 0 := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hFb y y)
  unfold gram
  have hint : Integrable (Function.uncurry fun y' z => ω z * ⟪F z y, F z y'⟫) (μ.prod ν) := by
    refine ((integrable_const (1 : ℝ)).mul_prod (hωi.mul_const (b * b))).mono' ?_
      (Filter.Eventually.of_forall fun q => ?_)
    · have h1 : StronglyMeasurable fun q : X × X => ω q.2 := (hωm.comp measurable_snd).stronglyMeasurable
      have h2 : StronglyMeasurable fun q : X × X => F q.2 y :=
        (sm_fst_slice hFm y).comp_measurable measurable_snd
      have h3 : StronglyMeasurable fun q : X × X => F q.2 q.1 :=
        (hFm.comp_measurable (measurable_snd.prodMk measurable_fst) :
          StronglyMeasurable (Function.uncurry F ∘ fun q : X × X => (q.2, q.1)))
      exact (h1.mul (h2.inner h3)).aestronglyMeasurable
    · show ‖ω q.2 * ⟪F q.2 y, F q.2 q.1⟫‖ ≤ 1 * (ω q.2 * (b * b))
      rw [one_mul, norm_mul, Real.norm_of_nonneg (hω0 _)]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul (hFb _ _) (hFb _ _) (norm_nonneg _) hb)) (hω0 _)
  rw [integral_integral_swap hint]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
  show ∫ y', ω z * ⟪F z y, F z y'⟫ ∂μ = 0
  rw [integral_const_mul, integral_inner (Integrable.of_bound (sm_snd_slice hFm z).aestronglyMeasurable b
    (Filter.Eventually.of_forall fun y' => hFb z y')), hF0 z, inner_zero_right, mul_zero]

omit [CompleteSpace E] in
theorem gram_sm (hωm : Measurable ω) (hFm : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable (Function.uncurry (gram ν ω F)) := by
  have h1 : StronglyMeasurable fun q : (X × X) × X => ω q.2 := (hωm.comp measurable_snd).stronglyMeasurable
  have h2 : StronglyMeasurable fun q : (X × X) × X => F q.2 q.1.1 :=
    (hFm.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) :
      StronglyMeasurable (Function.uncurry F ∘ fun q : (X × X) × X => (q.2, q.1.1)))
  have h3 : StronglyMeasurable fun q : (X × X) × X => F q.2 q.1.2 :=
    (hFm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) :
      StronglyMeasurable (Function.uncurry F ∘ fun q : (X × X) × X => (q.2, q.1.2)))
  exact (h1.mul (h2.inner h3)).integral_prod_right' (ν := ν)

omit [SFinite ν] [CompleteSpace E] in
/-- The weighted second moment as a Gram sum. -/
theorem weighted_sq_eq_gram (hω0 : ∀ z, 0 ≤ ω z) (hωm : Measurable ω) (hωi : Integrable ω ν)
    (hFm : StronglyMeasurable (Function.uncurry F)) {b : ℝ} (hFb : ∀ z y, ‖F z y‖ ≤ b)
    (I : Finset (Fin N)) (Z : Fin N → X) :
    ∫ z, ω z * ‖∑ k ∈ I, F z (Z k)‖ ^ 2 ∂ν = ∑ p ∈ I ×ˢ I, gram ν ω F (Z p.1) (Z p.2) := by
  have hexp : ∀ z, ω z * ‖∑ k ∈ I, F z (Z k)‖ ^ 2 =
      ∑ p ∈ I ×ˢ I, ω z * ⟪F z (Z p.1), F z (Z p.2)⟫ := fun z => by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [inner_sum, Finset.mul_sum]
  simp only [hexp]
  rw [integral_finsetSum _ fun p _ => gram_integrable ν hω0 hωm hωi hFm hFb _ _]
  rfl

/-- **G2 (c), fourth moment**: `E(∫ ω ‖Σ_{k∈I} F(·,Z_k)‖²)² ≤ 6 |I|² V²`. -/
theorem weighted_sum_sq_sq (hω0 : ∀ z, 0 ≤ ω z) (hωm : Measurable ω) (hωi : Integrable ω ν)
    (hFm : StronglyMeasurable (Function.uncurry F)) {b : ℝ} (hFb : ∀ z y, ‖F z y‖ ≤ b)
    (hF0 : ∀ z, ∫ y, F z y ∂μ = 0) {V : ℝ} (hV : ∀ y, ∫ z, ω z * ‖F z y‖ ^ 2 ∂ν ≤ V)
    (I : Finset (Fin N)) :
    ∫⁻ Z, (∫⁻ z, ‖∑ k ∈ I, F z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (ω z) ∂ν) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤ ENNReal.ofReal (6 * (I.card : ℝ) ^ 2 * V ^ 2) := by
  classical
  set P : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ with hP
  set g := gram ν ω F with hg
  have hgb := gram_abs_le ν hω0 hωm hωi hFm hFb hV
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hgb (Classical.arbitrary X) (Classical.arbitrary X))
  have hgm := gram_sm ν hωm hFm
  have hpm : ∀ p : Fin N × Fin N, Measurable fun Z : Fin N → X => g (Z p.1) (Z p.2) := fun p =>
    (hgm.comp_measurable ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)) :
      StronglyMeasurable (Function.uncurry g ∘ fun Z : Fin N → X => (Z p.1, Z p.2))).measurable
  -- inner lintegral
  have hS : ∀ Z : Fin N → X, ∫⁻ z, ‖∑ k ∈ I, F z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (ω z) ∂ν =
      ENNReal.ofReal (∑ p ∈ I ×ˢ I, g (Z p.1) (Z p.2)) := fun Z => by
    have hint : Integrable (fun z => ω z * ‖∑ k ∈ I, F z (Z k)‖ ^ 2) ν := by
      refine (hωi.mul_const (((I.card : ℝ) * b) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (hωm.stronglyMeasurable.mul (((Finset.stronglyMeasurable_fun_sum I fun k _ =>
          sm_fst_slice hFm (Z k)).norm).pow 2) :
            StronglyMeasurable fun z => ω z * ‖∑ k ∈ I, F z (Z k)‖ ^ 2).aestronglyMeasurable
      · have hb : 0 ≤ b := (norm_nonneg _).trans (hFb z z)
        have hn : ‖∑ k ∈ I, F z (Z k)‖ ≤ (I.card : ℝ) * b :=
          (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun k _ => hFb z (Z k)).trans
            (le_of_eq (nsmul_eq_mul _ _)))
        rw [norm_mul, Real.norm_of_nonneg (hω0 z), Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (hω0 z)
    rw [← weighted_sq_eq_gram ν hω0 hωm hωi hFm hFb I Z,
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z => mul_nonneg (hω0 z) (sq_nonneg _))]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (hω0 z), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]
  have hnn : ∀ Z : Fin N → X, 0 ≤ ∑ p ∈ I ×ˢ I, g (Z p.1) (Z p.2) := fun Z => by
    rw [← weighted_sq_eq_gram ν hω0 hωm hωi hFm hFb I Z]
    exact integral_nonneg fun z => mul_nonneg (hω0 z) (sq_nonneg _)
  -- diagonal / off-diagonal split
  set Da : (Fin N → X) → ℝ := fun Z => ∑ p ∈ I.diag, g (Z p.1) (Z p.2) with hDa
  set Ub : (Fin N → X) → ℝ := fun Z => ∑ p ∈ I.offDiag, g (Z p.1) (Z p.2) with hUb
  have hsplit : ∀ Z, ∑ p ∈ I ×ˢ I, g (Z p.1) (Z p.2) = Da Z + Ub Z := fun Z => by
    rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag I)]
  have hDam : Measurable Da := Finset.measurable_sum _ fun p _ => hpm p
  have hUbm : Measurable Ub := Finset.measurable_sum _ fun p _ => hpm p
  have hDab : ∀ Z, |Da Z| ≤ I.card * V := fun Z => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ V fun p _ => hgb _ _).trans
      (le_of_eq ?_))
    rw [nsmul_eq_mul, Finset.diag_card]
  have hUbb : ∀ Z, |Ub Z| ≤ (I.card : ℝ) ^ 2 * V := fun Z => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ V fun p _ => hgb _ _).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hV0
    have : I.offDiag.card ≤ I.card ^ 2 := by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have hDa2 : Integrable (fun Z => Da Z ^ 2) P :=
    Integrable.of_bound (hDam.pow_const 2).aestronglyMeasurable ((I.card * V) ^ 2)
      (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hDab Z) 2)
  have hUb2 : Integrable (fun Z => Ub Z ^ 2) P :=
    Integrable.of_bound (hUbm.pow_const 2).aestronglyMeasurable (((I.card : ℝ) ^ 2 * V) ^ 2)
      (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hUbb Z) 2)
  have hsum2 : Integrable (fun Z => (Da Z + Ub Z) ^ 2) P :=
    (hDa2.const_mul 2 |>.add (hUb2.const_mul 2)).mono' ((hDam.add hUbm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (Da Z - Ub Z)])
  -- the real bound
  have hU := offDiag_sum_sq_le μ hgm hV0 hgb
    (fun y' => by
      have e : (fun y => g y y') = fun y => g y' y := funext fun y => by
        simp only [hg, gram]; congr 1; funext z; rw [real_inner_comm]
      rw [e]; exact gram_centered μ ν hω0 hωm hωi hFm hFb hF0 y')
    (gram_centered μ ν hω0 hωm hωi hFm hFb hF0) I
  have hreal : ∫ Z, (Da Z + Ub Z) ^ 2 ∂P ≤ 6 * (I.card : ℝ) ^ 2 * V ^ 2 := by
    have h1 : ∫ Z, (Da Z + Ub Z) ^ 2 ∂P ≤ ∫ Z, (2 * Da Z ^ 2 + 2 * Ub Z ^ 2) ∂P :=
      integral_mono hsum2 ((hDa2.const_mul 2).add (hUb2.const_mul 2)) fun Z => by
        nlinarith [sq_nonneg (Da Z - Ub Z)]
    have h2 : ∫ Z, Da Z ^ 2 ∂P ≤ ((I.card : ℝ) * V) ^ 2 := by
      refine (integral_mono hDa2 (integrable_const (((I.card : ℝ) * V) ^ 2)) fun Z => ?_).trans
        (le_of_eq (by simp))
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hDab Z) 2
    rw [integral_add (hDa2.const_mul 2) (hUb2.const_mul 2), integral_const_mul, integral_const_mul] at h1
    have h3 : ∫ Z, Ub Z ^ 2 ∂P ≤ 2 * (I.card : ℝ) ^ 2 * V ^ 2 := hU
    nlinarith
  -- assemble
  calc ∫⁻ Z, (∫⁻ z, ‖∑ k ∈ I, F z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (ω z) ∂ν) ^ 2 ∂P
      = ∫⁻ Z, ENNReal.ofReal ((Da Z + Ub Z) ^ 2) ∂P := by
        refine lintegral_congr fun Z => ?_
        rw [hS Z, ← ENNReal.ofReal_pow (hnn Z), hsplit Z]
    _ = ENNReal.ofReal (∫ Z, (Da Z + Ub Z) ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hsum2 (Filter.Eventually.of_forall fun Z => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end Weighted

end Generic

end KineticRiesz.Impl.LaneC.PropGradientAux
