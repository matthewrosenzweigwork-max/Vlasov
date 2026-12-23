module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import KineticRiesz.Impl.LaneF.RestoreBasic
public import KineticRiesz.LaneG.Scaling

/-!
# th:failure, node F18b (generic part): the `L¹` law of large numbers for pair sums

Consumer: F18b energy convergence for the product law (th:failure conjunct 5 for particle numbers not
divisible by `m`, source l.6811 and the product integrability used in Section `sec:smoothing`).
For i.i.d. coordinates and a kernel `h ∈ L¹(ν⊗ν)`,
`E |N⁻² ∑_{i<j} h(Z_i,Z_j) - ½ ∫ h| → 0`. Bounded kernels are handled by the second moment (pairs
of index pairs that do not overlap are independent); the general case by truncation.
Reuses `restore_iIndep_pi`, `restore_map_pair_pi` from lane F's staged `RestoreBasic`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory ProbabilityTheory Filter Topology Set KineticRiesz.Impl.LaneF

section UStat

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

theorem integral_pair_pi {N : ℕ} {i j : Fin N} (hij : i ≠ j) {g : α × α → ℝ} (hgm : Measurable g) :
    ∫ Z, g (Z i, Z j) ∂(Measure.pi fun _ : Fin N => ν) = ∫ x, g x ∂(ν.prod ν) := by
  rw [← restore_map_pair_pi ν hij, integral_map (by fun_prop) hgm.aestronglyMeasurable]

theorem integrable_pair_pi {N : ℕ} {i j : Fin N} (hij : i ≠ j) {g : α × α → ℝ}
    (hg : Integrable g (ν.prod ν)) :
    Integrable (fun Z : Fin N → α => g (Z i, Z j)) (Measure.pi fun _ : Fin N => ν) := by
  rw [← restore_map_pair_pi ν hij] at hg
  exact hg.comp_measurable (by fun_prop)

/-- Non-overlapping index pairs give uncorrelated centred terms. -/
theorem integral_centred_mul_eq_zero {N : ℕ} {g : α × α → ℝ} (hgm : Measurable g) (M : ℝ)
    (hM : ∀ x, |g x| ≤ M) {i j k l : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    ∫ Z, (g (Z i, Z j) - ∫ x, g x ∂(ν.prod ν)) * (g (Z k, Z l) - ∫ x, g x ∂(ν.prod ν))
      ∂(Measure.pi fun _ : Fin N => ν) = 0 := by
  set c := ∫ x, g x ∂(ν.prod ν)
  have hind := (restore_iIndep_pi ν N).indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    i j k l hik hil hjk hjl
  have hφ : Measurable fun x : α × α => g x - c := hgm.sub measurable_const
  have h2 := hind.comp hφ hφ
  have hint : Integrable (fun Z : Fin N → α => g (Z i, Z j)) (Measure.pi fun _ : Fin N => ν) :=
    integrable_pair_pi ν hij (Integrable.of_bound hgm.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x))
  have key := h2.integral_fun_mul_eq_mul_integral
    (hφ.comp (by fun_prop)).aestronglyMeasurable (hφ.comp (by fun_prop)).aestronglyMeasurable
  have h0 : ∫ Z, ((fun x : α × α => g x - c) ∘ fun Z : Fin N → α => (Z i, Z j)) Z
      ∂(Measure.pi fun _ : Fin N => ν) = 0 := by
    simp only [Function.comp_apply]
    rw [integral_sub hint (integrable_const c), integral_pair_pi ν hij hgm, integral_const]
    simp [c]
  calc _ = _ := key
    _ = 0 := by rw [h0, zero_mul]

theorem card_filter_fst_eq (N : ℕ) (x : Fin N) :
    (Finset.univ.filter fun q : Fin N × Fin N => q.1 = x).card = N := by
  have : (Finset.univ.filter fun q : Fin N × Fin N => q.1 = x) = {x} ×ˢ Finset.univ := by
    ext q; simp [Prod.ext_iff, eq_comm]
  rw [this, Finset.card_product]; simp

theorem card_filter_snd_eq (N : ℕ) (x : Fin N) :
    (Finset.univ.filter fun q : Fin N × Fin N => q.2 = x).card = N := by
  have : (Finset.univ.filter fun q : Fin N × Fin N => q.2 = x) = Finset.univ ×ˢ {x} := by
    ext q; simp [Prod.ext_iff, eq_comm]
  rw [this, Finset.card_product]; simp

theorem card_overlap_le (N : ℕ) (p : Fin N × Fin N) :
    ((Finset.univ.filter fun q : Fin N × Fin N =>
      q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2).card : ℝ) ≤ 4 * N := by
  have h : (Finset.univ.filter fun q : Fin N × Fin N =>
      q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) =
      (Finset.univ.filter fun q : Fin N × Fin N => q.1 = p.1) ∪
        ((Finset.univ.filter fun q : Fin N × Fin N => q.1 = p.2) ∪
          ((Finset.univ.filter fun q : Fin N × Fin N => q.2 = p.1) ∪
            (Finset.univ.filter fun q : Fin N × Fin N => q.2 = p.2))) := by
    simp only [Finset.filter_or]
  rw [h]
  set A := Finset.univ.filter fun q : Fin N × Fin N => q.1 = p.1
  set B := Finset.univ.filter fun q : Fin N × Fin N => q.1 = p.2
  set C := Finset.univ.filter fun q : Fin N × Fin N => q.2 = p.1
  set D := Finset.univ.filter fun q : Fin N × Fin N => q.2 = p.2
  have h1 : (A ∪ (B ∪ (C ∪ D))).card ≤ A.card + (B.card + (C.card + D.card)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)
  have hA : A.card = N := card_filter_fst_eq N p.1
  have hB : B.card = N := card_filter_fst_eq N p.2
  have hC : C.card = N := card_filter_snd_eq N p.1
  have hD : D.card = N := card_filter_snd_eq N p.2
  rw [hA, hB, hC, hD] at h1
  calc _ ≤ ((N + (N + (N + N)) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = 4 * N := by push_cast; ring

/-- Second moment of the centred pair sum of a bounded kernel. -/
theorem integral_sq_pairSum_le {N : ℕ} {g : α × α → ℝ} (hgm : Measurable g) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, |g x| ≤ M) :
    ∫ Z, (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        (g (Z p.1, Z p.2) - ∫ x, g x ∂(ν.prod ν))) ^ 2 ∂(Measure.pi fun _ : Fin N => ν) ≤
      16 * M ^ 2 * (N : ℝ) ^ 3 := by
  set c := ∫ x, g x ∂(ν.prod ν) with hc
  set P := Measure.pi fun _ : Fin N => ν
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  have hcM : |c| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := ν.prod ν) (f := g) (C := M)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
    simpa [Real.norm_eq_abs] using this
  set a : Fin N × Fin N → (Fin N → α) → ℝ := fun p Z => g (Z p.1, Z p.2) - c
  have ha : ∀ p Z, |a p Z| ≤ 2 * M := fun p Z => by
    simp only [a]
    calc |g (Z p.1, Z p.2) - c| ≤ |g (Z p.1, Z p.2)| + |c| := abs_sub _ _
      _ ≤ 2 * M := by linarith [hM (Z p.1, Z p.2)]
  have ham : ∀ p, Measurable (a p) := fun p => (hgm.comp (by fun_prop)).sub measurable_const
  have hint : ∀ p q, Integrable (fun Z => a p Z * a q Z) P := fun p q =>
    Integrable.of_bound ((ham p).mul (ham q)).aestronglyMeasurable (2 * M * (2 * M))
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ha p Z) (ha q Z) (abs_nonneg _) (by positivity))
  have hexp : ∀ Z, (∑ p ∈ S, a p Z) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, a p Z * a q Z := fun Z => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [show ∀ Z : Fin N → α, (∑ p ∈ S, (g (Z p.1, Z p.2) - c)) ^ 2 =
    ∑ p ∈ S, ∑ q ∈ S, a p Z * a q Z from hexp]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  have hterm : ∀ p ∈ S, ∀ q ∈ S, ∫ Z, a p Z * a q Z ∂P ≤
      if (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) then 4 * M ^ 2 else 0 := by
    intro p hp q hq
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
    have hq' : q.1 ≠ q.2 := (Finset.mem_filter.1 hq).2.ne
    split_ifs with hov
    · calc ∫ Z, a p Z * a q Z ∂P ≤ ∫ _Z, 4 * M ^ 2 ∂P := by
            refine integral_mono (hint p q) (integrable_const _) fun Z => ?_
            have := mul_le_mul (ha p Z) (ha q Z) (abs_nonneg _) (by positivity)
            rw [← abs_mul] at this
            nlinarith [le_abs_self (a p Z * a q Z)]
        _ = 4 * M ^ 2 := by simp
    · push Not at hov
      exact (integral_centred_mul_eq_zero ν hgm M hM hp' (Ne.symm hov.1) (Ne.symm hov.2.2.1)
        (Ne.symm hov.2.1) (Ne.symm hov.2.2.2)).le
  have hrow : ∀ p ∈ S, ∑ q ∈ S, ∫ Z, a p Z * a q Z ∂P ≤ 16 * M ^ 2 * N := by
    intro p hp
    calc ∑ q ∈ S, ∫ Z, a p Z * a q Z ∂P
        ≤ ∑ q ∈ S, (if (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) then 4 * M ^ 2 else 0) :=
          Finset.sum_le_sum fun q hq => hterm p hp q hq
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)),
            (if (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) then 4 * M ^ 2 else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by split_ifs <;> positivity
      _ = ((Finset.univ.filter fun q : Fin N × Fin N =>
            q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2).card : ℝ) * (4 * M ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * N) * (4 * M ^ 2) :=
          mul_le_mul_of_nonneg_right (card_overlap_le N p) (by positivity)
      _ = 16 * M ^ 2 * N := by ring
  have hcard : (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : S.card ≤ N * N := (Finset.card_filter_le _ _).trans (by simp)
    calc (S.card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast this
      _ = (N : ℝ) ^ 2 := by push_cast; ring
  calc ∑ p ∈ S, ∫ Z, ∑ q ∈ S, a p Z * a q Z ∂P
      = ∑ p ∈ S, ∑ q ∈ S, ∫ Z, a p Z * a q Z ∂P := Finset.sum_congr rfl fun p _ =>
        integral_finsetSum _ fun q _ => hint p q
    _ ≤ ∑ _p ∈ S, 16 * M ^ 2 * N := Finset.sum_le_sum hrow
    _ = S.card * (16 * M ^ 2 * N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * (16 * M ^ 2 * N) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 16 * M ^ 2 * (N : ℝ) ^ 3 := by ring

/-- `E|X| ≤ t` from `E X² ≤ t²` (`t > 0`), on a probability space. -/
theorem integral_abs_le_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX2 : Integrable (fun ω => X ω ^ 2) μ) {t : ℝ} (ht : 0 < t) (h : ∫ ω, X ω ^ 2 ∂μ ≤ t ^ 2) :
    ∫ ω, |X ω| ∂μ ≤ t := by
  have hpt : ∀ ω, |X ω| ≤ (X ω ^ 2 / t + t) / 2 := fun ω => by
    have h1 : 0 ≤ (|X ω| - t) ^ 2 := sq_nonneg _
    have h2 : |X ω| ^ 2 = X ω ^ 2 := sq_abs _
    have key : 2 * t * |X ω| ≤ X ω ^ 2 + t ^ 2 := by nlinarith
    rw [show (X ω ^ 2 / t + t) / 2 = (X ω ^ 2 + t ^ 2) / (2 * t) by field_simp,
      le_div_iff₀ (by positivity)]
    linarith
  have hint : Integrable (fun ω => (X ω ^ 2 / t + t) / 2) μ :=
    ((hX2.div_const t).add (integrable_const t)).div_const 2
  calc ∫ ω, |X ω| ∂μ ≤ ∫ ω, (X ω ^ 2 / t + t) / 2 ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint
          (Eventually.of_forall hpt)
    _ = ((∫ ω, X ω ^ 2 ∂μ) / t + t) / 2 := by
        rw [integral_div, integral_add (hX2.div_const t) (integrable_const t), integral_div,
          integral_const]
        simp
    _ ≤ (t ^ 2 / t + t) / 2 := by gcongr
    _ = t := by field_simp; ring

/-- `L¹` bound for the centred pair sum of a bounded kernel. -/
theorem integral_abs_pairSum_le {N : ℕ} (hN : 1 ≤ N) {g : α × α → ℝ} (hgm : Measurable g) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, |g x| ≤ M) :
    ∫ Z, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        (g (Z p.1, Z p.2) - ∫ x, g x ∂(ν.prod ν))| ∂(Measure.pi fun _ : Fin N => ν) ≤
      4 * (M + 1) / Real.sqrt N := by
  set c := ∫ x, g x ∂(ν.prod ν)
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hcM : |c| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := ν.prod ν) (f := g) (C := M)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
    simpa [Real.norm_eq_abs] using this
  have hm : Measurable fun Z : Fin N → α => ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (g (Z p.1, Z p.2) - c) :=
    measurable_const.mul (Finset.measurable_sum _ fun p _ =>
      (hgm.comp (by fun_prop)).sub measurable_const)
  have hbd : ∀ Z : Fin N → α, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (g (Z p.1, Z p.2) - c)| ≤
      ((N : ℝ) ^ 2)⁻¹ * (S.card * (2 * M)) := fun Z => by
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ S, |g (Z p.1, Z p.2) - c| ≤ ∑ _p ∈ S, 2 * M := Finset.sum_le_sum fun p _ =>
          (abs_sub _ _).trans (by linarith [hM (Z p.1, Z p.2)])
      _ = S.card * (2 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hX2 : Integrable (fun Z : Fin N → α =>
      (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (g (Z p.1, Z p.2) - c)) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
      ((((N : ℝ) ^ 2)⁻¹ * (S.card * (2 * M))) ^ 2) (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd Z) 2)
  refine integral_abs_le_of_integral_sq_le hX2 (by positivity) ?_
  have h16 := integral_sq_pairSum_le ν (N := N) hgm hM0 hM
  simp_rw [mul_pow]
  rw [integral_const_mul]
  calc (((N : ℝ) ^ 2)⁻¹) ^ 2 * ∫ Z, (∑ p ∈ S, (g (Z p.1, Z p.2) - c)) ^ 2
        ∂(Measure.pi fun _ : Fin N => ν)
      ≤ (((N : ℝ) ^ 2)⁻¹) ^ 2 * (16 * M ^ 2 * (N : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h16 (by positivity)
    _ = 16 * M ^ 2 / N := by field_simp
    _ ≤ (4 * (M + 1) / Real.sqrt N) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hNpos.le]
        gcongr
        nlinarith

/-- Truncation at level `M`. -/
@[expose] def truncAt (M x : ℝ) : ℝ := max (-M) (min x M)

theorem abs_truncAt_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |truncAt M x| ≤ M := by
  unfold truncAt; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem abs_sub_truncAt_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |x - truncAt M x| ≤ |x| := by
  unfold truncAt
  rcases le_total x M with h1 | h1 <;> rcases le_total (-M) x with h2 | h2
  · rw [min_eq_left h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left h1, max_eq_left (by linarith)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h1, max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · obtain rfl : x = 0 := by linarith
    obtain rfl : M = 0 := by linarith
    simp

theorem measurable_truncAt (M : ℝ) : Measurable (truncAt M) := by
  unfold truncAt; fun_prop

theorem tendsto_integral_abs_sub_truncAt {β : Type*} [MeasurableSpace β] {μ : Measure β}
    {h : β → ℝ} (hi : Integrable h μ) :
    Tendsto (fun M : ℕ => ∫ x, |h x - truncAt M (h x)| ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (fun x => |h x|)
    (F := fun (M : ℕ) x => |h x - truncAt M (h x)|) (f := fun _ => 0)
    (fun M => ((hi.aestronglyMeasurable.sub
      ((measurable_truncAt M).comp_aemeasurable hi.aemeasurable).aestronglyMeasurable).norm))
    hi.abs (fun M => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_sub_truncAt_le (Nat.cast_nonneg M) _)
    (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge |h x|
      filter_upwards [eventually_ge_atTop M₀] with M hM
      have hle : |h x| ≤ M := hM₀.trans (by exact_mod_cast hM)
      have h1 : truncAt M (h x) = h x := by
        unfold truncAt
        rw [min_eq_left (le_trans (le_abs_self _) hle), max_eq_right (by linarith [neg_abs_le (h x)])]
      rw [h1, sub_self, abs_zero])
  simpa using this

/-- **`L¹` law of large numbers for pair sums** of an integrable kernel under i.i.d. coordinates. -/
theorem tendsto_pairSum_L1 {h : α × α → ℝ} (hm : Measurable h) (hi : Integrable h (ν.prod ν)) :
    Tendsto (fun N : ℕ => ∫ Z, |((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), h (Z p.1, Z p.2) -
        (∫ x, h x ∂(ν.prod ν)) / 2| ∂(Measure.pi fun _ : Fin N => ν)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c := ∫ x, h x ∂(ν.prod ν)
  obtain ⟨M, hMδ⟩ := ((tendsto_order.1 (tendsto_integral_abs_sub_truncAt hi)).2 (ε / 4)
    (by positivity)).exists
  set Mr : ℝ := (M : ℝ)
  have hMr : 0 ≤ Mr := Nat.cast_nonneg M
  set g : α × α → ℝ := fun x => truncAt Mr (h x)
  have hgm : Measurable g := (measurable_truncAt Mr).comp hm
  have hgM : ∀ x, |g x| ≤ Mr := fun x => abs_truncAt_le hMr _
  have hgi : Integrable g (ν.prod ν) := Integrable.of_bound hgm.aestronglyMeasurable Mr
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgM x)
  set δ := ∫ x, |h x - g x| ∂(ν.prod ν)
  have hδ : δ < ε / 4 := hMδ
  have hδ0 : 0 ≤ δ := integral_nonneg fun _ => abs_nonneg _
  set cg := ∫ x, g x ∂(ν.prod ν)
  have hcg : |cg| ≤ Mr := by
    have := norm_integral_le_of_norm_le_const (μ := ν.prod ν) (f := g) (C := Mr)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgM x)
    simpa [Real.norm_eq_abs] using this
  have hcgc : |cg - c| ≤ δ := by
    rw [← integral_sub hgi hi]
    calc |∫ x, (g x - h x) ∂(ν.prod ν)| ≤ ∫ x, |g x - h x| ∂(ν.prod ν) :=
          abs_integral_le_integral_abs
      _ = δ := integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((16 * (Mr + 1) / ε) ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * Mr / ε)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNN₁ : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN₂ : (N₂ : ℝ) ≤ N := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  set P := Measure.pi fun _ : Fin N => ν
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  have hne : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp => (Finset.mem_filter.1 hp).2.ne
  have hcardS : (S.card : ℝ) * 2 = N * (N - 1) := KineticRiesz.LaneG.Scaling.card_pairs_lt N
  -- pointwise decomposition
  set A : (Fin N → α) → ℝ := fun Z => ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, |h (Z p.1, Z p.2) - g (Z p.1, Z p.2)|
  set B : (Fin N → α) → ℝ := fun Z => |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (g (Z p.1, Z p.2) - cg)|
  set Cc : ℝ := |((N : ℝ) ^ 2)⁻¹ * S.card * cg - c / 2|
  have hpt : ∀ Z, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, h (Z p.1, Z p.2) - c / 2| ≤ A Z + B Z + Cc := by
    intro Z
    have hsplit : ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, h (Z p.1, Z p.2) - c / 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (h (Z p.1, Z p.2) - g (Z p.1, Z p.2)) +
        ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (g (Z p.1, Z p.2) - cg) +
        (((N : ℝ) ^ 2)⁻¹ * S.card * cg - c / 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit]
    have h3 : |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (h (Z p.1, Z p.2) - g (Z p.1, Z p.2))| ≤ A Z := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hBZ : B Z = |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (g (Z p.1, Z p.2) - cg)| := rfl
    have hC : Cc = |((N : ℝ) ^ 2)⁻¹ * S.card * cg - c / 2| := rfl
    linarith [abs_add_le (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (h (Z p.1, Z p.2) - g (Z p.1, Z p.2)) +
        ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (g (Z p.1, Z p.2) - cg))
      (((N : ℝ) ^ 2)⁻¹ * S.card * cg - c / 2),
      abs_add_le (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (h (Z p.1, Z p.2) - g (Z p.1, Z p.2)))
        (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, (g (Z p.1, Z p.2) - cg))]
  have hhg : Integrable (fun x => |h x - g x|) (ν.prod ν) := (hi.sub hgi).abs
  have hAi : Integrable A P := (integrable_finsetSum _ fun p hp =>
    integrable_pair_pi ν (hne p hp) hhg).const_mul _
  have hbdB : ∀ Z, |B Z| ≤ ((N : ℝ) ^ 2)⁻¹ * (S.card * (2 * Mr)) := fun Z => by
    rw [abs_abs, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    calc ∑ p ∈ S, |g (Z p.1, Z p.2) - cg| ≤ ∑ _p ∈ S, 2 * Mr := Finset.sum_le_sum fun p _ =>
          (abs_sub _ _).trans (by linarith [hgM (Z p.1, Z p.2)])
      _ = S.card * (2 * Mr) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpm : ∀ p : Fin N × Fin N, Measurable fun Z : Fin N → α => (Z p.1, Z p.2) := fun p =>
    (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
  have hBm : Measurable B := continuous_abs.measurable.comp (measurable_const.mul
    (Finset.measurable_sum _ fun p _ => (hgm.comp (hpm p)).sub measurable_const))
  have hBi : Integrable B P := Integrable.of_bound hBm.aestronglyMeasurable _
    (Eventually.of_forall fun Z => by rw [Real.norm_eq_abs]; exact hbdB Z)
  have hI0 : 0 ≤ ∫ Z, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, h (Z p.1, Z p.2) - c / 2| ∂P :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI0]
  have hmono : ∫ Z, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, h (Z p.1, Z p.2) - c / 2| ∂P ≤
      ∫ Z, (A Z + B Z + Cc) ∂P :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      ((hAi.add hBi).add (integrable_const Cc)) (Eventually.of_forall hpt)
  have hsum : ∫ Z, (A Z + B Z + Cc) ∂P = ∫ Z, A Z ∂P + ∫ Z, B Z ∂P + Cc := by
    have hAB : Integrable (fun Z => A Z + B Z) P := hAi.add hBi
    rw [integral_add hAB (integrable_const Cc), integral_add hAi hBi, integral_const]
    simp
  rw [hsum] at hmono
  -- the three pieces
  have hA : ∫ Z, A Z ∂P = ((N : ℝ) ^ 2)⁻¹ * (S.card * δ) := by
    simp only [A]
    rw [integral_const_mul, integral_finsetSum _ fun p hp =>
      integrable_pair_pi ν (hne p hp) hhg]
    congr 1
    rw [Finset.sum_congr rfl fun p hp => integral_pair_pi ν (hne p hp)
      (g := fun x => |h x - g x|) (continuous_abs.measurable.comp (hm.sub hgm)), Finset.sum_const, nsmul_eq_mul]
  have hSle : ((N : ℝ) ^ 2)⁻¹ * S.card ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
  have hA' : ∫ Z, A Z ∂P ≤ δ / 2 := by
    rw [hA, ← mul_assoc]
    calc ((N : ℝ) ^ 2)⁻¹ * S.card * δ ≤ 1 / 2 * δ := mul_le_mul_of_nonneg_right hSle hδ0
      _ = δ / 2 := by ring
  have hB' : ∫ Z, B Z ∂P ≤ 4 * (Mr + 1) / Real.sqrt N :=
    integral_abs_pairSum_le ν hN1 hgm hMr hgM
  have hsqrt : 16 * (Mr + 1) / ε < Real.sqrt N := by
    rw [Real.lt_sqrt (by positivity)]; linarith
  have hB'' : 4 * (Mr + 1) / Real.sqrt N < ε / 4 := by
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
    rw [div_lt_iff₀ hs]
    have := (div_lt_iff₀ hε).1 hsqrt
    nlinarith
  have hCc : Cc ≤ δ / 2 + Mr / (2 * N) := by
    have hfrac : ((N : ℝ) ^ 2)⁻¹ * S.card = (N - 1) / (2 * N) := by
      field_simp; nlinarith [hcardS]
    simp only [Cc]
    rw [hfrac]
    have e : (N - 1) / (2 * N) * cg - c / 2 = (cg - c) / 2 - cg / (2 * N) := by
      field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
    gcongr
  have hM2 : Mr / (2 * N) < ε / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 (lt_of_lt_of_le hN₂ hNN₂)
    nlinarith
  linarith

theorem sum_pairs_add (N : ℕ) (a : Fin N → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), (a p.1 + a p.2) =
      ((N : ℝ) - 1) * ∑ i, a i := by
  classical
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  set S' := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)
  have hswap : ∑ p ∈ S, a p.2 = ∑ p ∈ S', a p.1 :=
    Finset.sum_equiv (Equiv.prodComm _ _) (by intro p; simp [S, S']) (by intro p _; rfl)
  have hdisj : Disjoint S S' := Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1 h2
  have hunion : S ∪ S' = (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => ¬ p.1 = p.2) := by
    ext p
    simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ne_iff_lt_or_gt).symm
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N × Fin N))
    (fun p => p.1 = p.2) (fun p => a p.1)
  have h2 : ∑ p : Fin N × Fin N, a p.1 = N * ∑ i, a i := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h3 : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 = p.2), a p.1 =
      ∑ i, a i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_union hdisj, hunion]
  linarith

theorem integral_eval_pi {N : ℕ} (i : Fin N) {g : α → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ Z, g (Z i) ∂(Measure.pi fun _ : Fin N => ν) = ∫ x, g x ∂ν := by
  have hmp := measurePreserving_eval (μ := fun _ : Fin N => ν) i
  have := integral_map (μ := Measure.pi fun _ : Fin N => ν) (f := g)
    (measurable_pi_apply i).aemeasurable (by rw [hmp.map_eq]; exact hg)
  rw [hmp.map_eq] at this
  exact this.symm

/-- **`L¹` law of large numbers for means** of an integrable function, in the form used by `H_N`. -/
theorem tendsto_mean_L1 {g : α → ℝ} (hm : Measurable g) (hi : Integrable g ν) :
    Tendsto (fun N : ℕ => ∫ Z, |(2 * (N : ℝ))⁻¹ * ∑ i, g (Z i) - (∫ x, g x ∂ν) / 2|
      ∂(Measure.pi fun _ : Fin N => ν)) atTop (𝓝 0) := by
  set k : α × α → ℝ := fun x => (g x.1 + g x.2) / 2
  have hkm : Measurable k := ((hm.comp measurable_fst).add (hm.comp measurable_snd)).div_const 2
  have hki : Integrable k (ν.prod ν) :=
    ((hi.comp_fst ν).add (hi.comp_snd ν)).div_const 2
  have hkint : ∫ x, k x ∂(ν.prod ν) = ∫ x, g x ∂ν := by
    simp only [k]
    rw [integral_div, integral_add (hi.comp_fst ν) (hi.comp_snd ν), integral_fun_fst,
      integral_fun_snd]
    simp
  have hpair := tendsto_pairSum_L1 ν hkm hki
  rw [hkint] at hpair
  have hlim : Tendsto (fun N : ℕ => (∫ x, |g x| ∂ν) / (2 * N)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (∫ x, |g x| ∂ν) / 2)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [mul_zero] at this
    refine this.congr fun N => ?_
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    (by simpa using hpair.add hlim)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set P := Measure.pi fun _ : Fin N => ν
  set c := ∫ x, g x ∂ν
  have hgi : ∀ i : Fin N, Integrable (fun Z : Fin N → α => g (Z i)) P := fun i =>
    (measurePreserving_eval (μ := fun _ : Fin N => ν) i).integrable_comp_of_integrable hi
  have hid : ∀ Z : Fin N → α, ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => p.1 < p.2), k (Z p.1, Z p.2) = ((N : ℝ) - 1) / (2 * N ^ 2) * ∑ i, g (Z i) := by
    intro Z
    simp only [k]
    rw [← Finset.sum_div, sum_pairs_add N (fun i => g (Z i))]
    field_simp
  have hpt : ∀ Z : Fin N → α, |(2 * (N : ℝ))⁻¹ * ∑ i, g (Z i) - c / 2| ≤
      |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p => p.1 < p.2), k (Z p.1, Z p.2) - c / 2| +
        (2 * (N : ℝ) ^ 2)⁻¹ * ∑ i, |g (Z i)| := by
    intro Z
    rw [hid]
    have e : (2 * (N : ℝ))⁻¹ * ∑ i, g (Z i) - c / 2 =
        (((N : ℝ) - 1) / (2 * N ^ 2) * ∑ i, g (Z i) - c / 2) + (2 * (N : ℝ) ^ 2)⁻¹ * ∑ i, g (Z i) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hint1 : Integrable (fun Z : Fin N → α => |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ :
      Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), k (Z p.1, Z p.2) - c / 2|) P :=
    (((integrable_finsetSum _ fun p hp => integrable_pair_pi ν
      (Finset.mem_filter.1 hp).2.ne hki).const_mul _).sub (integrable_const _)).abs
  have hint2 : Integrable (fun Z : Fin N → α => (2 * (N : ℝ) ^ 2)⁻¹ * ∑ i, |g (Z i)|) P :=
    (integrable_finsetSum _ fun i _ => (hgi i).abs).const_mul _
  calc ∫ Z, |(2 * (N : ℝ))⁻¹ * ∑ i, g (Z i) - c / 2| ∂P
      ≤ ∫ Z, (|((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
          (fun p => p.1 < p.2), k (Z p.1, Z p.2) - c / 2| +
          (2 * (N : ℝ) ^ 2)⁻¹ * ∑ i, |g (Z i)|) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hint1.add hint2)
          (Eventually.of_forall hpt)
    _ = _ := by
        rw [integral_add hint1 hint2, integral_const_mul,
          integral_finsetSum _ fun i _ => (hgi i).abs]
        congr 1
        rw [Finset.sum_congr rfl fun i _ =>
          integral_eval_pi ν i (g := fun x => |g x|) hi.abs.aestronglyMeasurable]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end UStat

end KineticRiesz.Impl.LaneG.Failure
