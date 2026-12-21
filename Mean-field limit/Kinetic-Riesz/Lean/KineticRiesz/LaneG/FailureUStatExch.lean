module

public import KineticRiesz.LaneG.FailureUStat
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Impl.LaneH.Pinsker

/-!
# th:failure, sub-chain (v), node Fv3: truncated U-statistic convergence under exchangeable laws

Source l.6403-6418 (proof of th:failure, energy convergence): for the truncated kernel `G_{ij}`,
bounded on the common compact support, symmetry gives
`E[N⁻² ∑_{i<j} G_{ij}] = (N-1)/(2N) E G₁₂` and
`E[(N⁻² ∑_{i<j} G_{ij})²] = C(N,2) C(N-2,2)/N⁴ E[G₁₂ G₃₄] + O(N⁻¹)` (at most `C N³` terms with
repeated indices); four-label convergence makes the variance tend to zero, and the same argument with
two labels applies to the kinetic energy.

* `integral_comp_eq_of_isSymmetric`: exchangeability moves any injective label tuple to any other.
* `integral_sq_pairSum_exch_le`: the second moment of `N⁻² ∑_{i<j} g(Z_i,Z_j) - c/2` under a
  symmetric probability law is at most `2|a₄ - c²| + 4|c||a₂ - c| + 9(M+|c|)²/N`, where `a₂`, `a₄`
  are the two- and four-label moments read off `margLE 2`, `margLE 4`.
* `integral_abs_pairSum_exch_le`: the corresponding `L¹` bound.
* `integral_abs_pairSum_exch_le_of_klDiv`: the same with the marginal moments controlled by the
  relative entropies of `margLE 2`, `margLE 4` to `prodLaw f` (lane H's staged Pinsker inequality,
  `KineticRiesz.Impl.LaneH.sq_integral_sub_le_klDiv`, reused with provenance).
* `integral_abs_mean_exch_le_of_klDiv`: the kinetic (one-label mean) form, via the kernel
  `(φ x + φ y)/2` as in the staged `tendsto_mean_L1`.

Reuses the staged `card_overlap_le`, `sum_pairs_add`, `integral_abs_le_of_integral_sq_le`,
`integral_pair_pi` (KineticRiesz.LaneG.FailureUStat, G) and `restore_iIndep_pi` (lane F).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory ProbabilityTheory Filter Topology Set KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d : ℕ}

/-- Exchangeability: the law of an injective label tuple does not depend on the tuple. -/
theorem integral_comp_eq_of_isSymmetric {N k : ℕ} {P : Measure (Config d N)} (hP : IsSymmetric P)
    {F : Config d k → ℝ} (hF : Measurable F) {f g : Fin k → Fin N} (hf : Function.Injective f)
    (hg : Function.Injective g) :
    ∫ Z, F (fun a => Z (f a)) ∂P = ∫ Z, F (fun a => Z (g a)) ∂P := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair g f hg hf
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  have hFg : Measurable fun Z : Config d N => F (fun a => Z (g a)) :=
    hF.comp (Measurable.of_eval fun a => measurable_pi_apply (g a))
  conv_rhs => rw [← hP σ]
  rw [integral_map hm.aemeasurable hFg.aestronglyMeasurable]
  simp only [Function.comp_apply, hσ]

theorem integral_margLE {N k : ℕ} (hk : k ≤ N) (P : Measure (Config d N)) {F : Config d k → ℝ}
    (hF : Measurable F) :
    ∫ W, F W ∂(margLE k hk P) = ∫ Z, F (fun a => Z (Fin.castLE hk a)) ∂P := by
  have hm : Measurable fun (Z : Config d N) (a : Fin k) => Z (Fin.castLE hk a) :=
    Measurable.of_eval fun a => measurable_pi_apply _
  rw [margLE, integral_map hm.aemeasurable hF.aestronglyMeasurable]

/-- Two distinct labels carry the two-label marginal moment. -/
theorem integral_pair_exch {N : ℕ} (h2 : 2 ≤ N) {P : Measure (Config d N)} (hP : IsSymmetric P)
    {g : Phase d × Phase d → ℝ} (hgm : Measurable g) {i j : Fin N} (hij : i ≠ j) :
    ∫ Z, g (Z i, Z j) ∂P = ∫ W, g (W 0, W 1) ∂(margLE 2 h2 P) := by
  have hF : Measurable fun W : Config d 2 => g (W 0, W 1) := by fun_prop
  rw [integral_margLE h2 P hF]
  have hinj : Function.Injective ![i, j] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij]
  have := integral_comp_eq_of_isSymmetric hP hF hinj (Fin.castLE_injective h2)
  simpa using this

/-- Four distinct labels carry the four-label marginal moment. -/
theorem integral_quad_exch {N : ℕ} (h4 : 4 ≤ N) {P : Measure (Config d N)} (hP : IsSymmetric P)
    {g : Phase d × Phase d → ℝ} (hgm : Measurable g) {i j k l : Fin N} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∫ Z, g (Z i, Z j) * g (Z k, Z l) ∂P = ∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(margLE 4 h4 P) := by
  have hF : Measurable fun W : Config d 4 => g (W 0, W 1) * g (W 2, W 3) := by fun_prop
  rw [integral_margLE h4 P hF]
  have hinj : Function.Injective ![i, j, k, l] := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [Ne.symm hij, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl]
  have := integral_comp_eq_of_isSymmetric hP hF hinj (Fin.castLE_injective h4)
  simpa using this

/-- Number of label pairs `i < j`. -/
theorem card_pairs_lt (N : ℕ) :
    (((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)).card : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have h := sum_pairs_add N (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one] at h
  linarith

/-- Centred moments of a bounded kernel at two disjoint label pairs, under a symmetric law. -/
theorem integral_centred_mul_exch {N : ℕ} (hN : 4 ≤ N) {P : Measure (Config d N)}
    [IsProbabilityMeasure P] (hP : IsSymmetric P) {g : Phase d × Phase d → ℝ} (hgm : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (c : ℝ) {p q : Fin N × Fin N} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (hov : ¬ (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2)) :
    ∫ Z, (g (Z p.1, Z p.2) - c) * (g (Z q.1, Z q.2) - c) ∂P =
      ∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(margLE 4 hN P) -
        2 * c * ∫ W, g (W 0, W 1) ∂(margLE 2 (le_trans (by norm_num) hN) P) + c ^ 2 := by
  have h2 : 2 ≤ N := le_trans (by norm_num) hN
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  push Not at hov
  have hgi : ∀ r : Fin N × Fin N, Integrable (fun Z : Config d N => g (Z r.1, Z r.2)) P :=
    fun r => Integrable.of_bound (hgm.comp (by fun_prop)).aestronglyMeasurable M
      (Eventually.of_forall fun Z => by rw [Real.norm_eq_abs]; exact hM _)
  have hggi : Integrable (fun Z : Config d N => g (Z p.1, Z p.2) * g (Z q.1, Z q.2)) P :=
    Integrable.of_bound ((hgm.comp (by fun_prop)).mul (hgm.comp (by fun_prop))).aestronglyMeasurable
      (M * M) (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0)
  have hexp : ∀ Z : Config d N, (g (Z p.1, Z p.2) - c) * (g (Z q.1, Z q.2) - c) =
      (g (Z p.1, Z p.2) * g (Z q.1, Z q.2) - c * g (Z p.1, Z p.2) - c * g (Z q.1, Z q.2)) + c ^ 2 :=
    fun Z => by ring
  simp_rw [hexp]
  have i1 : Integrable (fun Z : Config d N =>
      g (Z p.1, Z p.2) * g (Z q.1, Z q.2) - c * g (Z p.1, Z p.2)) P := hggi.sub ((hgi p).const_mul c)
  have i2 : Integrable (fun Z : Config d N =>
      g (Z p.1, Z p.2) * g (Z q.1, Z q.2) - c * g (Z p.1, Z p.2) - c * g (Z q.1, Z q.2)) P :=
    i1.sub ((hgi q).const_mul c)
  rw [integral_add i2 (integrable_const _), integral_sub i1 ((hgi q).const_mul c),
    integral_sub hggi ((hgi p).const_mul c), integral_const_mul, integral_const_mul, integral_const,
    integral_quad_exch hN hP hgm hp (Ne.symm hov.1) (Ne.symm hov.2.2.1) (Ne.symm hov.2.1)
      (Ne.symm hov.2.2.2) hq,
    integral_pair_exch h2 hP hgm hp, integral_pair_exch h2 hP hgm hq]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **Fv3**, second moment: the normalised pair sum of a bounded kernel under a symmetric law. -/
theorem integral_sq_pairSum_exch_le {N : ℕ} (hN : 4 ≤ N) {P : Measure (Config d N)}
    [IsProbabilityMeasure P] (hP : IsSymmetric P) {g : Phase d × Phase d → ℝ} (hgm : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (c : ℝ) :
    ∫ Z, (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        g (Z p.1, Z p.2) - c / 2) ^ 2 ∂P ≤
      2 * |∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(margLE 4 hN P) - c ^ 2| +
        4 * |c| * |∫ W, g (W 0, W 1) ∂(margLE 2 (le_trans (by norm_num) hN) P) - c| +
        9 * (M + |c|) ^ 2 / N := by
  have h2 : 2 ≤ N := le_trans (by norm_num) hN
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2) with hS
  set a₂ := ∫ W, g (W 0, W 1) ∂(margLE 2 h2 P) with ha₂
  set a₄ := ∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(margLE 4 hN P) with ha₄
  set K := M + |c| with hK
  set B := |a₄ - c ^ 2| + 2 * |c| * |a₂ - c| with hB
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hK0 : 0 ≤ K := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set A : Fin N × Fin N → Config d N → ℝ := fun p Z => g (Z p.1, Z p.2) - c with hAdef
  have hA : ∀ p Z, |A p Z| ≤ K := fun p Z =>
    (abs_sub _ _).trans (by linarith [hM (Z p.1, Z p.2)])
  have hAm : ∀ p, Measurable (A p) := fun p => (hgm.comp (by fun_prop)).sub measurable_const
  have hint : ∀ p q, Integrable (fun Z => A p Z * A q Z) P := fun p q =>
    Integrable.of_bound ((hAm p).mul (hAm q)).aestronglyMeasurable (K * K)
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hA p Z) (hA q Z) (abs_nonneg _) hK0)
  have hb : a₄ - 2 * c * a₂ + c ^ 2 ≤ B := by
    have e : a₄ - 2 * c * a₂ + c ^ 2 = (a₄ - c ^ 2) - 2 * c * (a₂ - c) := by ring
    rw [e]
    refine (le_abs_self _).trans ((abs_sub _ _).trans (le_of_eq ?_))
    rw [abs_mul, abs_mul, abs_two]
  have hterm : ∀ p ∈ S, ∀ q ∈ S, ∫ Z, A p Z * A q Z ∂P ≤
      (if (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) then K ^ 2 else 0) + B := by
    intro p hp q hq
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
    have hq' : q.1 ≠ q.2 := (Finset.mem_filter.1 hq).2.ne
    split_ifs with hov
    · calc ∫ Z, A p Z * A q Z ∂P ≤ ∫ _Z, K ^ 2 ∂P := by
            refine integral_mono (hint p q) (integrable_const _) fun Z => ?_
            have := mul_le_mul (hA p Z) (hA q Z) (abs_nonneg _) hK0
            rw [← abs_mul] at this
            nlinarith [le_abs_self (A p Z * A q Z)]
        _ = K ^ 2 := by simp
        _ ≤ K ^ 2 + B := by linarith
    · rw [zero_add]
      have := integral_centred_mul_exch hN hP hgm hM c hp' hq' hov
      simp only [hAdef]
      rw [this]
      exact hb
  have hcardS : (S.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := card_pairs_lt N
  have hcardS2 : (S.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    rw [hcardS]; nlinarith
  have hrow : ∀ p ∈ S, ∑ q ∈ S, ∫ Z, A p Z * A q Z ∂P ≤ 4 * N * K ^ 2 + S.card * B := by
    intro p hp
    calc ∑ q ∈ S, ∫ Z, A p Z * A q Z ∂P
        ≤ ∑ q ∈ S, ((if (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) then K ^ 2 else 0) + B) :=
          Finset.sum_le_sum fun q hq => hterm p hp q hq
      _ = ∑ q ∈ S, (if (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) then K ^ 2 else 0) +
            S.card * B := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)),
            (if (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) then K ^ 2 else 0) + S.card * B := by
          exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by split_ifs <;> positivity) _
      _ = ((Finset.univ.filter fun q : Fin N × Fin N =>
            q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2).card : ℝ) * K ^ 2 + S.card * B := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * N) * K ^ 2 + S.card * B := by
          gcongr
          exact card_overlap_le N p
  have hsq : ∫ Z, (∑ p ∈ S, A p Z) ^ 2 ∂P ≤ 2 * (N : ℝ) ^ 3 * K ^ 2 + (N : ℝ) ^ 4 / 4 * B := by
    have hexp : ∀ Z, (∑ p ∈ S, A p Z) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, A p Z * A q Z := fun Z => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
    calc ∑ p ∈ S, ∫ Z, ∑ q ∈ S, A p Z * A q Z ∂P
        = ∑ p ∈ S, ∑ q ∈ S, ∫ Z, A p Z * A q Z ∂P := Finset.sum_congr rfl fun p _ =>
          integral_finsetSum _ fun q _ => hint p q
      _ ≤ ∑ _p ∈ S, (4 * N * K ^ 2 + S.card * B) := Finset.sum_le_sum hrow
      _ = S.card * (4 * N * K ^ 2 + S.card * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) ^ 2 / 2) * (4 * N * K ^ 2 + ((N : ℝ) ^ 2 / 2) * B) := by
          have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
          gcongr
      _ = 2 * (N : ℝ) ^ 3 * K ^ 2 + (N : ℝ) ^ 4 / 4 * B := by ring
  -- the centred form of the normalised pair sum
  have hX : ∀ Z : Config d N, ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, g (Z p.1, Z p.2) - c / 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, A p Z - c / (2 * N) := by
    intro Z
    have e : ∑ p ∈ S, A p Z = ∑ p ∈ S, g (Z p.1, Z p.2) - S.card * c := by
      simp only [hAdef, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [e, hcardS]
    field_simp
    ring
  simp_rw [hX]
  have hpt : ∀ Z : Config d N, (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, A p Z - c / (2 * N)) ^ 2 ≤
      2 * (((N : ℝ) ^ 2)⁻¹) ^ 2 * (∑ p ∈ S, A p Z) ^ 2 + 2 * (c / (2 * N)) ^ 2 := by
    intro Z
    nlinarith [sq_nonneg (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, A p Z + c / (2 * N))]
  have hSm : Measurable fun Z => ∑ p ∈ S, A p Z := Finset.measurable_sum _ fun p _ => hAm p
  have hSb : ∀ Z, |∑ p ∈ S, A p Z| ≤ S.card * K := fun Z =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ p ∈ S, |A p Z| ≤ ∑ _p ∈ S, K := Finset.sum_le_sum fun p _ => hA p Z
        _ = S.card * K := by rw [Finset.sum_const, nsmul_eq_mul])
  have hS2i : Integrable (fun Z => (∑ p ∈ S, A p Z) ^ 2) P :=
    Integrable.of_bound (hSm.pow_const 2).aestronglyMeasurable ((S.card * K) ^ 2)
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSb Z) 2)
  have hXi : Integrable (fun Z => (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, A p Z - c / (2 * N)) ^ 2) P :=
    Integrable.of_bound (((measurable_const.mul hSm).sub measurable_const).pow_const 2).aestronglyMeasurable
      ((((N : ℝ) ^ 2)⁻¹ * (S.card * K) + |c / (2 * N)|) ^ 2)
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hSb Z) (by positivity))
  calc ∫ Z, (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, A p Z - c / (2 * N)) ^ 2 ∂P
      ≤ ∫ Z, (2 * (((N : ℝ) ^ 2)⁻¹) ^ 2 * (∑ p ∈ S, A p Z) ^ 2 + 2 * (c / (2 * N)) ^ 2) ∂P :=
        integral_mono hXi ((hS2i.const_mul _).add (integrable_const _)) hpt
    _ = 2 * (((N : ℝ) ^ 2)⁻¹) ^ 2 * ∫ Z, (∑ p ∈ S, A p Z) ^ 2 ∂P + 2 * (c / (2 * N)) ^ 2 := by
        rw [integral_add (hS2i.const_mul _) (integrable_const _), integral_const_mul, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]
    _ ≤ 2 * (((N : ℝ) ^ 2)⁻¹) ^ 2 * (2 * (N : ℝ) ^ 3 * K ^ 2 + (N : ℝ) ^ 4 / 4 * B) +
          2 * (c / (2 * N)) ^ 2 := by gcongr
    _ = 4 * K ^ 2 / N + B / 2 + c ^ 2 / (2 * (N : ℝ) ^ 2) := by field_simp; ring
    _ ≤ 2 * B + 9 * K ^ 2 / N := by
        have hc2 : c ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
        have h1 : c ^ 2 / (2 * (N : ℝ) ^ 2) ≤ K ^ 2 / N := by
          rw [div_le_div_iff₀ (by positivity) hNpos]
          nlinarith [sq_nonneg (K : ℝ), mul_le_mul hc2 hN1 (by positivity) (sq_nonneg K)]
        have h2' : 4 * K ^ 2 / N + K ^ 2 / N ≤ 9 * K ^ 2 / N := by
          rw [← add_div]; gcongr; nlinarith [sq_nonneg K]
        linarith
    _ = _ := by rw [hB]; ring

/-- **Fv3**, `L¹` form. -/
theorem integral_abs_pairSum_exch_le {N : ℕ} (hN : 4 ≤ N) {P : Measure (Config d N)}
    [IsProbabilityMeasure P] (hP : IsSymmetric P) {g : Phase d × Phase d → ℝ} (hgm : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (c : ℝ) :
    ∫ Z, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        g (Z p.1, Z p.2) - c / 2| ∂P ≤
      Real.sqrt (2 * |∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(margLE 4 hN P) - c ^ 2| +
        4 * |c| * |∫ W, g (W 0, W 1) ∂(margLE 2 (le_trans (by norm_num) hN) P) - c| +
        9 * (M + |c| + 1) ^ 2 / N) := by
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set R := 2 * |∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(margLE 4 hN P) - c ^ 2| +
    4 * |c| * |∫ W, g (W 0, W 1) ∂(margLE 2 (le_trans (by norm_num) hN) P) - c| +
    9 * (M + |c| + 1) ^ 2 / N with hR
  have hRpos : 0 < R := by
    have : 0 < 9 * (M + |c| + 1) ^ 2 / N := by positivity
    have h1 : 0 ≤ 2 * |∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(margLE 4 hN P) - c ^ 2| := by positivity
    have h2 : 0 ≤ 4 * |c| * |∫ W, g (W 0, W 1) ∂(margLE 2 (le_trans (by norm_num) hN) P) - c| := by
      positivity
    linarith
  have hm : Measurable fun Z : Config d N => ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, g (Z p.1, Z p.2) - c / 2 :=
    (measurable_const.mul (Finset.measurable_sum _ fun p _ => hgm.comp (by fun_prop))).sub
      measurable_const
  have hbd : ∀ Z : Config d N, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, g (Z p.1, Z p.2) - c / 2| ≤
      ((N : ℝ) ^ 2)⁻¹ * (S.card * M) + |c / 2| := fun Z => by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    calc ∑ p ∈ S, |g (Z p.1, Z p.2)| ≤ ∑ _p ∈ S, M := Finset.sum_le_sum fun p _ => hM _
      _ = S.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have hX2 : Integrable (fun Z : Config d N =>
      (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, g (Z p.1, Z p.2) - c / 2) ^ 2) P :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
      ((((N : ℝ) ^ 2)⁻¹ * (S.card * M) + |c / 2|) ^ 2) (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd Z) 2)
  refine integral_abs_le_of_integral_sq_le hX2 (Real.sqrt_pos.2 hRpos) ?_
  rw [Real.sq_sqrt hRpos.le]
  refine (integral_sq_pairSum_exch_le hN hP hgm hM c).trans ?_
  rw [hR]
  have : 9 * (M + |c|) ^ 2 / N ≤ 9 * (M + |c| + 1) ^ 2 / N :=
    (div_le_div_iff_of_pos_right hNpos).2 (by nlinarith [abs_nonneg c])
  linarith

/-- The pair moment of the product law. -/
theorem integral_pair_prodLaw (f : Phase d → ℝ) [IsProbabilityMeasure (densMeas f)]
    {g : Phase d × Phase d → ℝ} (hgm : Measurable g) :
    ∫ W, g (W 0, W 1) ∂(prodLaw f 2) = ∫ x, g x ∂((densMeas f).prod (densMeas f)) :=
  integral_pair_pi (densMeas f) (N := 2) (i := 0) (j := 1) (by decide) hgm

/-- The four-label moment of the product law factorises. -/
theorem integral_quad_prodLaw (f : Phase d → ℝ) [IsProbabilityMeasure (densMeas f)]
    {g : Phase d × Phase d → ℝ} (hgm : Measurable g) :
    ∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(prodLaw f 4) =
      (∫ x, g x ∂((densMeas f).prod (densMeas f))) ^ 2 := by
  set ν := densMeas f
  have hind := (restore_iIndep_pi ν 4).indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h2 := hind.comp hgm hgm
  have key := h2.integral_fun_mul_eq_mul_integral
    (hgm.comp (by fun_prop)).aestronglyMeasurable (hgm.comp (by fun_prop)).aestronglyMeasurable
  have e1 := integral_pair_pi ν (N := 4) (i := 0) (j := 1) (by decide) hgm
  have e2 := integral_pair_pi ν (N := 4) (i := 2) (j := 3) (by decide) hgm
  simp only [Function.comp_apply] at key
  rw [prodLaw, sq]
  exact key.trans (by rw [e1, e2])

/-- Pinsker step (lane H's staged `sq_integral_sub_le_klDiv`): a bounded test function under
small relative entropy. -/
theorem abs_integral_sub_le_of_klDiv {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ : α → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) {η : ℝ} (hη : 0 ≤ η)
    (hKL : InformationTheory.klDiv μ ν ≤ ENNReal.ofReal η) :
    |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ M * Real.sqrt (2 * η) := by
  have hM0 : 0 ≤ M := by
    by_contra h
    push Not at h
    have hempty : (Set.univ : Set α) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x _ => by linarith [hM x, abs_nonneg (φ x)]
    have := measure_univ (μ := μ)
    rw [hempty, measure_empty] at this
    exact zero_ne_one this
  have hab : ∀ x, φ x ∈ Icc (-M) M := fun x => abs_le.1 (hM x)
  have h := KineticRiesz.Impl.LaneH.sq_integral_sub_le_klDiv (μ := μ) (ν := ν) hφ hab
  have h' : ENNReal.ofReal ((∫ x, φ x ∂μ - ∫ x, φ x ∂ν) ^ 2) ≤
      ENNReal.ofReal ((M - -M) ^ 2 / 2 * η) := by
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hKL _
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  have e : (M - -M) ^ 2 / 2 * η = M ^ 2 * (2 * η) := by ring
  rw [e] at h'
  calc |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ Real.sqrt (M ^ 2 * (2 * η)) := Real.abs_le_sqrt h'
    _ = M * Real.sqrt (2 * η) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]

/-- **Fv3**, relative-entropy form: if the two- and four-label marginals of a symmetric law are
`η`-close in relative entropy to the product law, the normalised pair sum of a bounded kernel is
`L¹`-close to half its product-law mean. -/
theorem integral_abs_pairSum_exch_le_of_klDiv {N : ℕ} (hN : 4 ≤ N) {P : Measure (Config d N)}
    [IsProbabilityMeasure P] (hP : IsSymmetric P) (f : Phase d → ℝ)
    [IsProbabilityMeasure (densMeas f)] {g : Phase d × Phase d → ℝ} (hgm : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) {η : ℝ} (hη : 0 ≤ η)
    (h2KL : InformationTheory.klDiv (margLE 2 (le_trans (by norm_num) hN) P) (prodLaw f 2) ≤
      ENNReal.ofReal η)
    (h4KL : InformationTheory.klDiv (margLE 4 hN P) (prodLaw f 4) ≤ ENNReal.ofReal η) :
    ∫ Z, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        g (Z p.1, Z p.2) - (∫ x, g x ∂((densMeas f).prod (densMeas f))) / 2| ∂P ≤
      Real.sqrt (6 * M ^ 2 * Real.sqrt (2 * η) + 9 * (2 * M + 1) ^ 2 / N) := by
  have h2 : 2 ≤ N := le_trans (by norm_num) hN
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set c := ∫ x, g x ∂((densMeas f).prod (densMeas f)) with hc
  have hcM : |c| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := (densMeas f).prod (densMeas f)) (f := g) (C := M)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
    simpa [Real.norm_eq_abs] using this
  have : IsProbabilityMeasure (margLE 2 h2 P) := by rw [margLE]; infer_instance
  have : IsProbabilityMeasure (margLE 4 hN P) := by rw [margLE]; infer_instance
  have : IsProbabilityMeasure (prodLaw f 2) := by rw [prodLaw]; infer_instance
  have : IsProbabilityMeasure (prodLaw f 4) := by rw [prodLaw]; infer_instance
  have hF2 : Measurable fun W : Config d 2 => g (W 0, W 1) := by fun_prop
  have hF4 : Measurable fun W : Config d 4 => g (W 0, W 1) * g (W 2, W 3) := by fun_prop
  have e2 := abs_integral_sub_le_of_klDiv hF2 (fun W => hM _) hη h2KL
  have e4 := abs_integral_sub_le_of_klDiv hF4 (M := M * M) (fun W => by
    rw [abs_mul]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0) hη h4KL
  rw [integral_pair_prodLaw f hgm] at e2
  rw [integral_quad_prodLaw f hgm] at e4
  refine (integral_abs_pairSum_exch_le hN hP hgm hM c).trans (Real.sqrt_le_sqrt ?_)
  have hs : 0 ≤ Real.sqrt (2 * η) := Real.sqrt_nonneg _
  have t1 : 2 * |∫ W, g (W 0, W 1) * g (W 2, W 3) ∂(margLE 4 hN P) - c ^ 2| ≤
      2 * (M * M * Real.sqrt (2 * η)) := by linarith
  have t2 : 4 * |c| * |∫ W, g (W 0, W 1) ∂(margLE 2 h2 P) - c| ≤
      4 * M * (M * Real.sqrt (2 * η)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcM (by norm_num)) e2 (abs_nonneg _) (by positivity)
  have t3 : 9 * (M + |c| + 1) ^ 2 / N ≤ 9 * (2 * M + 1) ^ 2 / N :=
    (div_le_div_iff_of_pos_right hNpos).2 (by nlinarith [abs_nonneg c])
  nlinarith

/-- **Fv3**, one-label mean form (the kinetic energy: "the same argument with two labels"), through
the pair kernel `(φ x + φ y)/2` as in the staged `tendsto_mean_L1`. -/
theorem integral_abs_mean_exch_le_of_klDiv {N : ℕ} (hN : 4 ≤ N) {P : Measure (Config d N)}
    [IsProbabilityMeasure P] (hP : IsSymmetric P) (f : Phase d → ℝ)
    [IsProbabilityMeasure (densMeas f)] {φ : Phase d → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hM : ∀ z, |φ z| ≤ M) {η : ℝ} (hη : 0 ≤ η)
    (h2KL : InformationTheory.klDiv (margLE 2 (le_trans (by norm_num) hN) P) (prodLaw f 2) ≤
      ENNReal.ofReal η)
    (h4KL : InformationTheory.klDiv (margLE 4 hN P) (prodLaw f 4) ≤ ENNReal.ofReal η) :
    ∫ Z, |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - (∫ z, φ z ∂(densMeas f)) / 2| ∂P ≤
      Real.sqrt (6 * M ^ 2 * Real.sqrt (2 * η) + 9 * (2 * M + 1) ^ 2 / N) + M / (2 * N) := by
  set ν := densMeas f
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  set k : Phase d × Phase d → ℝ := fun x => (φ x.1 + φ x.2) / 2 with hkdef
  have hkm : Measurable k := ((hφ.comp measurable_fst).add (hφ.comp measurable_snd)).div_const 2
  have hkM : ∀ x, |k x| ≤ M := fun x => by
    simp only [hkdef, abs_div, abs_two]
    have := (abs_add_le (φ x.1) (φ x.2)).trans (add_le_add (hM x.1) (hM x.2))
    linarith
  have hφi : Integrable φ ν := Integrable.of_bound hφ.aestronglyMeasurable M
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM z)
  have hkint : ∫ x, k x ∂(ν.prod ν) = ∫ z, φ z ∂ν := by
    simp only [hkdef]
    rw [integral_div, integral_add (hφi.comp_fst ν) (hφi.comp_snd ν), integral_fun_fst,
      integral_fun_snd]
    simp
  have hpair := integral_abs_pairSum_exch_le_of_klDiv hN hP f hkm hkM hη h2KL h4KL
  rw [hkint] at hpair
  set c := ∫ z, φ z ∂ν
  have hid : ∀ Z : Config d N, ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, k (Z p.1, Z p.2) =
      ((N : ℝ) - 1) / (2 * N ^ 2) * ∑ i, φ (Z i) := by
    intro Z
    simp only [hkdef]
    rw [← Finset.sum_div, sum_pairs_add N (fun i => φ (Z i))]
    field_simp
  have hpt : ∀ Z : Config d N, |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - c / 2| ≤
      |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, k (Z p.1, Z p.2) - c / 2| + M / (2 * N) := by
    intro Z
    rw [hid]
    have e : (2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - c / 2 =
        (((N : ℝ) - 1) / (2 * N ^ 2) * ∑ i, φ (Z i) - c / 2) + (2 * (N : ℝ) ^ 2)⁻¹ * ∑ i, φ (Z i) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos (by positivity)]
    have hs : |∑ i, φ (Z i)| ≤ N * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |φ (Z i)| ≤ ∑ _i : Fin N, M := Finset.sum_le_sum fun i _ => hM _
        _ = N * M := by simp
    calc (2 * (N : ℝ) ^ 2)⁻¹ * |∑ i, φ (Z i)| ≤ (2 * (N : ℝ) ^ 2)⁻¹ * (N * M) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = M / (2 * N) := by field_simp
  have hm0 : Measurable fun Z : Config d N => ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, k (Z p.1, Z p.2) - c / 2 :=
    (measurable_const.mul (Finset.measurable_sum _ fun p _ =>
      hkm.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)))).sub measurable_const
  have hm : Measurable fun Z : Config d N => |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, k (Z p.1, Z p.2) - c / 2| :=
    continuous_abs.measurable.comp hm0
  have hbd : ∀ Z : Config d N, ‖|((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, k (Z p.1, Z p.2) - c / 2|‖ ≤
      ((N : ℝ) ^ 2)⁻¹ * (S.card * M) + |c / 2| := fun Z => by
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    calc ∑ p ∈ S, |k (Z p.1, Z p.2)| ≤ ∑ _p ∈ S, M := Finset.sum_le_sum fun p _ => hkM _
      _ = S.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have hi1 : Integrable (fun Z : Config d N =>
      |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, k (Z p.1, Z p.2) - c / 2|) P :=
    Integrable.of_bound hm.aestronglyMeasurable _ (Eventually.of_forall hbd)
  calc ∫ Z, |(2 * (N : ℝ))⁻¹ * ∑ i, φ (Z i) - c / 2| ∂P
      ≤ ∫ Z, (|((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, k (Z p.1, Z p.2) - c / 2| + M / (2 * N)) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (hi1.add (integrable_const _)) (Eventually.of_forall hpt)
    _ = ∫ Z, |((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, k (Z p.1, Z p.2) - c / 2| ∂P + M / (2 * N) := by
        rw [integral_add hi1 (integrable_const _), integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]
    _ ≤ _ := add_le_add hpair le_rfl

end KineticRiesz.Impl.LaneG.Failure
