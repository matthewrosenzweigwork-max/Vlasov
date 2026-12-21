module

public import KineticRiesz.Impl.LaneG.FailEntZeroMixUpper
public import KineticRiesz.Impl.LaneG.FailEntI4KPos
public import KineticRiesz.Impl.LaneG.FailFiv5Defs

/-!
# th:failure (iv), Fiv5a (sec:logpair, source l.6474-6505): I4-K at `s = 0` from I3-Dk and the repeated-pair bound (lane G)

Split of the fixed marginal by the label pattern (`klDiv_margLE_symmLaw_le`):
* good labels (distinct groups): `klDiv_goodMarg_le_of_I3Dk` (`hI3` = [I3K0] of Workers/F/shared/FIV5_IFACES.lean.txt 676d1dbe);
* two or more repeated groups (`B2`, weight `#B2 ≤ k⁴ N!/((N-3)(N-1))`, `card_twoPairs_labels_mul_le`): each costs at most
  `KL(failMix | f^{⊗N})/⌊n/k⌋` (`nat_div_mul_klDiv_labelSum_le`) and `KL(failMix) ≤ C N²` is the UNCONDITIONAL
  `klDiv_failMix_le_zero` (MISSING-1): total `O(k⁵/n) → 0`;
* exactly one repeated group (`B1`, weight `#B1 ≤ k² N!/(N-1)`, `card_repeated_mul_le`): each label permutation in `B1` costs at
  most `ε' n` eventually (`hB1`, the per-label form of the 5h output), total `k² ε'`.

* `failure_I4K_zero_of_I3Dk_B1` — CONDITIONAL helper (distinct name; never a provider; not counted): premises `hI3` (I3K0 verbatim,
  generated) and `hB1` (the per-label repeated-pair entropy bound, the form in which the source uses l.6503-6505 and l.6735-6739).
  Conclusion: [I4K0] verbatim, generated. Generator Workers/G/tools/mk_i4kzero.py.

Author G; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology Real InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat

variable {d : ℕ}

/-- **Fiv5a core.** CONDITIONAL on I3-Dk at `s = 0` (`hI3`, [I3K0] verbatim) and on the per-label repeated-pair bound `hB1`
(a label pattern with a repeated group and no second repeated pair has entropy `≤ ε n` eventually). -/
theorem failure_I4K_zero_of_I3Dk_B1 (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ)
    (hI3 :
      ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        ∀ hk : k ≤ grpSize d * n,
          ENNReal.ofReal (1 - ε) •
              ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k =>
                      grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
                ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                  (failMix δ 0 j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
            prodLaw (failF δ 0) k)
    (hB1 : ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n, ∀ σ : Equiv.Perm (Fin (grpSize d * n)),
        (∃ a b : Fin k, a ≠ b ∧ grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) =
            grpIdx (m := grpSize d) (σ (Fin.castLE hk b))) →
        (¬ ∃ a b c e : Fin k, a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧
            grpIdx (m := grpSize d) (σ (Fin.castLE hk c)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk e)) ∧
            grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk b))) →
        klDiv ((failMix δ 0 j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i)))
          (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal (ε * n)) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        klDiv (margLE k hk (failLaw δ 0 j lam n)) (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal ε := by
  classical
  intro lam hlam k hk1 ε hε
  have hm := grpSize_two hd
  have hsr : (0 < (0 : ℝ) ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) := Or.inr ⟨rfl, hd⟩
  have hf : IsProbDensity (failF δ 0) := (failF_pair_isProbDensity hd hδ).1
  have := KineticRiesz.LaneE.densMeas_isProbabilityMeasure hf
  have hgood := klDiv_goodMarg_le_of_I3Dk hsr hδ hf hI3 lam hlam k hk1 (ε / 2) (by linarith)
  obtain ⟨C, hC, hCKL⟩ := klDiv_failMix_le_zero δ hd hlam hδ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hε' : 0 < ε / (4 * (k : ℝ) ^ 2) := by positivity
  have hB1e : ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ grpSize d * n,
      ∀ σ : Equiv.Perm (Fin (grpSize d * n)),
        (∃ a b : Fin k, a ≠ b ∧ grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) =
            grpIdx (m := grpSize d) (σ (Fin.castLE hk b))) →
        (¬ ∃ a b c e : Fin k, a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧
            grpIdx (m := grpSize d) (σ (Fin.castLE hk c)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk e)) ∧
            grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk b))) →
        klDiv ((failMix δ 0 j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i)))
          (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal (ε / (4 * (k : ℝ) ^ 2) * n) := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      refine Eventually.of_forall fun j => Eventually.of_forall fun n hk σ hrep => ?_
      obtain ⟨a, b, hab, -⟩ := hrep
      exact absurd (Subsingleton.elim a b) hab
    · exact hB1 lam hlam k hk2 _ hε'
  filter_upwards [hgood, hB1e] with j hj hb1
  filter_upwards [hj, hb1, eventually_isProbabilityMeasure_failMix hsr hδ j lam, hCKL j,
    eventually_ge_atTop (2 * k + 3), eventually_ge_atTop ⌈32 * C * (k : ℝ) ^ 5 / ε⌉₊]
    with n hjn hbn hP hKLn hn hnbig hk
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  set N := grpSize d * n with hNdef
  have hN : N = 2 * n := by rw [hNdef, hm]
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf k
  have := isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw_pair (lam := lam) hd hδ N
  rw [failLaw_eq_symmLaw_failMix]
  refine (klDiv_margLE_symmLaw_le k hk (failMix δ 0 j lam n) (prodLaw (failF δ 0) k)
    (fun σ => Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i)))).trans ?_
  rw [show ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf]
  refine add_le_add (hjn hk) ?_
  -- the bad labels
  set B := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
    (fun σ => ¬ Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))) with hB
  set T2 : Equiv.Perm (Fin N) → Prop := fun σ => ∃ a b c e : Fin k, a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ a ≠ e ∧
    b ≠ c ∧ b ≠ e ∧
    grpIdx (m := grpSize d) (σ (Fin.castLE hk c)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk e)) ∧
    grpIdx (m := grpSize d) (σ (Fin.castLE hk a)) = grpIdx (m := grpSize d) (σ (Fin.castLE hk b)) with hT2
  set KLσ : Equiv.Perm (Fin N) → ℝ≥0∞ := fun σ =>
    klDiv ((failMix δ 0 j lam n).map fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))
      (prodLaw (failF δ 0) k) with hKLσ
  set B2 := B.filter T2 with hB2
  set B1 := B.filter (fun σ => ¬ T2 σ) with hB1s
  have hsplit : ∑ σ ∈ B2, KLσ σ + ∑ σ ∈ B1, KLσ σ = ∑ σ ∈ B, KLσ σ :=
    Finset.sum_filter_add_sum_filter_not B T2 KLσ
  have hUc : ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞) = (N.factorial : ℝ≥0∞) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hNr : (N : ℝ) = 2 * n := by rw [hN]; push_cast; ring
  have hq1 : 1 ≤ n / k := (Nat.one_le_div_iff (by omega)).2 hkn
  set q : ℕ := n / k with hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqn : n ≤ 2 * (k * q) := by
    have h1 := Nat.div_add_mod n k
    have h2 := Nat.mod_lt n (show 0 < k by omega)
    have h3 : k ≤ k * q := Nat.le_mul_of_pos_right k hq1
    rw [← hq] at h1
    omega
  have hqinv : (q : ℝ)⁻¹ ≤ 2 * k / n := by
    rw [inv_le_iff_one_le_mul₀ hq0, div_mul_eq_mul_div, le_div_iff₀ hn0, one_mul]
    have : (n : ℝ) ≤ 2 * (k * q) := by exact_mod_cast hqn
    linarith
  have hqne : ((q : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have e1 : ((q : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((q : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_natCast]
  have e2 : ∀ S : Finset (Equiv.Perm (Fin N)), ((S.card : ℝ≥0∞) /
      ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)) =
      ENNReal.ofReal ((S.card : ℝ) / (N.factorial : ℝ)) := fun S => by
    rw [ENNReal.ofReal_div_of_pos hfac, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, hUc]
  -- B2: two or more repeated groups
  have hB2le : ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ * ∑ σ ∈ B2, KLσ σ ≤
      ENNReal.ofReal (ε / 4) := by
    have hlab := nat_div_mul_klDiv_labelSum_le hkn hk (failF δ 0) (failMix δ 0 j lam n)
      (failMix_map_grpLift hsr hlam δ j n) B2
    have hc2 : B2.card * ((N - 3) * (N - 1)) ≤ k * k * k * k * ((grpSize d - 1) * (grpSize d - 1)) *
        N.factorial :=
      (Nat.mul_le_mul_right _ (Finset.card_le_card (fun σ hσ => (Finset.mem_filter.1 hσ).2 |> fun h =>
        Finset.mem_filter.2 ⟨Finset.mem_univ σ, h⟩))).trans
        (card_twoPairs_labels_mul_le (grpIdx (m := grpSize d) (n := n)) (grpSize d)
          (fun x => (card_fiber_finProdFinEquiv (grpSize d) n x).le) k hk)
    have hg1 : grpSize d - 1 = 1 := by rw [hm]
    rw [hg1] at hc2
    have hc3 : ((N - 3 : ℕ) : ℝ) = 2 * n - 3 := by
      rw [Nat.cast_sub (by omega), hN]; push_cast; ring
    have hc1 : ((N - 1 : ℕ) : ℝ) = 2 * n - 1 := by
      rw [Nat.cast_sub (by omega), hN]; push_cast; ring
    have hc2r : (B2.card : ℝ) * ((2 * n - 3) * (2 * n - 1)) ≤ (k : ℝ) ^ 4 * (N.factorial : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hc2
      push_cast [hc3, hc1] at this
      nlinarith [this]
    have hnn : (n : ℝ) ^ 2 ≤ (2 * n - 3) * (2 * n - 1) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      nlinarith
    have hx2 : (B2.card : ℝ) / (N.factorial : ℝ) * (n : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hfac]
      have : (B2.card : ℝ) * (n : ℝ) ^ 2 ≤ (B2.card : ℝ) * ((2 * n - 3) * (2 * n - 1)) :=
        mul_le_mul_of_nonneg_left hnn (Nat.cast_nonneg _)
      linarith
    have hx20 : 0 ≤ (B2.card : ℝ) / (N.factorial : ℝ) := div_nonneg (Nat.cast_nonneg _) hfac.le
    have hx2le : (B2.card : ℝ) / (N.factorial : ℝ) ≤ (k : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hx2
    have hCR : 0 ≤ C * (N : ℝ) ^ 2 := mul_nonneg hC.le (sq_nonneg _)
    have hreal : (q : ℝ)⁻¹ * ((B2.card : ℝ) / (N.factorial : ℝ) * (C * (N : ℝ) ^ 2)) ≤ ε / 4 := by
      have hbig : 32 * C * (k : ℝ) ^ 5 / ε ≤ n := (Nat.ceil_le).1 hnbig
      have hbig' : 32 * C * (k : ℝ) ^ 5 ≤ n * ε := (div_le_iff₀ hε).1 hbig
      calc (q : ℝ)⁻¹ * ((B2.card : ℝ) / (N.factorial : ℝ) * (C * (N : ℝ) ^ 2))
          ≤ (2 * k / n) * (((k : ℝ) ^ 4 / (n : ℝ) ^ 2) * (C * (N : ℝ) ^ 2)) :=
            mul_le_mul hqinv (mul_le_mul_of_nonneg_right hx2le hCR) (mul_nonneg hx20 hCR) (by positivity)
        _ = 8 * C * (k : ℝ) ^ 5 / n := by rw [hNr]; field_simp; ring
        _ ≤ ε / 4 := by
            rw [div_le_iff₀ hn0]; nlinarith [hbig']
    calc ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ * ∑ σ ∈ B2, KLσ σ
        = ((q : ℕ) : ℝ≥0∞)⁻¹ * (((q : ℕ) : ℝ≥0∞) *
            (((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ * ∑ σ ∈ B2, KLσ σ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hqne (ENNReal.natCast_ne_top q), one_mul]
      _ ≤ ((q : ℕ) : ℝ≥0∞)⁻¹ * (((B2.card : ℝ≥0∞) /
            ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)) *
            ENNReal.ofReal (C * (N : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          exact hlab.trans (mul_le_mul_of_nonneg_left hKLn bot_le)
      _ = ENNReal.ofReal ((q : ℝ)⁻¹ * ((B2.card : ℝ) / (N.factorial : ℝ) * (C * (N : ℝ) ^ 2))) := by
          rw [e1, e2, ENNReal.ofReal_mul (inv_nonneg.2 hq0.le), ENNReal.ofReal_mul hx20]
      _ ≤ ENNReal.ofReal (ε / 4) := ENNReal.ofReal_le_ofReal hreal
  -- B1: exactly one repeated group
  have hB1le : ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ * ∑ σ ∈ B1, KLσ σ ≤
      ENNReal.ofReal (ε / 4) := by
    have hsum : ∑ σ ∈ B1, KLσ σ ≤ B1.card * ENNReal.ofReal (ε / (4 * (k : ℝ) ^ 2) * n) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun σ hσ => ?_
      obtain ⟨hσB, hσT⟩ := Finset.mem_filter.1 hσ
      have hσi := (Finset.mem_filter.1 hσB).2
      obtain ⟨a, b', hab, hne⟩ := Function.not_injective_iff.1 hσi
      exact hbn hk σ ⟨a, b', hne, hab⟩ hσT
    have hc : B1.card * (N - 1) ≤ k * k * (grpSize d - 1) * N.factorial :=
      (Nat.mul_le_mul_right _ (Finset.card_le_card (fun σ hσ => by
        obtain ⟨hσB, -⟩ := Finset.mem_filter.1 hσ
        have hσi := (Finset.mem_filter.1 hσB).2
        obtain ⟨a, b', hab, hne⟩ := Function.not_injective_iff.1 hσi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ σ, a, b', hne, hab⟩))).trans
        (card_repeated_mul_le (grpIdx (m := grpSize d) (n := n)) (grpSize d)
          (fun x => (card_fiber_finProdFinEquiv (grpSize d) n x).le) k hk)
    have hg1 : grpSize d - 1 = 1 := by rw [hm]
    rw [hg1, mul_one] at hc
    have hc1 : ((N - 1 : ℕ) : ℝ) = 2 * n - 1 := by
      rw [Nat.cast_sub (by omega), hN]; push_cast; ring
    have hcr : (B1.card : ℝ) * (2 * n - 1) ≤ (k : ℝ) ^ 2 * (N.factorial : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hc
      push_cast [hc1] at this
      nlinarith [this]
    have hx1 : (B1.card : ℝ) / (N.factorial : ℝ) * n ≤ (k : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hfac]
      have h1n : (n : ℝ) ≤ 2 * n - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      have : (B1.card : ℝ) * n ≤ (B1.card : ℝ) * (2 * n - 1) :=
        mul_le_mul_of_nonneg_left h1n (Nat.cast_nonneg _)
      linarith
    have hx10 : 0 ≤ (B1.card : ℝ) / (N.factorial : ℝ) := div_nonneg (Nat.cast_nonneg _) hfac.le
    have hreal : (B1.card : ℝ) / (N.factorial : ℝ) * (ε / (4 * (k : ℝ) ^ 2) * n) ≤ ε / 4 := by
      have : (B1.card : ℝ) / (N.factorial : ℝ) * (ε / (4 * (k : ℝ) ^ 2) * n) =
          ((B1.card : ℝ) / (N.factorial : ℝ) * n) * (ε / (4 * (k : ℝ) ^ 2)) := by ring
      rw [this]
      calc _ ≤ (k : ℝ) ^ 2 * (ε / (4 * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hx1 hε'.le
        _ = ε / 4 := by field_simp
    calc ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ * ∑ σ ∈ B1, KLσ σ
        ≤ ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ *
            (B1.card * ENNReal.ofReal (ε / (4 * (k : ℝ) ^ 2) * n)) := by gcongr
      _ = ((B1.card : ℝ≥0∞) / ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)) *
            ENNReal.ofReal (ε / (4 * (k : ℝ) ^ 2) * n) := by
          rw [ENNReal.div_eq_inv_mul]; ring
      _ = ENNReal.ofReal ((B1.card : ℝ) / (N.factorial : ℝ) * (ε / (4 * (k : ℝ) ^ 2) * n)) := by
          rw [e2, ENNReal.ofReal_mul hx10]
      _ ≤ ENNReal.ofReal (ε / 4) := ENNReal.ofReal_le_ofReal hreal
  show ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ * ∑ σ ∈ B, KLσ σ ≤ _
  rw [← hsplit, mul_add, show ENNReal.ofReal (ε / 2) = ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf]
  exact add_le_add hB2le hB1le

end KineticRiesz.Impl.LaneG.FailEnt
