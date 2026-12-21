module

public import KineticRiesz.Impl.LaneG.FailEntMixK
public import KineticRiesz.Impl.LaneG.FailEntBadMarg
public import KineticRiesz.Impl.LaneG.FailEntMixUpper
public import KineticRiesz.Impl.LaneG.FailEntGoodMarg
public import KineticRiesz.Impl.LaneG.FailEntLabelCount
public import KineticRiesz.LaneG.FailureDataReg
public import KineticRiesz.LaneG.FailureDataDisp

/-!
# th:failure (iv), node Fiv4-B5: I4-K for `s > 0`, pairs (`2 ≤ d`), CONDITIONAL on I3-Dk and Fiii4-pos

Source l.6474-6497. Split of the fixed marginal (`klDiv_margLE_symmLaw_le`) by the label pattern:
* good labels (distinct groups): `klDiv_goodMarg_le_of_I3Dk` (CONDITIONAL on I3-Dk) gives `≤ ε/2`;
* bad labels (a repeated group), weight `#B/N! ≤ k²(m-1)/(N-1)` (`card_repeated_mul_le`): each costs at
  most `KL(full unpermuted law)/⌊n/k⌋` (`nat_div_mul_klDiv_labelSum_le`, padding and exchange), and
  `KL(failMix | f^{⊗N}) ≤ log(K/b^N) = O(N log N)` (`klDiv_failMix_le_of_Fiii4pos`, CONDITIONAL on
  Fiii4-pos, with `K` from `exists_failMix_le_pair`, unconditional via D's `i1pos`). Total
  `O(k³ log N / N) → 0`.

* `eventually_badRate_le` — UNCONDITIONAL (real analysis);
* `log_failMixK_le` — UNCONDITIONAL (the logarithm of the Lebesgue constant);
* `failure_I4K_pair_of_I3Dk_Fiii4pos` — CONDITIONAL helper: `hI3` is the I3-Dk th:failure instantiation
  byte-identical to the staged `klDiv_goodMarg_le_of_I3Dk` premise; `hpos` is Fiii4-pos v2 (LANES 53, C's 03b13d34) byte-identical
  to the `hpos` premise of `klDiv_failLaw_le_of_Fiii4pos_v2` (its `d = 1` guards discharged by `2 ≤ d`) (generator tools/gen_I4KPos.py). Distinct name;
  never a provider; not counted. The conclusion is the FAILURE_SPLIT I4-K body at
  `fc := failF δ s`, `P := failLaw δ s`, `m := grpSize d`.

Author F. Consumer: Fiv6 (I4-K assembly).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology Real InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat

variable {d : ℕ}

/-- The bad-label rate `2k³(C + D log(2n))/n` is eventually below any `ε > 0`. -/
theorem eventually_badRate_le (k : ℕ) (C D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * (k : ℝ) ^ 3 * (C + D * log (2 * (n : ℝ))) / n ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 : Tendsto (fun x : ℝ => 2 * (k : ℝ) ^ 3 * ((C + D * log 2) * x⁻¹ + D * (log x ^ 1 / (1 * x + 0))))
      atTop (𝓝 (2 * (k : ℝ) ^ 3 * ((C + D * log 2) * 0 + D * 0))) :=
    ((h2.const_mul _).add (h1.const_mul D)).const_mul _
  rw [mul_zero, mul_zero, add_zero, mul_zero] at h3
  have h4 := (h3.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)
  filter_upwards [h4, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  refine le_of_eq_of_le ?_ hn.le
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  rw [log_mul two_ne_zero hn0.ne']
  field_simp
  ring

/-- The logarithm of the Lebesgue constant of `exists_failMix_le_pair`, over `b^N`. -/
theorem log_failMixK_le {s c₁ M b : ℝ} (hc₁ : 0 < c₁) (hM : 0 < M) (hb : 0 < b)
    {n : ℕ} (hn : 1 ≤ n) :
    log (2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
          (c₁ * (M * ((((2 * n : ℕ) : ℝ)) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) ^ n) / b ^ (2 * n)) ≤
      n * ((3 * log 2 + |log c₁| + |log M| + 2 * |log b|) + d / s * log (2 * (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; positivity
  have hL : 0 < ((((2 * n : ℕ) : ℝ)) ^ (1 / s)) := rpow_pos_of_pos hN0 _
  have hX : 0 < c₁ * (M * ((((2 * n : ℕ) : ℝ)) ^ (1 / s)) ^ d) / 2 ^ (2 * d) := by positivity
  have hp : (0 : ℝ) < ((1 : ℝ) / 2) ^ (n + 1) := by positivity
  rw [one_div, inv_pow, inv_inv]
  rw [log_div (by positivity) (by positivity), log_mul two_ne_zero (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    log_div (by positivity) (by positivity), log_mul hc₁.ne' (by positivity),
    log_mul hM.ne' (by positivity), log_pow, log_rpow hN0, log_pow]
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hlogn : 0 ≤ log (2 * (n : ℝ)) := log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have ha1 := le_abs_self (log c₁)
  have ha2 := le_abs_self (log M)
  have ha3 := neg_abs_le (log b)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have e1 := mul_le_mul_of_nonneg_left ha1 hn0.le
  have e2 := mul_le_mul_of_nonneg_left ha2 hn0.le
  have e3 := mul_le_mul_of_nonneg_left ha3 hn0.le
  have e4 := mul_le_mul_of_nonneg_right hn1 hl2.le
  have e5 := mul_nonneg (mul_nonneg hn0.le hd0) hl2.le
  have hds : (n : ℝ) * ((d : ℝ) * (1 / s * log (2 * (n : ℝ)))) = n * (d / s * log (2 * (n : ℝ))) := by ring
  linarith

/-- **Fiv4-B5 (I4-K, `s > 0`, pairs).** CONDITIONAL on I3-Dk (`hI3`) and Fiii4-pos v2 (`hpos`), both
verbatim. Never a provider; not counted. -/
theorem failure_I4K_pair_of_I3Dk_Fiii4pos (δ : FailData d) {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hδ : IsFailData d s δ)
    (hI3 :
      ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        ∀ hk : k ≤ grpSize d * n,
          ENNReal.ofReal (1 - ε) •
              ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k =>
                      grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
                ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                  (failMix δ s j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
            prodLaw (failF δ s) k)
    (hpos :
  (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) → IsFailData d s δ →
  (d = 1 → IsFailData1Reg d s δ) →
  (d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
    u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) →
  ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ Z ∂(failLaw δ s j lam n), ∀ i, b ≤ failF δ s (Z i)) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        klDiv (margLE k hk (failLaw δ s j lam n)) (prodLaw (failF δ s) k) ≤ ENNReal.ofReal ε := by
  classical
  intro lam hlam k hk1 ε hε
  have hm := grpSize_two hd
  have hsr : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have hf : IsProbDensity (failF δ s) := (failF_pair_isProbDensity hd hδ).1
  have := KineticRiesz.LaneE.densMeas_isProbabilityMeasure hf
  have hpos1 := fun h₁ h₂ => hpos h₁ h₂ (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
  have hgood := klDiv_goodMarg_le_of_I3Dk hsr hδ hf hI3 lam hlam k hk1 (ε / 2) (by linarith)
  filter_upwards [hgood] with j hj
  obtain ⟨c₁, M, hc₁, hM, hK⟩ := exists_failMix_le_pair δ hd hs hsd hlam hδ j
  obtain ⟨b, hb, hB4⟩ := klDiv_failMix_le_of_Fiii4pos δ s hpos1 hsr hδ hf j hlam
  set C : ℝ := 3 * log 2 + |log c₁| + |log M| + 2 * |log b| with hC
  have hC0 : 0 ≤ C := by have := log_pos one_lt_two; positivity
  filter_upwards [hj, hK, hB4, eventually_badRate_le k C (d / s) (show 0 < ε / 2 by linarith),
    eventually_ge_atTop (2 * k)] with n hjn hKn hB4n hr hn hk
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  obtain ⟨hP, hKle⟩ := hKn
  set N := grpSize d * n with hNdef
  have hN : N = 2 * n := by rw [hNdef, hm]
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf k
  have := isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw_pair (lam := lam) hd hδ N
  rw [failLaw_eq_symmLaw_failMix]
  refine (klDiv_margLE_symmLaw_le k hk (failMix δ s j lam n) (prodLaw (failF δ s) k)
    (fun σ => Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i)))).trans ?_
  rw [show ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf]
  refine add_le_add (hjn hk) ?_
  -- the bad labels
  set Kn : ℝ := 2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
    (c₁ * (M * (((N : ℕ) : ℝ) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) ^ n) with hKndef
  have hKn0 : 0 ≤ Kn := by positivity
  have hfull := hB4n univ Kn MeasurableSet.univ hKn0 hP hKle (by simp)
  set B := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
    (fun σ => ¬ Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))) with hB
  have hlab := nat_div_mul_klDiv_labelSum_le hkn hk (failF δ s) (failMix δ s j lam n)
    (failMix_map_grpLift hsr hlam δ j n) B
  -- the weight `#B (N - 1) ≤ k² N!`
  have hcard : B.card * (N - 1) ≤ k * k * (grpSize d - 1) * N.factorial := by
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (card_repeated_mul_le (grpIdx (m := grpSize d) (n := n)) (grpSize d)
        (fun x => (card_fiber_finProdFinEquiv (grpSize d) n x).le) k hk)
    intro σ hσ
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    obtain ⟨a, b', hab, hne⟩ := Function.not_injective_iff.1 hσ
    exact ⟨a, b', hne, hab⟩
  set q : ℕ := n / k with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff (by omega)).2 hkn
  have hqn : n ≤ 2 * (k * q) := by
    have h1 := Nat.div_add_mod n k
    have h2 := Nat.mod_lt n (show 0 < k by omega)
    have h3 : k ≤ k * q := Nat.le_mul_of_pos_right k hq1
    rw [← hq] at h1
    omega
  -- the full-law entropy
  set R : ℝ := log (Kn / b ^ N) with hRdef
  have hR : R ≤ n * (C + d / s * log (2 * (n : ℝ))) := by
    rw [hRdef, hKndef, hN]
    exact log_failMixK_le hc₁ hM hb hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  -- the real inequality
  have hx0 : 0 ≤ (B.card : ℝ) / (N.factorial : ℝ) := by positivity
  have hx : (B.card : ℝ) / (N.factorial : ℝ) ≤ k * k / n := by
    rw [div_le_div_iff₀ hfac hn0]
    have h1 : B.card * n ≤ k * k * N.factorial := by
      have h2 : n ≤ N - 1 := by omega
      have h3 : grpSize d - 1 = 1 := by rw [hm]
      calc B.card * n ≤ B.card * (N - 1) := Nat.mul_le_mul_left _ h2
        _ ≤ k * k * (grpSize d - 1) * N.factorial := hcard
        _ = k * k * N.factorial := by rw [h3, mul_one]
    exact_mod_cast h1
  have hqinv : (q : ℝ)⁻¹ ≤ 2 * k / n := by
    rw [inv_le_iff_one_le_mul₀ hq0, div_mul_eq_mul_div, le_div_iff₀ hn0, one_mul]
    have : (n : ℝ) ≤ 2 * (k * q) := by exact_mod_cast hqn
    linarith
  have hL0 : 0 ≤ log (2 * (n : ℝ)) := log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith)
  have hE0 : 0 ≤ C + d / s * log (2 * (n : ℝ)) := by
    have : 0 ≤ (d : ℝ) / s := by positivity
    positivity
  have hreal : (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R) ≤ ε / 2 := by
    rcases le_or_gt R 0 with hR0 | hR0
    · have : (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hx0 hR0)
      linarith
    calc (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R)
        ≤ (2 * k / n) * ((k * k / n) * (n * (C + d / s * log (2 * (n : ℝ))))) :=
          mul_le_mul hqinv (mul_le_mul hx hR hR0.le (by positivity))
            (mul_nonneg hx0 hR0.le) (by positivity)
      _ = 2 * (k : ℝ) ^ 3 * (C + d / s * log (2 * (n : ℝ))) / n := by
          field_simp
      _ ≤ ε / 2 := hr
  -- back to `ℝ≥0∞`
  have e1 : ((q : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((q : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_natCast]
  have e2 : ((B.card : ℝ≥0∞) / ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)) =
      ENNReal.ofReal ((B.card : ℝ) / (N.factorial : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hfac, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hqne : ((q : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  calc ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ *
        ∑ σ ∈ B, klDiv ((failMix δ s j lam n).map
          (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))) (prodLaw (failF δ s) k)
      = ((q : ℕ) : ℝ≥0∞)⁻¹ * (((q : ℕ) : ℝ≥0∞) *
          (((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ *
          ∑ σ ∈ B, klDiv ((failMix δ s j lam n).map
            (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))) (prodLaw (failF δ s) k))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hqne (ENNReal.natCast_ne_top q), one_mul]
    _ ≤ ((q : ℕ) : ℝ≥0∞)⁻¹ * (((B.card : ℝ≥0∞) /
          ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)) * ENNReal.ofReal R) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        exact hlab.trans (mul_le_mul_of_nonneg_left hfull bot_le)
    _ = ENNReal.ofReal ((q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R)) := by
        rw [e1, e2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx0]
    _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hreal

end KineticRiesz.Impl.LaneG.FailEnt
