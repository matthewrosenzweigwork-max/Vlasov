module
public import KineticRiesz.Ext.KRReview.Shuffle

/-! Fixed marginal entropy for rounded pairs. The bad-label estimate
uses FailEntBadMarg after uniform group shuffling. The numerical argument is
adapted from FailEntI4KPos, with only the given upper full entropy estimate. -/
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Filter Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal Nat

variable {d n : ℕ}

variable {fc : Phase d → ℝ} {M : ℕ → (n : ℕ) → Measure (Config d (2*n))}

theorem good_shuffle (h : GoodDom fc M) : GoodDom fc (fun j n => shuffle (M j n)) := by
  classical
  intro k hk1 ε hε
  filter_upwards [h k hk1 ε hε] with j hj
  filter_upwards [hj] with n hn hk
  rw [shuffle_sum (M j n) (Fin.castLE hk)]
  · exact hn hk
  intro τ σ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Function.Injective,
    Equiv.Perm.mul_apply, grpIdx, symm_grpLift_apply, EmbeddingLike.apply_eq_iff_eq]

theorem kl_of_good (hf : IsProbDensity fc) (hp : ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (M j n))
    (hI3 : GoodDom fc M) (C : ℝ) (_hC : 0 ≤ C)
    (hfull : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      klDiv (M j n) (prodLaw fc (2*n)) ≤
        ENNReal.ofReal (C * ((2*n:ℕ) : ℝ) * Real.log ((2*n:ℕ) : ℝ))) :
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ hk : k ≤ 2 * n,
        klDiv (margLE k hk (symmLaw (M j n))) (prodLaw fc k) ≤ ENNReal.ofReal ε := by
  classical
  intro k hk1 ε hε
  have := KineticRiesz.LaneE.densMeas_isProbabilityMeasure hf
  have hps : ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (shuffle (M j n)) := by
    filter_upwards [hp] with j hpj
    filter_upwards [hpj] with n h
    exact shuffle_prob _
  have hgood := kl_good hf hps (good_shuffle hI3) k hk1 (ε / 2) (by linarith)
  filter_upwards [hgood, hfull, hp] with j hj hfullj hpj
  filter_upwards [hj, hpj, hfullj, eventually_badRate_le k 0 (2*C) (show 0 < ε / 2 by linarith),
    eventually_ge_atTop (2 * k)] with n hjn hP hfn hr hn hk
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  set N := 2 * n with hNdef
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf k
  have := shuffle_prob (M j n)
  have hfulln := (shuffle_kl (M j n) fc).trans hfn
  have he : margLE k hk (symmLaw (shuffle (M j n))) = margLE k hk (symmLaw (M j n)) := by
    rw [margLE_symmLaw, margLE_symmLaw,
      shuffle_sum (M j n) (Fin.castLE hk) Finset.univ (by simp)]
  rw [← he]
  refine (klDiv_margLE_symmLaw_le k hk (shuffle (M j n)) (prodLaw fc k)
    (fun σ => Function.Injective fun i : Fin k => grpIdx (m := 2) (σ (Fin.castLE hk i)))).trans ?_
  rw [show ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf]
  refine add_le_add (hjn hk) ?_
  set B := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
    (fun σ => ¬ Function.Injective fun i : Fin k => grpIdx (m := 2) (σ (Fin.castLE hk i))) with hB
  have hlab := nat_div_mul_klDiv_labelSum_le hkn hk fc (shuffle (M j n))
    (shuffle_invariant _) B
  -- the weight `#B (N - 1) ≤ k² N!`
  have hcard : B.card * (N - 1) ≤ k * k * (2 - 1) * N.factorial := by
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (card_repeated_mul_le (grpIdx (m := 2) (n := n)) (2)
        (fun x => (card_fiber_finProdFinEquiv (2) n x).le) k hk)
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
      have h3 : 2 - 1 = 1 := rfl
      calc B.card * n ≤ B.card * (N - 1) := Nat.mul_le_mul_left _ h2
        _ ≤ k * k * (2 - 1) * N.factorial := hcard
        _ = k * k * N.factorial := by rw [h3, mul_one]
    exact_mod_cast h1
  have hqinv : (q : ℝ)⁻¹ ≤ 2 * k / n := by
    rw [inv_le_iff_one_le_mul₀ hq0, div_mul_eq_mul_div, le_div_iff₀ hn0, one_mul]
    have : (n : ℝ) ≤ 2 * (k * q) := by exact_mod_cast hqn
    linarith
  have hL0 : 0 ≤ log (2 * (n : ℝ)) := log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith)
  set R : ℝ := C * ((2*n:ℕ) : ℝ) * log ((2*n:ℕ) : ℝ)
  have hR : R ≤ n * (0 + 2*C * log (2 * (n : ℝ))) := by
    simp only [R,Nat.cast_mul,Nat.cast_ofNat]; exact le_of_eq (by ring)
  have hreal : (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R) ≤ ε / 2 := by
    rcases le_or_gt R 0 with hR0 | hR0
    · have : (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hx0 hR0)
      linarith
    calc (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R)
        ≤ (2 * k / n) * ((k * k / n) * (n * (0 + 2*C * log (2 * (n : ℝ))))) :=
          mul_le_mul hqinv (mul_le_mul hx hR hR0.le (by positivity))
            (mul_nonneg hx0 hR0.le) (by positivity)
      _ = 2 * (k : ℝ) ^ 3 * (0 + 2*C * log (2 * (n : ℝ))) / n := by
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
        ∑ σ ∈ B, klDiv ((shuffle (M j n)).map
          (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))) (prodLaw fc k)
      = ((q : ℕ) : ℝ≥0∞)⁻¹ * (((q : ℕ) : ℝ≥0∞) *
          (((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ *
          ∑ σ ∈ B, klDiv ((shuffle (M j n)).map
            (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))) (prodLaw fc k))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hqne (ENNReal.natCast_ne_top q), one_mul]
    _ ≤ ((q : ℕ) : ℝ≥0∞)⁻¹ * (((B.card : ℝ≥0∞) /
          ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)) * ENNReal.ofReal R) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        exact hlab.trans (mul_le_mul_of_nonneg_left hfulln bot_le)
    _ = ENNReal.ofReal ((q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R)) := by
        rw [e1, e2, ENNReal.ofReal_mul (show 0 ≤ (q : ℝ)⁻¹ by positivity), ENNReal.ofReal_mul hx0]
    _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hreal


#print axioms kl_of_good

end KineticRiesz.Pro.Round
