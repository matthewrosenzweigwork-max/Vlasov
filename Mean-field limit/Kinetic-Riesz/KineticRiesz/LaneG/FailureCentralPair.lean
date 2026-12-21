module

public import KineticRiesz.LaneG.FailureCentralTriple
public import KineticRiesz.LaneG.FailureCount
public import KineticRiesz.LaneG.PairOrbit
public import KineticRiesz.Impl.LaneG.FailEntInternal
public import KineticRiesz.Impl.LaneG.FailEntPair

/-!
# th:failure, sub-chain (v), node Fv5c (pairs, `d ≥ 2`, `0 < s < d`): support facts of the central law

Source l.6188-6212 (centres `8B`-separated, `h = o(B)`, members of distinct groups at distance
comparable to the centre distances), l.6380-6396 (energies within groups, eq:count for the
cross-group sum) and l.5852-5855 (pair energy `p²` at closest approach).

UNCONDITIONAL helpers:
* `groupEnergy_pairConfig`, `isPairOrbit_groupEnergy`: an isolated pair orbit has group energy `p²`;
* `central_energy_cross` (deterministic): group-energy bound with a cross-group potential sum `S`;
* `sum_cross_le`: eq:count (allowed centres) gives `S = d/(d-s) C₀ N R₀^{d-s} + C₀ log N B^{-s}`
  (Fv2a `sum_rpow_neg_le_of_count`);
* `ae_internalLaw_pair_core`: from the pair-orbit spec and a compactly supported density of the scaled
  central phase at one `N`, the internal law is carried by `pairSet`.
  (The AEMeasurability step is copied from F's staged `internalGrp_le_core`, Impl.LaneG.FailEntLowerPair.)

CONDITIONAL (distinct name; never a provider; not counted until sub-chain (i) closes):
* `central_support_pair_of_I1pos`: premises `hI1` (I1-pos) and `hspec` (a.e. pair-orbit spec, all
  `N ≥ 1`), both byte-identical to the premises of the staged `klDiv_failLaw_ge_pair_of_I1pos`
  (LANES 42 ruling).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- Group energy of a pair at closest approach `(r A, v B)`. -/
theorem groupEnergy_pairConfig {s c r v : ℝ} (hs : 0 < s) {A B : Pos d} (hA : ‖A‖ = 1)
    (hB : ‖B‖ = 1) (hr : 0 < r) (hv : 0 ≤ v) :
    groupEnergy s c (pairConfig (r • A) (v • B)) = v ^ 2 + c * (2 * r) ^ (-s) / s := by
  have hf0 : (Finset.univ.filter fun j : Fin 2 => j ≠ 0) = {1} := by decide
  have hf1 : (Finset.univ.filter fun j : Fin 2 => j ≠ 1) = {0} := by decide
  have e2 : r • A - -(r • A) = (2 * r) • A := by rw [sub_neg_eq_add, ← add_smul]; ring_nf
  have e3 : -(r • A) - r • A = (-(2 * r)) • A := by rw [neg_smul, ← e2]; abel
  unfold groupEnergy
  simp only [Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, pairConfig, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg, e2, e3,
    KineticRiesz.rieszPotential, hs.ne', ite_false, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < 2 * r), abs_of_nonneg hv, hA, hB, mul_one]
  ring

/-- Energy of an isolated pair orbit (`s > 0`): it equals `p²`. -/
theorem isPairOrbit_groupEnergy {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam) (hN : 0 < N)
    {k : PairParam d} (hk : IsPairParamDomain s k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    groupEnergy s (lam / N) (w t) = k.1 ^ 2 := by
  obtain ⟨hp, hη, -, hA, hB, -⟩ := hk
  obtain ⟨hη0, hη1⟩ := hη hs
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2
  have hsol : ∀ a b : ℝ, ∀ x ∈ Icc a b, NoCollision (w x) ∧
      HasDerivWithinAt w (pairField (lam / N) (rieszForce s) (w x)) (Icc a b) x :=
    fun a b x _ => ⟨hw.1.1 x, (hw.1.2 x).hasDerivWithinAt⟩
  have hconst : groupEnergy s (lam / N) (w t) = groupEnergy s (lam / N) (w τ) := by
    have h1 := groupEnergy_eq s (lam / N) (hsol (min t τ) (max t τ)) t
      ⟨min_le_left _ _, le_max_left _ _⟩
    have h2 := groupEnergy_eq s (lam / N) (hsol (min t τ) (max t τ)) τ
      ⟨min_le_right _ _, le_max_right _ _⟩
    rw [h1, h2]
  have hκ : 0 < pairKappa s lam N := pairKappa_pos hlam hN
  have hr : 0 < pairR0 s lam N k.1 k.2.1 := by
    unfold pairR0; simp only [hs.ne', ↓reduceIte]; positivity
  have hv : 0 ≤ pairV0 s lam N k.1 k.2.1 := by
    unfold pairV0; simp only [hs.ne', ↓reduceIte]; exact mul_nonneg hp.le (Real.sqrt_nonneg _)
  rw [hconst, hw.2, groupEnergy_pairConfig hs hA hB hr hv]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hv2 : pairV0 s lam N k.1 k.2.1 ^ 2 = k.1 ^ 2 * (1 - k.2.1) := by
    unfold pairV0; simp only [hs.ne', ↓reduceIte]; rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hr2 : (2 * pairR0 s lam N k.1 k.2.1) ^ (-s) = s * k.1 ^ 2 * k.2.1 / (lam / N) := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    unfold pairR0
    simp only [hs.ne', ↓reduceIte]
    rw [← Real.rpow_mul (by unfold pairKappa at hκ ⊢; positivity),
      show 1 / s * -s = -1 by field_simp, Real.rpow_neg_one, inv_div]
    unfold pairKappa
    have h2 : (2 : ℝ) ^ (-s - 1) = 2 ^ (-s) / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    rw [h2]
    have : (0 : ℝ) < 2 ^ (-s) := by positivity
    field_simp
  rw [hv2, hr2]
  field_simp
  ring

/-- Summing a function of the group index over all members: `Σ_k g(group k) = m Σ_l g l`. -/
theorem sum_grp_comp {m n : ℕ} (g : Fin n → ℝ) :
    ∑ k : Fin (m * n), g (finProdFinEquiv.symm k).2 = m * ∑ l, g l := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Splitting off the diagonal term. -/
theorem sum_eq_add_sum_ne {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    ∑ l, g l = g i + ∑ l ∈ Finset.univ.filter (· ≠ i), g l := by
  rw [Finset.filter_ne', Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- `(r/2)^{-s} = 2^s r^{-s}`. -/
theorem half_rpow_neg {s r : ℝ} (hr : 0 ≤ r) : (r / 2) ^ (-s) = 2 ^ s * r ^ (-s) := by
  rw [Real.div_rpow hr (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
    mul_comm]

/-- Deterministic energy bound for a central configuration with a cross-group potential sum
(`s > 0`): if every centre sees `Σ_{l ≠ i} |C_l - C_i|^{-s} ≤ S`, then the group energy is at most
`N (V²/2 + (m E₀ + c m 2^s S/s)/2)`. -/
theorem central_energy_cross {m n : ℕ} {s c B V E₀ S : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hB : 0 < B) (hE₀ : 0 ≤ E₀) (C P : Fin n → Pos d) (X : Fin n → Config d m)
    (hsep : ∀ i l, i ≠ l → 8 * B < ‖C i - C l‖) (hpos : ∀ i a, ‖(X i a).1‖ ≤ 2 * B)
    (hvel : ∀ i a, ‖P i + (X i a).2‖ ≤ V)
    (hin : ∀ i a b, a ≠ b → (X i a).1 ≠ (X i b).1 ∧
      c * KineticRiesz.rieszPotential s ((X i a).1 - (X i b).1) ≤ E₀)
    (hcross : ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖C l - C i‖ ^ (-s) ≤ S)
    (w : Fin n → ℝ → Config d m) (hw : ∀ i, w i 0 = X i) :
    groupEnergy s c (grpConfig C P w 0) ≤
      ((m * n : ℕ) : ℝ) * (V ^ 2 / 2 + (m * E₀ + c * m * (2 ^ s * S / s)) / 2) := by
  set e := (finProdFinEquiv (m := m) (n := n)).symm
  have hZ : ∀ k, grpConfig C P w 0 k =
      (C (e k).2 + (X (e k).2 (e k).1).1, P (e k).2 + (X (e k).2 (e k).1).2) := by
    intro k
    simp [grpConfig, hw, e]
  set g : Fin n → Fin n → ℝ := fun i l =>
    if l = i then E₀ / c else 2 ^ s * ‖C l - C i‖ ^ (-s) / s with hg
  have hg0 : ∀ i l, 0 ≤ g i l := by
    intro i l
    simp only [hg]
    split_ifs
    · exact div_nonneg hE₀ hc.le
    · exact div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) hs.le
  have hterm : ∀ j k, k ≠ j →
      KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤
        g (e j).2 (e k).2 := by
    intro j k hkj
    rw [hZ, hZ]
    simp only [hg]
    by_cases hgr : (e k).2 = (e j).2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgr), hgr]
      have hab : (e j).1 ≠ (e k).1 := by
        intro h
        apply hkj
        exact e.injective (Prod.ext h.symm hgr)
      have hsub : C (e j).2 + (X (e j).2 (e j).1).1 - (C (e j).2 + (X (e j).2 (e k).1).1) =
          (X (e j).2 (e j).1).1 - (X (e j).2 (e k).1).1 := by abel
      rw [hsub, le_div_iff₀ hc, mul_comm]
      exact (hin (e j).2 (e j).1 (e k).1 hab).2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgr)]
      have h1 := hsep _ _ (Ne.symm hgr)
      have h2 := hpos (e j).2 (e j).1
      have h3 := hpos (e k).2 (e k).1
      have hrr : ‖C (e k).2 - C (e j).2‖ / 2 ≤
          ‖C (e j).2 + (X (e j).2 (e j).1).1 - (C (e k).2 + (X (e k).2 (e k).1).1)‖ := by
        have := norm_sub_le (C (e j).2 + (X (e j).2 (e j).1).1 - (C (e k).2 + (X (e k).2 (e k).1).1))
          ((X (e j).2 (e j).1).1 - (X (e k).2 (e k).1).1)
        have h4 := norm_sub_le (X (e j).2 (e j).1).1 (X (e k).2 (e k).1).1
        have h5 : C (e j).2 + (X (e j).2 (e j).1).1 - (C (e k).2 + (X (e k).2 (e k).1).1) -
            ((X (e j).2 (e j).1).1 - (X (e k).2 (e k).1).1) = C (e j).2 - C (e k).2 := by abel
        rw [h5, norm_sub_rev] at this
        rw [norm_sub_rev] at h1
        linarith
      have hpos2 : 0 < ‖C (e k).2 - C (e j).2‖ / 2 := by
        rw [norm_sub_rev]; linarith
      calc KineticRiesz.rieszPotential s _ ≤ (‖C (e k).2 - C (e j).2‖ / 2) ^ (-s) / s :=
            rieszPotential_le_of_le hs hpos2 hrr
        _ = 2 ^ s * ‖C (e k).2 - C (e j).2‖ ^ (-s) / s := by rw [half_rpow_neg (norm_nonneg _)]
  have hrow : ∀ j, ∑ k ∈ Finset.univ.filter (· ≠ j),
      KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤
        m * (E₀ / c + 2 ^ s * S / s) := by
    intro j
    calc _ ≤ ∑ k ∈ Finset.univ.filter (· ≠ j), g (e j).2 (e k).2 :=
          Finset.sum_le_sum fun k hk => hterm j k (Finset.mem_filter.mp hk).2
      _ ≤ ∑ k, g (e j).2 (e k).2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hg0 _ _
      _ = m * ∑ l, g (e j).2 l := sum_grp_comp (g (e j).2)
      _ = m * (E₀ / c + ∑ l ∈ Finset.univ.filter (· ≠ (e j).2), 2 ^ s * ‖C l - C (e j).2‖ ^ (-s) / s) := by
          rw [sum_eq_add_sum_ne _ (e j).2]
          congr 2
          · simp [hg]
          · refine Finset.sum_congr rfl fun l hl => ?_
            simp [hg, (Finset.mem_filter.mp hl).2]
      _ ≤ m * (E₀ / c + 2 ^ s * S / s) := by
          gcongr
          rw [← Finset.sum_div, ← Finset.mul_sum]
          gcongr
          exact hcross _
  have hpot : ∑ j, ∑ k ∈ Finset.univ.filter (· ≠ j),
      KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤
        ((m * n : ℕ) : ℝ) * (m * (E₀ / c + 2 ^ s * S / s)) := by
    calc _ ≤ ∑ _j : Fin (m * n), (m * (E₀ / c + 2 ^ s * S / s)) :=
          Finset.sum_le_sum fun j _ => hrow j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkin : ∑ j, ‖(grpConfig C P w 0 j).2‖ ^ 2 / 2 ≤ ((m * n : ℕ) : ℝ) * (V ^ 2 / 2) := by
    calc _ ≤ ∑ _j : Fin (m * n), V ^ 2 / 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hZ]
          have h := hvel (e j).2 (e j).1
          have : ‖P (e j).2 + (X (e j).2 (e j).1).2‖ ^ 2 ≤ V ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
          simp only
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcpot := mul_le_mul_of_nonneg_left hpot (by positivity : (0 : ℝ) ≤ c / 2)
  have hcE : c / 2 * (((m * n : ℕ) : ℝ) * (m * (E₀ / c + 2 ^ s * S / s))) =
      ((m * n : ℕ) : ℝ) * ((m * E₀ + c * m * (2 ^ s * S / s)) / 2) := by
    field_simp
  unfold groupEnergy
  rw [hcE] at hcpot
  nlinarith [hkin, hcpot]

/-- eq:count for allowed centres (`s > 0`): the cross-group sum `Σ_{l ≠ i} |C_l - C_i|^{-s}`. -/
theorem sum_cross_le {n : ℕ} {s B R₀ C₀ : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    (hBR : B ≤ R₀) (hC₀ : 0 ≤ C₀) (N : ℕ) (C : Fin n → Pos d)
    (hsep : ∀ i l, i ≠ l → 8 * B < ‖C i - C l‖) (hR : ∀ i l, ‖C l - C i‖ ≤ R₀)
    (hcount : ∀ i, ∀ R ∈ Icc B R₀,
      ((Finset.univ.filter fun l => l ≠ i ∧ ‖C l - C i‖ ≤ R).card : ℝ) ≤
        C₀ * ((N : ℝ) * R ^ d + Real.log N)) (i : Fin n) :
    ∑ l ∈ Finset.univ.filter (· ≠ i), ‖C l - C i‖ ^ (-s) ≤
      d / (d - s) * (C₀ * N) * R₀ ^ ((d : ℝ) - s) + C₀ * Real.log N * B ^ (-s) := by
  refine sum_rpow_neg_le_of_count _ (fun l => ‖C l - C i‖) hs hsd hB hBR
    (mul_nonneg hC₀ (Nat.cast_nonneg _)) (fun l hl => ⟨?_, hR i l⟩) fun R hR' => ?_
  · have := hsep i l (Ne.symm (Finset.mem_filter.mp hl).2)
    rw [norm_sub_rev] at this
    linarith
  · rw [Finset.filter_filter]
    have := hcount i R hR'
    linarith

/-- The almost-sure set of the internal law of pairs: positions `≤ κ R`, velocities `≤ R`,
collision-free, with scaled pair potential `≤ E₀`. -/
@[expose] def pairSet (s c κ R E₀ : ℝ) : Set (Config d (grpSize d)) :=
  {X | (∀ a, ‖(X a).1‖ ≤ κ * R ∧ ‖(X a).2‖ ≤ R) ∧
    ∀ a b, a ≠ b → (X a).1 ≠ (X b).1 ∧ c * KineticRiesz.rieszPotential s ((X a).1 - (X b).1) ≤ E₀}

theorem measurable_rieszPotential {s : ℝ} (hs : 0 < s) :
    Measurable (KineticRiesz.rieszPotential (d := d) s) := by
  have h : (KineticRiesz.rieszPotential (d := d) s) = fun x => ‖x‖ ^ (-s) / s := by
    funext x
    simp [KineticRiesz.rieszPotential, hs.ne']
  rw [h]
  fun_prop

theorem measurableSet_pairSet {s : ℝ} (hs : 0 < s) (c κ R E₀ : ℝ) :
    MeasurableSet (pairSet (d := d) s c κ R E₀) := by
  have e : pairSet (d := d) s c κ R E₀ =
      (⋂ a, ({X : Config d (grpSize d) | ‖(X a).1‖ ≤ κ * R} ∩ {X | ‖(X a).2‖ ≤ R})) ∩
        ⋂ a, ⋂ b, {X | a ≠ b → (X a).1 ≠ (X b).1 ∧
          c * KineticRiesz.rieszPotential s ((X a).1 - (X b).1) ≤ E₀} := by
    ext X
    simp [pairSet, forall_and]
  have hpm := measurable_rieszPotential (d := d) hs
  rw [e]
  refine (MeasurableSet.iInter fun a => (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_)
  by_cases hab : a = b
  · simp [hab]
  · have e2 : {X : Config d (grpSize d) | a ≠ b → (X a).1 ≠ (X b).1 ∧
        c * KineticRiesz.rieszPotential s ((X a).1 - (X b).1) ≤ E₀} =
        {X | (X a).1 = (X b).1}ᶜ ∩
          {X | c * KineticRiesz.rieszPotential s ((X a).1 - (X b).1) ≤ E₀} := by
      ext X
      simp [hab]
    rw [e2]
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl.inter
      (measurableSet_le (measurable_const.mul (hpm.comp (by fun_prop))) measurable_const)

/-- Almost surely in `q`, the first parameter lies below a bound of the support of `π`. -/
theorem ae_pairParamLaw_fst_le {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π) {Pm : ℝ}
    (hPm : ∀ x, π x ≠ 0 → x ≤ Pm) : ∀ᵐ q ∂(pairParamLaw π ϑ g), q.1 ≤ Pm := by
  have h1 : ∀ᵐ x ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)), x ≤ Pm := by
    rw [ae_withDensity_iff hπm.ennreal_ofReal]
    refine ae_of_all _ fun x hx => hPm x fun h => hx (by rw [h, ENNReal.ofReal_zero])
  unfold pairParamLaw
  exact (Measure.quasiMeasurePreserving_fst).ae h1

/-- Fv5c pairs core (UNCONDITIONAL): from the a.e. pair-orbit spec at one `N` and a compactly
supported density `ρ₀` of the scaled central phase at that `N`, the internal law is carried by
`pairSet` (positions `≤ N^{-1/s} R`, velocities `≤ R`, scaled pair potential `≤ 2 P²`). -/
theorem ae_internalLaw_pair_core (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hlam : 0 < lam) {ρ₀ : Phase d → ℝ} (hρm : Measurable ρ₀) {R : ℝ}
    (hR : ∀ z, ρ₀ z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) (hπm : Measurable δ.π) {Pm : ℝ}
    (hPm : ∀ x, δ.π x ≠ 0 → x ≤ Pm) {N : ℕ} (hN : 1 ≤ N)
    (hspec : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧
        k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q)
    (hψ : (pairParamLaw δ.π δ.ϑ δ.g).map
        (fun q => (((N : ℝ) ^ (1 / s)) • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z)) :
    ∀ᵐ X ∂(internalLaw δ s lam N),
      X ∈ pairSet s (lam / N) ((N : ℝ) ^ (1 / s))⁻¹ R (2 * Pm ^ 2) := by
  have hm := grpSize_two hd
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hN0 : 0 < N := hN
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  have hc : 0 < lam / N := div_pos hlam (Nat.cast_pos.2 hN)
  set P := pairParamLaw δ.π δ.ϑ δ.g with hPdef
  -- AEMeasurability of the rescaled central phase (else its law would be a Dirac); as in F's
  -- staged `internalGrp_le_core` (Impl.LaneG.FailEntLowerPair)
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : NullSingletonClass (volume : Measure (Pos d)) := inferInstance
  have : NullSingletonClass (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hψm : AEMeasurable (fun q => (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) P := by
    by_contra hne
    by_cases hP : P = 0
    · exact hne (hP ▸ aemeasurable_zero_measure)
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hne hP] at hψ
      have h1 := congrArg (fun μ : Measure (Phase d) => μ {Classical.ofNonempty}) hψ
      rw [Measure.dirac_apply_of_mem (mem_singleton _),
        withDensity_absolutelyContinuous _ _ (measure_singleton _)] at h1
      exact one_ne_zero h1
  have hX0m : AEMeasurable (fun q => pairCentral s lam N q 0) P :=
    ((measurable_smulFst L⁻¹).comp_aemeasurable hψm).congr (ae_of_all _ fun q => by
      simp [smulFst, smul_smul, inv_mul_cancel₀ hL.ne'])
  have hanti : ∀ᵐ q ∂P, pairCentral s lam N q 1 = -pairCentral s lam N q 0 := by
    filter_upwards [hspec] with q hq
    obtain ⟨k, -, -, -, -, -, w, hw, hw0⟩ := hq
    obtain ⟨a1, a2⟩ := pair_antisymm hw 0
    rw [hw0] at a1 a2
    exact Prod.ext a1 a2
  have hpcm : AEMeasurable (pairCentral s lam N) P := by
    refine AEMeasurable.congr (f := fun q => ![pairCentral s lam N q 0, -pairCentral s lam N q 0])
      (AEMeasurable.of_eval fun i => ?_) ?_
    · fin_cases i
      · exact hX0m
      · exact hX0m.neg
    · filter_upwards [hanti] with q hq
      funext i
      fin_cases i <;> simp [hq]
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral s lam N q)) P :=
    (measurable_castCfg _).comp_aemeasurable hpcm
  have hint : internalLaw δ s lam N = P.map fun q => castCfg hm.symm (pairCentral s lam N q) := by
    simp only [internalLaw, hd, dite_true, hPdef]
  -- the scaled central phase lies in the support of `ρ₀`
  have hb : ∀ᵐ q ∂P, ‖L • (pairCentral s lam N q 0).1‖ ≤ R ∧ ‖(pairCentral s lam N q 0).2‖ ≤ R := by
    have hz : ∀ᵐ z ∂((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z)),
        ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
      rw [ae_withDensity_iff hρm.ennreal_ofReal]
      exact ae_of_all _ fun z hz => hR z fun h => hz (by rw [h, ENNReal.ofReal_zero])
    have hS : MeasurableSet {z : Phase d | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} :=
      (measurableSet_le (f := fun z : Phase d => ‖z.1‖) (by fun_prop) measurable_const).inter
        (measurableSet_le (f := fun z : Phase d => ‖z.2‖) (by fun_prop) measurable_const)
    rw [← hψ, ae_map_iff (p := fun z : Phase d => ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) hψm hS] at hz
    exact hz
  have hπ := ae_pairParamLaw_fst_le (ϑ := δ.ϑ) (g := δ.g) hπm hPm
  rw [hint, ae_map_iff (p := fun X => X ∈ pairSet s (lam / N) L⁻¹ R (2 * Pm ^ 2)) hφm
    (measurableSet_pairSet hs _ _ _ _)]
  filter_upwards [hspec, hb, hπ] with q hq hbq hq1
  obtain ⟨k, hk, hk1, -, -, -, w, hw, hw0⟩ := hq
  obtain ⟨a1, a2⟩ := pair_antisymm hw 0
  rw [hw0] at a1 a2
  have hE : groupEnergy s (lam / N) (pairCentral s lam N q) = k.1 ^ 2 := by
    rw [← hw0]; exact isPairOrbit_groupEnergy hs hlam hN0 hk hw 0
  have hk0 : 0 < k.1 := hk.1
  have hkP : k.1 ^ 2 ≤ Pm ^ 2 := by
    rw [hk1] at hk0 ⊢
    exact pow_le_pow_left₀ hk0.le hq1 2
  have hpos0 : ‖(pairCentral s lam N q 0).1‖ ≤ L⁻¹ * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL] at hbq
    rw [le_inv_mul_iff₀ hL]
    exact hbq.1
  have hnorm : ∀ a : Fin 2, ‖(pairCentral s lam N q a).1‖ = ‖(pairCentral s lam N q 0).1‖ ∧
      ‖(pairCentral s lam N q a).2‖ = ‖(pairCentral s lam N q 0).2‖ := by
    intro a
    fin_cases a
    · exact ⟨rfl, rfl⟩
    · simp only [Fin.mk_one, Fin.isValue]
      rw [a1, a2, norm_neg, norm_neg]
      exact ⟨rfl, rfl⟩
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · simp only [castCfg]
    rw [(hnorm _).1, (hnorm _).2]
    exact ⟨hpos0, hbq.2⟩
  · simp only [castCfg]
    have hab' : Fin.cast hm a ≠ Fin.cast hm b := fun h => hab (Fin.cast_injective _ h)
    have hnc := hw.1.1 0 _ _ hab'
    rw [hw0] at hnc
    refine ⟨hnc, ?_⟩
    have h1 := (energy_bounds hs hc (pairCentral s lam N q)).2 _ _ hab'
    rw [hE] at h1
    linarith

/-- `log x · (x^{-D})^{-s} / x ≤ 2/(1 - D s)` for `x ≥ 1` and `D s < 1`. -/
theorem log_mul_rpow_div_le {D s x : ℝ} (hDs : D * s < 1) (hx : 1 ≤ x) :
    Real.log x * (x ^ (-D)) ^ (-s) / x ≤ 2 / (1 - D * s) := by
  set ε := (1 - D * s) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε
  have h2 : (x ^ (-D)) ^ (-s) = x ^ (D * s) := by
    rw [← Real.rpow_mul hx0.le]; ring_nf
  have h3 : x ^ ε * x ^ (D * s) / x = x ^ (-ε) := by
    rw [← Real.rpow_add hx0, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
    congr 1
    rw [hεdef]; ring
  have h4 : x ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have h5 : 0 ≤ x ^ (D * s) / x := div_nonneg (Real.rpow_nonneg hx0.le _) hx0.le
  rw [h2]
  calc Real.log x * x ^ (D * s) / x = Real.log x * (x ^ (D * s) / x) := by ring
    _ ≤ x ^ ε / ε * (x ^ (D * s) / x) := mul_le_mul_of_nonneg_right h1 h5
    _ = x ^ (ε) * x ^ (D * s) / x / ε := by ring
    _ = x ^ (-ε) / ε := by rw [h3]
    _ ≤ 1 / ε := div_le_div_of_nonneg_right h4 hε.le
    _ = 2 / (1 - D * s) := by rw [hεdef]; field_simp

/-- **Fv5c, pairs (`d ≥ 2`, `0 < s < d`), CONDITIONAL** on I1-pos (`hI1`, byte-identical to the
premise of the staged `klDiv_failLaw_ge_pair_of_I1pos`) and on the a.e. pair-orbit spec of
`pairCentral` for every `N ≥ 1` (`hspec`, same text). Distinct name; never a provider; not counted
until sub-chain (i) closes. Energy levels `G n = N K` (eq:count for the cross-group potential). -/
theorem central_support_pair_of_I1pos (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ)
    (hI1 :
  2 ≤ d → 0 < s → s < d →
  ∀ (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) (ε : ℝ) (Kp Ku : Set ℝ),
    Measurable π → Measurable ϑ → (∀ x, 0 ≤ π x) → (∀ x, 0 ≤ ϑ x) →
    (∫ x, π x = 1) → (∫ x, ϑ x = 1) → IsCompact Kp → Kp ⊆ Ioi 0 → IsCompact Ku →
    (∀ x, π x ≠ 0 → x ∈ Kp) → (∀ x, ϑ x ≠ 0 → x ∈ Ku) → (∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) →
    Measurable g → (∀ x, 0 ≤ g x) → (∃ M, ∀ x, g x ≤ M) →
    (∫ x, g x ∂((volume : Measure (Pos d)).toSphere)) = 1 → 0 < ε → 2 * ε < 1 →
    (∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 → |inner ℝ a (srcS d b)| ≤ 2 * ε) →
    ∀ lam : ℝ, 0 < lam →
    ∃ ρ₀ : Phase d → ℝ, Measurable ρ₀ ∧ (∃ M, ∀ z, ρ₀ z ∈ Icc 0 M) ∧ HasCompactSupport ρ₀ ∧
      ∀ N : ℕ, 1 ≤ N → ∀ Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2,
        (∀ᵐ q ∂(((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))),
          ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
            pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = Ψ q) →
        (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))).map
          (fun q => (((N : ℝ) ^ (1 / s)) • (Ψ q 0).1, (Ψ q 0).2)) =
          (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z))
    (hspec : ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q))
    (j : ℕ) :
    ∃ G : ℕ → ℝ,
      Tendsto (fun n : ℕ => stepH δ.H (grpSize d * n) *
        (Real.sqrt (2 * ((grpSize d * n : ℕ) : ℝ) * G n) / ((grpSize d * n : ℕ) : ℝ))) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)),
        NoCollision Z ∧ groupEnergy s (lam / ((grpSize d * n : ℕ) : ℝ)) Z ≤ G n := by
  -- the I1-pos density `ρ₀` (compactly supported), premises from `IsFailData` (as in F's staged
  -- `klDiv_failLaw_ge_pair_of_I1pos`)
  have hδ' := hδ
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, hpair, -, -, hC₀, hR₀, -, -, hDH, -⟩ := hδ'
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, hϑs, hϑ0, hϑ1, hϑc, ε₀, hcapd⟩ := hpair hd
  obtain ⟨-, hε₀, hε₂, hgs, hg0, hgU, hg1, -, hcap⟩ := hcapd
  set e := EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)
  have hgc : HasCompactSupport δ.g :=
    HasCompactSupport.intro (isCompact_closedBall e ε₀) fun x hx => by
      by_contra hne
      exact hx (Metric.ball_subset_closedBall (hgU x hne))
  obtain ⟨Cπ, hCπ⟩ := hπs.continuous.bounded_above_of_compact_support hπc
  obtain ⟨Cϑ, hCϑ⟩ := hϑs.continuous.bounded_above_of_compact_support hϑc
  obtain ⟨Cg, hCg⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  obtain ⟨ρ₀, hρm, -, hρcs, hρ⟩ := hI1 hd hs hsd δ.π δ.ϑ δ.g ε₀ (tsupport δ.π)
    (tsupport δ.ϑ) hπs.continuous.measurable hϑs.continuous.measurable hπ0 hϑ0 hπ1 hϑ1 hπc hπI hϑc
    (fun x hx => subset_tsupport _ hx) (fun x hx => subset_tsupport _ hx)
    ⟨max Cπ Cϑ, fun x => ⟨(le_abs_self _).trans ((hCπ x).trans (le_max_left _ _)),
      (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))⟩⟩
    hgs.continuous.measurable hg0 ⟨Cg, fun x => (le_abs_self _).trans (hCg x)⟩ hg1 hε₀ hε₂
    (fun a b ha hb hga hgb => hcap a b ha hb (hgU a hga) (hgU b hgb)) lam hlam
  -- bounds: `R` for the support of `ρ₀`, `Pm` for the support of `π`
  obtain ⟨R₁, hR₁⟩ := hρcs.isCompact.exists_bound_of_continuousOn (continuousOn_id (α := Phase d))
  set R := max R₁ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ z, ρ₀ z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := fun z hz => by
    have h := (hR₁ z (subset_tsupport _ hz)).trans (le_max_left R₁ 0)
    exact ⟨(norm_fst_le z).trans h, (norm_snd_le z).trans h⟩
  obtain ⟨Pm, hPm'⟩ := hπc.isCompact.bddAbove
  have hPm : ∀ x, δ.π x ≠ 0 → x ≤ Pm := fun x hx => hPm' (subset_tsupport _ hx)
  -- scales
  obtain ⟨hD1, hDH', hH1⟩ := hDH hs
  have hdpos : (0 : ℝ) < d := hs.trans hsd
  have hD : 0 < δ.D := lt_trans (by positivity) hD1
  have hDs1 : δ.D < 1 / s := lt_trans hDH' hH1
  have hDs : δ.D * s < 1 := by rw [lt_div_iff₀ hs] at hDs1; linarith
  have hH : 0 < δ.H := hD.trans hDH'
  have hR₀ : 0 < δ.R₀ := by linarith
  have hds : 0 < (d : ℝ) - s := by linarith
  -- constants
  set mm : ℝ := ((grpSize d : ℕ) : ℝ) with hmm
  have hmm0 : 0 ≤ mm := Nat.cast_nonneg _
  set E₀ : ℝ := 2 * Pm ^ 2 with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  set V : ℝ := δ.ρP + R with hV
  set Kc : ℝ := d / (d - s) * δ.C₀ * δ.R₀ ^ ((d : ℝ) - s) + δ.C₀ * (2 / (1 - δ.D * s)) with hKc
  have hKc0 : 0 ≤ Kc := by
    have : 0 < 1 - δ.D * s := by linarith
    positivity
  set K : ℝ := V ^ 2 / 2 + (mm * E₀ + mm * 2 ^ s / s * (lam * Kc)) / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun n => ((grpSize d * n : ℕ) : ℝ) * K, ?_, ?_⟩
  · -- the rate `N^{-H} √(2K) → 0`
    have ht := ((tendsto_rpow_neg_atTop hH).comp (tendsto_grpN d)).mul_const (Real.sqrt (2 * K))
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [(tendsto_grpN d).eventually_gt_atTop 0] with n hpos
    simp only [Function.comp, stepH]
    set N : ℝ := ((grpSize d * n : ℕ) : ℝ)
    have : 2 * N * (N * K) = N ^ 2 * (2 * K) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hpos.le, mul_div_cancel_left₀ _ hpos.ne']
  have hBR := ((tendsto_rpow_neg_atTop hD).comp (tendsto_grpN d)).eventually (eventually_le_nhds hR₀)
  filter_upwards [eventually_scale_le hDs1 one_pos (M := R) d, eventually_ge_atTop 1, hBR]
    with n hscale hn1 hBRn
  simp only [Function.comp] at hBRn
  have hm2 : grpSize d = 2 := grpSize_two hd
  have hNn : 1 ≤ grpSize d * n := by rw [hm2]; omega
  have hN1 : (1 : ℝ) ≤ ((grpSize d * n : ℕ) : ℝ) := by exact_mod_cast hNn
  set N : ℝ := ((grpSize d * n : ℕ) : ℝ) with hNdef
  have hpos : 0 < N := by linarith
  set c : ℝ := lam / N with hc_def
  have hc : 0 < c := div_pos hlam hpos
  set B : ℝ := sepB δ.D (grpSize d * n) with hBdef
  have hB : 0 < B := Real.rpow_pos_of_pos hpos _
  have hBR' : B ≤ δ.R₀ := hBRn
  set S : ℝ := d / (d - s) * (δ.C₀ * N) * δ.R₀ ^ ((d : ℝ) - s) + δ.C₀ * Real.log N * B ^ (-s)
    with hS
  have hsd' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have := isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw hsd' hδ lam (grpSize d * n)
  -- the internal law is carried by `pairSet`
  have hθ := ae_internalLaw_pair_core δ hd hs hlam hρm hR hπs.continuous.measurable hPm hNn
    (hspec _ hNn) (hρ _ hNn (pairCentral s lam _) (hspec _ hNn))
  have hκ : ((N : ℝ) ^ (1 / s))⁻¹ * R ≤ 2 * B := by
    have e1 : (1 / N) ^ (1 / s) = (N ^ (1 / s))⁻¹ := by
      rw [one_div N, Real.inv_rpow hpos.le]
    rw [← e1]
    exact hscale
  -- `c S ≤ λ Kc`
  have hcS : c * S ≤ lam * Kc := by
    have h1 := log_mul_rpow_div_le hDs hN1
    have hB' : B = N ^ (-δ.D) := rfl
    have e2 : c * S = lam * (d / (d - s) * δ.C₀ * δ.R₀ ^ ((d : ℝ) - s)) +
        lam * δ.C₀ * (Real.log N * (N ^ (-δ.D)) ^ (-s) / N) := by
      rw [hc_def, hS, hB']
      field_simp
    rw [e2, hKc, mul_add]
    have : lam * δ.C₀ * (Real.log N * (N ^ (-δ.D)) ^ (-s) / N) ≤
        lam * δ.C₀ * (2 / (1 - δ.D * s)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam.le hC₀.le)
    linarith
  refine ae_centralLaw_of (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun C P => ((∀ i l, i ≠ l → 8 * B < ‖C i - C l‖) ∧ ∀ i, ‖P i‖ ≤ δ.ρP) ∧
      ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖C l - C i‖ ^ (-s) ≤ S)
    ?_ ?_ (pairSet s c ((N : ℝ) ^ (1 / s))⁻¹ R E₀) hθ
    (fun X => groupOrbitOf s c X) (fun X => groupOrbitOf_apply_zero s c X) _
    ((isOpen_noCollision d _).measurableSet.inter
      (measurableSet_le (measurable_groupEnergy hs c) measurable_const)) ?_
  · -- measurability of the weakened allowed predicate
    have e3 : {ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) |
        ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} =
        ⋂ i, {ω | ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} := by
      ext ω; simp
    have hm3 : MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) |
        ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} := by
      rw [e3]
      exact MeasurableSet.iInter fun i => measurableSet_le (Finset.measurable_sum _ fun l _ => by
        fun_prop) measurable_const
    exact (measurableSet_sepQ (m := grpSize d) B δ.ρP).inter hm3
  · -- allowed centres satisfy the weakening (eq:count)
    intro C P h
    refine ⟨⟨h.2.1, fun i => (h.1 i).2⟩, fun i => ?_⟩
    refine sum_cross_le hs hsd hB hBR' hC₀.le (grpSize d * n) C h.2.1 (fun i l => ?_) (fun i R hR => ?_) i
    · calc ‖C l - C i‖ ≤ ‖C l‖ + ‖C i‖ := norm_sub_le _ _
        _ ≤ δ.ρC + δ.ρC := add_le_add (h.1 l).1 (h.1 i).1
        _ ≤ δ.R₀ := by linarith
    · have := h.2.2.1 hs i R hR
      simpa using this
  · -- the deterministic step
    rintro C P X ⟨⟨hsep, hP⟩, hSi⟩ hX
    have hposX : ∀ i a, ‖(X i a).1‖ ≤ 2 * B := fun i a => ((hX i).1 a).1.trans hκ
    have hvel : ∀ i a, ‖P i + (X i a).2‖ ≤ V := fun i a =>
      (norm_add_le _ _).trans (add_le_add (hP i) ((hX i).1 a).2)
    have hin := fun i => (hX i).2
    refine ⟨(central_noCollision_energy hs hc hB hE₀0 C P X hsep hposX hvel hin
      (fun i => groupOrbitOf s c (X i)) (fun i => groupOrbitOf_apply_zero s c (X i))).1, ?_⟩
    refine (central_energy_cross hs hc hB hE₀0 C P X hsep hposX hvel hin hSi
      (fun i => groupOrbitOf s c (X i)) (fun i => groupOrbitOf_apply_zero s c (X i))).trans ?_
    rw [← hmm]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have : c * mm * (2 ^ s * S / s) = mm * 2 ^ s / s * (c * S) := by ring
    rw [this, hK]
    have : mm * 2 ^ s / s * (c * S) ≤ mm * 2 ^ s / s * (lam * Kc) :=
      mul_le_mul_of_nonneg_left hcS (by positivity)
    linarith

end KineticRiesz.Impl.LaneG.Failure
