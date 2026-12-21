module

public import KineticRiesz.Impl.LaneD.L4PtA
public import KineticRiesz.Frozen.Shared.Phase

/-!
# lem:local, node L4 step 3c-5 (L4Pt-a, part 2): the source remainder at time `r`, affine in the top orders (lane D)

Source: proof of lem:local, l.9672-9700 and l.9745-9748. The integrand `M r` of `l4_phi_int` is `‖P(0,r)‖` times
`X_r = K₂ Σ_{i<k} C(k+1,i+1) ‖D^{i+1}(DH_r ∘ Z_r) z‖ ‖D^{k-i}(DZ_r) z‖
      + (Σ_{c : OFP(k+1), length ≠ k+1} ‖D^{|c|}(DG_r)(X_r z)‖ ∏ ‖D^{|B_i|} X_r z‖) ‖DZ_r z‖`.
It contains field derivatives of order `≤ k + 1` and flow derivatives of order `≤ k + 1` (top order `k + 1 = m - 1`).
The top field order is bounded by the Gronwall unknown at time `r` (`K + hH`). The top flow order is bounded by its
integral (`D^{k+1} + hZ`). Each product has at most one top factor, except when `k = 1` (the base order `m = 3`, which
is closed by bootstrap and not by Gronwall). So

`xr_bound`: `X_r ≤ c (1 + K) D^{k+2} E` with `E = 1 + hH + hZ + [k = 1] hH hZ`.

Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4PtM

open KineticRiesz.Impl.LaneD.FdBTop KineticRiesz.Impl.LaneD.FdBSplit KineticRiesz.Impl.LaneD.L4PtA

variable {d : ℕ}

/-- The affine-or-bilinear excess factor. -/
@[expose] noncomputable def emark (k : ℕ) (hH hZ : ℝ) : ℝ := 1 + hH + hZ + if k = 1 then hH * hZ else 0

theorem marks_le_emark {k : ℕ} {hH hZ : ℝ} (h1 : 0 ≤ hH) (h2 : 0 ≤ hZ) (p q : Prop) [Decidable p]
    [Decidable q] (hpq : p ∧ q → k = 1) :
    (1 + if p then hH else 0) * (1 + if q then hZ else 0) ≤ emark k hH hZ := by
  unfold emark
  by_cases hp : p <;> by_cases hq : q
  · have hk := hpq ⟨hp, hq⟩
    simp only [hp, hq, hk, ↓reduceIte]; nlinarith
  · simp only [hp, hq, ↓reduceIte, add_zero, mul_one]
    split_ifs <;> nlinarith [mul_nonneg h1 h2]
  · simp only [hp, hq, ↓reduceIte, add_zero, one_mul]
    split_ifs <;> nlinarith [mul_nonneg h1 h2]
  · simp only [hp, hq, ↓reduceIte, add_zero, mul_one]
    split_ifs <;> nlinarith [mul_nonneg h1 h2]

theorem one_le_emark {k : ℕ} {hH hZ : ℝ} (h1 : 0 ≤ hH) (h2 : 0 ≤ hZ) : 1 ≤ emark k hH hZ := by
  unfold emark; split_ifs <;> nlinarith [mul_nonneg h1 h2]

theorem add_mark_le {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : K + x ≤ (1 + K) * (1 + x) := by
  nlinarith [mul_nonneg hK hx]

/-- Position derivatives of a phase map are bounded by its derivatives. -/
theorem norm_iteratedFDeriv_fst_le {Z : Phase d → Phase d} (hZ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z)
    (l : ℕ) (z : Phase d) :
    ‖iteratedFDeriv ℝ l (fun y => (Z y).1) z‖ ≤ ‖iteratedFDeriv ℝ l Z z‖ := by
  have h := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).norm_iteratedFDeriv_comp_left
    hZ.contDiffAt (le_top_nat' l) (x := z)
  refine h.trans ?_
  have : ‖ContinuousLinearMap.fst ℝ (Pos d) (Pos d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul]; exact norm_fst_le p
  calc _ ≤ 1 * ‖iteratedFDeriv ℝ l Z z‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := one_mul _

/-- One summand of the first part of `X_r`. -/
theorem xr_term1_le {H Zr : Phase d → Phase d} (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hZ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Zr) {k : ℕ} (z : Phase d) {K D hH' hZ' : ℝ}
    (hK : 0 ≤ K) (hD : 1 ≤ D) (h1 : 0 ≤ hH') (h2 : 0 ≤ hZ')
    (hHl : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j H (Zr z)‖ ≤ K)
    (hHt : ‖iteratedFDeriv ℝ (k + 1) H (Zr z)‖ ≤ K + hH')
    (hZl : ∀ l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l Zr z‖ ≤ D ^ l)
    (hZt : ‖iteratedFDeriv ℝ (k + 1) Zr z‖ ≤ D ^ (k + 1) + hZ') {i : ℕ} (hi : i < k) :
    ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ H (Zr y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ Zr) z‖ ≤
      k.factorial * (1 + K) * D ^ (k + 2) * emark k hH' hZ' := by
  have hD0 : 0 ≤ D := by linarith
  have hDf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ H) :=
    hH.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  set Ca : ℝ := K + if i + 1 = k then hH' else 0 with hCa
  have hCa0 : 0 ≤ Ca := by rw [hCa]; split_ifs <;> linarith
  have ha : ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ H (Zr y)) z‖ ≤
      ((i + 1).factorial : ℝ) * Ca * D ^ (i + 1) := by
    have := norm_iteratedFDeriv_comp_le hDf hZ (le_top_nat' (i + 1)) z (C := Ca) (D := D)
      (fun j hj => by
        rw [norm_iteratedFDeriv_fderiv]
        rcases Nat.lt_or_ge (j + 1) (k + 1) with hlt | hge
        · exact (hHl _ (by omega) (by omega)).trans (by rw [hCa]; split_ifs <;> linarith)
        · have hj' : j + 1 = k + 1 := by omega
          rw [hj', hCa]; simp only [show i + 1 = k by omega, ↓reduceIte]; exact hHt)
      (fun l h1 h2 => hZl l h1 (by omega))
    exact this
  have hb : ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ Zr) z‖ ≤
      D ^ (k + 1 - i) * (1 + if i = 0 then hZ' else 0) := by
    rw [norm_iteratedFDeriv_fderiv, show k + 1 - (i + 1) + 1 = k + 1 - i by omega]
    split_ifs with hi0
    · subst hi0
      simp only [Nat.sub_zero]
      have hpow : 1 ≤ D ^ (k + 1) := one_le_pow₀ hD
      nlinarith
    · rw [add_zero, mul_one]
      exact hZl _ (by omega) (by omega)
  have hCa' : Ca ≤ (1 + K) * (1 + if i + 1 = k then hH' else 0) := by
    rw [hCa]; exact add_mark_le hK (by split_ifs <;> linarith)
  have hm := marks_le_emark (k := k) h1 h2 (i + 1 = k) (i = 0) (fun h => by omega)
  have hfac : ((i + 1).factorial : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hp : D ^ (i + 1) * D ^ (k + 1 - i) = D ^ (k + 2) := by
    rw [← pow_add]; congr 1; omega
  have hm1 : 0 ≤ 1 + (if i + 1 = k then hH' else 0) := by split_ifs <;> linarith
  have hm2 : 0 ≤ 1 + (if i = 0 then hZ' else 0) := by split_ifs <;> linarith
  calc _ ≤ (((i + 1).factorial : ℝ) * Ca * D ^ (i + 1)) * (D ^ (k + 1 - i) * (1 + if i = 0 then hZ' else 0)) :=
        mul_le_mul ha hb (norm_nonneg _) (by positivity)
    _ ≤ ((k.factorial : ℝ) * ((1 + K) * (1 + if i + 1 = k then hH' else 0)) * D ^ (i + 1)) *
          (D ^ (k + 1 - i) * (1 + if i = 0 then hZ' else 0)) := by
        gcongr
    _ = (k.factorial : ℝ) * (1 + K) * (D ^ (i + 1) * D ^ (k + 1 - i)) *
          ((1 + if i + 1 = k then hH' else 0) * (1 + if i = 0 then hZ' else 0)) := by ring
    _ ≤ (k.factorial : ℝ) * (1 + K) * (D ^ (i + 1) * D ^ (k + 1 - i)) * emark k hH' hZ' :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [hp]

/-- One summand of the second part of `X_r` (a non-top partition of the source term). -/
theorem xr_term2_le {G : Pos d → Pos d} {Zr : Phase d → Phase d}
    (hZ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Zr) {k : ℕ} (z : Phase d) {K D hH' hZ' : ℝ}
    (hK : 0 ≤ K) (hD : 1 ≤ D) (h1 : 0 ≤ hH') (h2 : 0 ≤ hZ')
    (hGl : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j G (Zr z).1‖ ≤ K)
    (hGt : ‖iteratedFDeriv ℝ (k + 1) G (Zr z).1‖ ≤ K + hH')
    (hZl : ∀ l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l Zr z‖ ≤ D ^ l)
    (hZt : ‖iteratedFDeriv ℝ (k + 1) Zr z‖ ≤ D ^ (k + 1) + hZ')
    (c : OrderedFinpartition (k + 1)) (hc : c.length ≠ k + 1) :
    ‖iteratedFDeriv ℝ c.length (fderiv ℝ G) (Zr z).1‖ *
        ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Zr y).1) z‖ ≤
      (1 + K) * D ^ (k + 1) * emark k hH' hZ' := by
  have hD0 : 0 ≤ D := by linarith
  have hlen : c.length ≤ k + 1 := by
    have := sum_partSize c
    calc c.length = ∑ _i : Fin c.length, 1 := by simp
      _ ≤ ∑ i, c.partSize i := Finset.sum_le_sum fun i _ => c.partSize_pos i
      _ = k + 1 := this
  have hlen1 : 1 ≤ c.length := by
    rcases Nat.lt_or_ge c.length 1 with h0 | h0
    · have hs := sum_partSize c
      have : c.length = 0 := by omega
      have hz : ∑ i, c.partSize i = 0 := by
        rw [Finset.univ_eq_empty_iff.2 (by rw [this]; exact Fin.isEmpty')]; rfl
      omega
    · exact h0
  -- the field factor
  have hg : ‖iteratedFDeriv ℝ c.length (fderiv ℝ G) (Zr z).1‖ ≤
      (1 + K) * (1 + if c.length = k then hH' else 0) := by
    rw [norm_iteratedFDeriv_fderiv]
    split_ifs with hk
    · rw [hk]; exact hGt.trans (add_mark_le hK h1)
    · exact (hGl _ (by omega) (by omega)).trans (by nlinarith)
  -- the flow factor
  have hX : ∀ l, ‖iteratedFDeriv ℝ l (fun y => (Zr y).1) z‖ ≤ ‖iteratedFDeriv ℝ l Zr z‖ :=
    fun l => norm_iteratedFDeriv_fst_le hZ l z
  have hp : ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Zr y).1) z‖ ≤
      D ^ (k + 1) * (1 + if c.length = 1 then hZ' else 0) := by
    split_ifs with h1l
    · rw [prod_eq_of_length_one c h1l (fun l => ‖iteratedFDeriv ℝ l (fun y => (Zr y).1) z‖)]
      have hpow : 1 ≤ D ^ (k + 1) := one_le_pow₀ hD
      refine (hX _).trans (hZt.trans ?_)
      nlinarith
    · rw [add_zero, mul_one]
      have h2l : 2 ≤ c.length := by omega
      calc ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Zr y).1) z‖ ≤ ∏ i, D ^ (c.partSize i) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
              (hX _).trans (hZl _ (c.partSize_pos i) (by have := partSize_lt_of_two_le c h2l i; omega))
        _ = D ^ (k + 1) := by rw [Finset.prod_pow_eq_pow_sum, sum_partSize]
  have hm := marks_le_emark (k := k) h1 h2 (c.length = k) (c.length = 1) (fun h => by omega)
  have hm1 : 0 ≤ 1 + (if c.length = k then hH' else 0) := by split_ifs <;> linarith
  have hm2 : 0 ≤ 1 + (if c.length = 1 then hZ' else 0) := by split_ifs <;> linarith
  calc _ ≤ ((1 + K) * (1 + if c.length = k then hH' else 0)) *
        (D ^ (k + 1) * (1 + if c.length = 1 then hZ' else 0)) :=
        mul_le_mul hg hp (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
    _ = (1 + K) * D ^ (k + 1) *
        ((1 + if c.length = k then hH' else 0) * (1 + if c.length = 1 then hZ' else 0)) := by ring
    _ ≤ (1 + K) * D ^ (k + 1) * emark k hH' hZ' := mul_le_mul_of_nonneg_left hm (by positivity)

/-- **L4Pt-a, part 2.** The source remainder `X_r` at one time, affine in the top excesses for `k ≥ 2`. -/
theorem xr_bound (k : ℕ) (hk : 1 ≤ k) (K2 : ℝ) (hK2 : 0 ≤ K2) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {H Zr : Phase d → Phase d} {G : Pos d → Pos d}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Zr → ∀ (z : Phase d) {K D hH' hZ' : ℝ},
      0 ≤ K → 1 ≤ D → 0 ≤ hH' → 0 ≤ hZ' →
      (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j H (Zr z)‖ ≤ K) →
      ‖iteratedFDeriv ℝ (k + 1) H (Zr z)‖ ≤ K + hH' →
      (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j G (Zr z).1‖ ≤ K) →
      ‖iteratedFDeriv ℝ (k + 1) G (Zr z).1‖ ≤ K + hH' →
      (∀ l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l Zr z‖ ≤ D ^ l) →
      ‖iteratedFDeriv ℝ (k + 1) Zr z‖ ≤ D ^ (k + 1) + hZ' →
      K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ H (Zr y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ Zr) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ G) (Zr z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Zr y).1) z‖) *
          ‖fderiv ℝ Zr z‖ ≤
        c * (1 + K) * D ^ (k + 2) * emark k hH' hZ' := by
  set S : ℝ := ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  set N : ℝ := (Fintype.card (OrderedFinpartition (k + 1)) : ℝ) with hN
  refine ⟨K2 * S * k.factorial + N, by positivity, fun {H Zr G} hH hZ z {K D hH' hZ'} hK hD h1 h2
    hHl hHt hGl hGt hZl hZt => ?_⟩
  have hD0 : 0 ≤ D := by linarith
  have hE := one_le_emark (k := k) h1 h2
  have hpart1 : ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ H (Zr y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ Zr) z‖ ≤
      S * (k.factorial * (1 + K) * D ^ (k + 2) * emark k hH' hZ') := by
    rw [hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (xr_term1_le hH hZ z hK hD h1 h2 hHl hHt hZl hZt (Finset.mem_range.1 hi)) (by positivity)
  have hpart2 : ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
        ‖iteratedFDeriv ℝ c.length (fderiv ℝ G) (Zr z).1‖ *
          ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Zr y).1) z‖ ≤
      N * ((1 + K) * D ^ (k + 1) * emark k hH' hZ') := by
    refine (Finset.sum_le_sum fun c hc => xr_term2_le hZ z hK hD h1 h2 hGl hGt hZl hZt c
      (Finset.mem_filter.1 hc).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hN]; exact_mod_cast Finset.card_filter_le _ _
  have hDZ : ‖fderiv ℝ Zr z‖ ≤ D := by
    rw [← norm_iteratedFDeriv_one]; simpa using hZl 1 le_rfl hk
  have hsum2 : 0 ≤ ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
        ‖iteratedFDeriv ℝ c.length (fderiv ℝ G) (Zr z).1‖ *
          ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Zr y).1) z‖ :=
    Finset.sum_nonneg fun c _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)
  have hpow : D ^ (k + 1) * D = D ^ (k + 2) := by rw [← pow_succ]
  calc _ ≤ K2 * (S * (k.factorial * (1 + K) * D ^ (k + 2) * emark k hH' hZ')) +
        N * ((1 + K) * D ^ (k + 1) * emark k hH' hZ') * D :=
        add_le_add (mul_le_mul_of_nonneg_left hpart1 hK2)
          (mul_le_mul hpart2 hDZ (norm_nonneg _) (by positivity))
    _ = (K2 * S * k.factorial + N) * (1 + K) * D ^ (k + 2) * emark k hH' hZ' := by
        rw [← hpow]; ring

end KineticRiesz.Impl.LaneD.L4PtM
