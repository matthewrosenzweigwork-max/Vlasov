module

public import KineticRiesz.Impl.LaneD.FdBSplit

/-!
# lem:local, node L4 step 3c-5 (L4Pt, part a0): Faà di Bruno affine in the top order (lane D)

Source: proof of lem:local, l.9745-9748 and §14 of the lane plan. In the order-`m` remainder, every Faà di Bruno term
has at most one factor of the top order. The top order of the outer map is reached only by the partition into singletons;
the top order of the inner map is reached only by the one-block partition. So, for `n ≥ 2`, the bound is AFFINE in the
top-order excesses `h` (outer) and `h'` (inner):

`norm_iteratedFDeriv_comp_le_top`: if `‖D^j g (f x)‖ ≤ C` for `j < n`, `‖D^n g (f x)‖ ≤ C + h`,
`‖D^l f x‖ ≤ D^l` for `1 ≤ l < n` and `‖D^n f x‖ ≤ D^n + h'`, then
`‖D^n (g ∘ f) x‖ ≤ #OFP(n) · (C D^n + D^n h + C h')`.

This keeps the Gronwall inequality of L4Ind linear in the unknown. Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open Function

namespace KineticRiesz.Impl.LaneD.FdBTop

open KineticRiesz.Impl.LaneD.FdBSplit

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- In a partition with at least two blocks, every block is smaller than the whole. -/
theorem partSize_lt_of_two_le {n : ℕ} (c : OrderedFinpartition n) (h : 2 ≤ c.length) (i : Fin c.length) :
    c.partSize i < n := by
  have hs := sum_partSize c
  rw [← Finset.add_sum_erase Finset.univ c.partSize (Finset.mem_univ i)] at hs
  have hcard : (Finset.univ.erase i).card = c.length - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hge : (Finset.univ.erase i).card • 1 ≤ ∑ j ∈ Finset.univ.erase i, c.partSize j :=
    Finset.card_nsmul_le_sum _ _ 1 fun j _ => c.partSize_pos j
  rw [hcard, smul_eq_mul, mul_one] at hge
  omega

/-- In a one-block partition, the block is the whole. -/
theorem prod_eq_of_length_one {n : ℕ} (c : OrderedFinpartition n) (h : c.length = 1) (a : ℕ → ℝ) :
    ∏ i, a (c.partSize i) = a n := by
  have hc : (Finset.univ : Finset (Fin c.length)).card = 1 := by
    rw [Finset.card_univ, Fintype.card_fin, h]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
  have hs := sum_partSize c
  rw [hi, Finset.sum_singleton] at hs
  rw [hi, Finset.prod_singleton, hs]

/-- **Faà di Bruno, affine in the top order.** -/
theorem norm_iteratedFDeriv_comp_le_top {g : F → G} {f : E → F}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {n : ℕ} (hn : 2 ≤ n) (x : E) {C D h h' : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hgl : ∀ j, j < n → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hgn : ‖iteratedFDeriv ℝ n g (f x)‖ ≤ C + h)
    (hfl : ∀ l, 1 ≤ l → l < n → ‖iteratedFDeriv ℝ l f x‖ ≤ D ^ l)
    (hfn : ‖iteratedFDeriv ℝ n f x‖ ≤ D ^ n + h') :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      (Fintype.card (OrderedFinpartition n) : ℝ) * (C * D ^ n + D ^ n * h + C * h') := by
  rw [iteratedFDeriv_comp_eq_sum hg hf n x]
  have hDn : 0 ≤ D ^ n := pow_nonneg hD n
  have hterm : ∀ c : OrderedFinpartition n,
      ‖c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
        (fun i => iteratedFDeriv ℝ (c.partSize i) f x)‖ ≤ C * D ^ n + D ^ n * h + C * h' := by
    intro c
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    have hgle : c.length ≤ n := by
      have := sum_partSize c
      calc c.length = ∑ _i : Fin c.length, 1 := by simp
        _ ≤ ∑ i, c.partSize i := Finset.sum_le_sum fun i _ => c.partSize_pos i
        _ = n := this
    rcases Nat.lt_or_ge c.length 2 with hl | hl
    · -- one block (zero blocks is impossible)
      have hl1 : c.length = 1 := by
        rcases Nat.lt_or_ge c.length 1 with h0 | h0
        · have hs := sum_partSize c
          have : c.length = 0 := by omega
          have hz : ∑ i, c.partSize i = 0 := by
            rw [Finset.univ_eq_empty_iff.2 (by rw [this]; exact Fin.isEmpty')]; rfl
          omega
        · omega
      have hp := prod_eq_of_length_one c hl1 (fun l => ‖iteratedFDeriv ℝ l f x‖)
      rw [hp]
      have hg1 : ‖iteratedFDeriv ℝ c.length g (f x)‖ ≤ C := hgl _ (by omega)
      calc ‖iteratedFDeriv ℝ c.length g (f x)‖ * ‖iteratedFDeriv ℝ n f x‖ ≤ C * (D ^ n + h') :=
            mul_le_mul hg1 hfn (norm_nonneg _) hC
        _ ≤ C * D ^ n + D ^ n * h + C * h' := by nlinarith [mul_nonneg hDn hh]
    · -- at least two blocks: every block is below the top order
      have hprod : ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤ D ^ n := by
        calc ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤ ∏ i, D ^ (c.partSize i) :=
              Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
                hfl _ (c.partSize_pos i) (partSize_lt_of_two_le c hl i)
          _ = D ^ n := by rw [Finset.prod_pow_eq_pow_sum, sum_partSize]
      have hg2 : ‖iteratedFDeriv ℝ c.length g (f x)‖ ≤ C + h := by
        rcases Nat.lt_or_ge c.length n with h1 | h1
        · exact (hgl _ h1).trans (by linarith)
        · rw [show c.length = n by omega]; exact hgn
      calc ‖iteratedFDeriv ℝ c.length g (f x)‖ * ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤
            (C + h) * D ^ n := mul_le_mul hg2 hprod (Finset.prod_nonneg fun i _ => norm_nonneg _)
              (by linarith)
        _ ≤ C * D ^ n + D ^ n * h + C * h' := by nlinarith [mul_nonneg hC hh']
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ => hterm c).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end KineticRiesz.Impl.LaneD.FdBTop
