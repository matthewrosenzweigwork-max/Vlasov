module

public import KineticRiesz.Impl.LaneD.FdBTop

/-! # Lane O checked helper: finite-smoothness Faà di Bruno, affine in the top order (for lem:packet S-E1)
Author: worker-O (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: C.
Provenance: the proof of `norm_iteratedFDeriv_comp_le_top` in the staged `KineticRiesz.Impl.LaneD.FdBTop` (lane D) is reused
verbatim after its first step; only the sum formula is re-derived from Mathlib's `iteratedFDeriv_comp` at order `n ≤ n`
(`ContDiffAt n`), so that the lemma applies to `C^n` maps (the inverse map of S-E1 is only `C^(m-1)`).
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz.Impl.LaneD.FdBSplit KineticRiesz.Impl.LaneD.FdBTop

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Faà di Bruno as a finite sum over ordered finpartitions, for `C^n` at a point. -/
theorem iteratedFDeriv_comp_eq_sum_of_contDiffAt {g : F → G} {f : E → F} {n : ℕ} {x : E}
    (hg : ContDiffAt ℝ (n : WithTop ℕ∞) g (f x)) (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f x) :
    iteratedFDeriv ℝ n (g ∘ f) x = ∑ c : OrderedFinpartition n,
      c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
        (fun i => iteratedFDeriv ℝ (c.partSize i) f x) := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  rfl

/-- **Faà di Bruno, affine in the top order, for finite smoothness `C^n` at the point** (the staged
`LaneD.FdBTop.norm_iteratedFDeriv_comp_le_top` with `C^∞` hypotheses replaced by `ContDiffAt n`;
same proof after the sum formula). -/
theorem norm_iteratedFDeriv_comp_le_top_of_contDiffAt {g : F → G} {f : E → F}
    {n : ℕ} (hn : 2 ≤ n) (x : E)
    (hg : ContDiffAt ℝ (n : WithTop ℕ∞) g (f x)) (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f x) {C D h h' : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hgl : ∀ j, j < n → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hgn : ‖iteratedFDeriv ℝ n g (f x)‖ ≤ C + h)
    (hfl : ∀ l, 1 ≤ l → l < n → ‖iteratedFDeriv ℝ l f x‖ ≤ D ^ l)
    (hfn : ‖iteratedFDeriv ℝ n f x‖ ≤ D ^ n + h') :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      (Fintype.card (OrderedFinpartition n) : ℝ) * (C * D ^ n + D ^ n * h + C * h') := by
  rw [iteratedFDeriv_comp_eq_sum_of_contDiffAt hg hf]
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

end KineticRiesz.Impl.LaneO.Packet
