module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# lem:local, node L2 (B-bound, part a): exact top-order terms (lane D)

Source: proof of lem:local, l.9636-9672 (the order-`m` terms: only `|η| = |β| = m` remain; they are
solved by variation of constants). In the Lagrangian route (RD-L2) the top-order terms of
`D^{m-1}[B(a, b)]` (with `B` bilinear: composition of `Df₀ ∘ Z` with `DZ`, or of `DH_r ∘ Z_r` with
`DZ_r`) must be extracted exactly, not just bounded.

* `norm_iteratedFDeriv_bilinear_sub_le` (subtraction trick at `x₀`):
  `‖D^n[y ↦ B (a y) (b y)] x₀ - (B (a x₀)) ∘ D^n b x₀‖ ≤ ‖B‖ Σ_{i<n} C(n,i+1) ‖D^{i+1} a x₀‖ ‖D^{n-i-1} b x₀‖`.
  The remainder contains no `D^n b`.
* `OrderedFinpartition.sum_partSize`, `partSize_eq_one_of_length_eq`: a partition of `n` into `n` blocks
  has all blocks of size one (used to isolate the term with `D^n g` in Faà di Bruno).
* `iteratedFDeriv_comp_eq_sum`, `norm_iteratedFDeriv_comp_sub_top_le`, `norm_top_term_le`,
  `length_le_pred_of_ne`: Faà di Bruno split into the terms with `n` blocks (carrying `D^n g`, blocks of
  size one) and the rest (at most `n - 1` derivatives of the outer function).
* `norm_iteratedFDeriv_bilinear_sub_sub_le` (two-sided, `n = k + 1 ≥ 1`): both top terms
  `B(a x₀) ∘ D^n b` and `B(·, b x₀) ∘ D^n a` exact, remainder with `1 ≤ i ≤ n-1` only.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneD.FdBSplit

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Exact top term of `D^n` of a bilinear expression, with the remainder bounded by lower orders of `b`. -/
theorem norm_iteratedFDeriv_bilinear_sub_le (B : E →L[ℝ] F →L[ℝ] G) {a : D → E} {b : D → F}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (n : ℕ) (x₀ : D) :
    ‖iteratedFDeriv ℝ n (fun y => B (a y) (b y)) x₀ -
        (B (a x₀)).compContinuousMultilinearMap (iteratedFDeriv ℝ n b x₀)‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) a x₀‖ *
        ‖iteratedFDeriv ℝ (n - (i + 1)) b x₀‖ := by
  have hle : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  set a' : D → E := fun y => a y - a x₀ with ha'
  have ha'c : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a' := ha.sub contDiff_const
  have hsplit : (fun y => B (a y) (b y)) =
      (fun y => B (a' y) (b y)) + (fun y => (B (a x₀)) (b y)) := by
    funext y; simp [ha', map_sub]
  have h1 : ContDiffAt ℝ n (fun y => B (a' y) (b y)) x₀ :=
    ((B.isBoundedBilinearMap.contDiff.comp (ha'c.prodMk hb)).of_le hle).contDiffAt
  have h2 : ContDiffAt ℝ n (fun y => (B (a x₀)) (b y)) x₀ :=
    (((B (a x₀)).contDiff.comp hb).of_le hle).contDiffAt
  have h3 : iteratedFDeriv ℝ n (fun y => (B (a x₀)) (b y)) x₀ =
      (B (a x₀)).compContinuousMultilinearMap (iteratedFDeriv ℝ n b x₀) :=
    (B (a x₀)).iteratedFDeriv_comp_left (hb.of_le hle).contDiffAt le_rfl
  rw [hsplit, iteratedFDeriv_add_apply h1 h2, h3, add_sub_cancel_right]
  refine (B.norm_iteratedFDeriv_le_of_bilinear ha'c hb x₀ hle).trans ?_
  gcongr
  rw [Finset.sum_range_succ']
  have h0 : ((n.choose 0 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 0 a' x₀‖ *
      ‖iteratedFDeriv ℝ (n - 0) b x₀‖ = 0 := by
    simp [ha']
  rw [h0, add_zero]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  have hD : iteratedFDeriv ℝ (i + 1) a' x₀ = iteratedFDeriv ℝ (i + 1) a x₀ := by
    have e : a' = a - fun _ => a x₀ := rfl
    rw [e, iteratedFDeriv_sub_apply (ha.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      contDiffAt_const, iteratedFDeriv_succ_const]
    simp
  rw [hD]

/-- Two-sided split: for `n ≥ 1`, both top terms are exact and the remainder has only mixed orders. -/
theorem norm_iteratedFDeriv_bilinear_sub_sub_le (B : E →L[ℝ] F →L[ℝ] G) {a : D → E} {b : D → F}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (k : ℕ) (x₀ : D) :
    ‖iteratedFDeriv ℝ (k + 1) (fun y => B (a y) (b y)) x₀ -
        (B (a x₀)).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 1) b x₀) -
        (B.flip (b x₀)).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 1) a x₀)‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) a x₀‖ * ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) b x₀‖ := by
  set n := k + 1 with hn
  have hle : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  set a' : D → E := fun y => a y - a x₀ with ha'
  set b' : D → F := fun y => b y - b x₀ with hb'
  have ha'c : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a' := ha.sub contDiff_const
  have hb'c : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b' := hb.sub contDiff_const
  have hsplit : (fun y => B (a y) (b y)) =
      (fun y => B (a' y) (b' y)) + (fun y => (B (a x₀)) (b y)) +
        (fun y => (B.flip (b x₀)) (a y)) - (fun _ => B (a x₀) (b x₀)) := by
    funext y; simp [ha', hb', map_sub]; abel
  have c1 : ContDiffAt ℝ n (fun y => B (a' y) (b' y)) x₀ :=
    ((B.isBoundedBilinearMap.contDiff.comp (ha'c.prodMk hb'c)).of_le hle).contDiffAt
  have c2 : ContDiffAt ℝ n (fun y => (B (a x₀)) (b y)) x₀ :=
    (((B (a x₀)).contDiff.comp hb).of_le hle).contDiffAt
  have c3 : ContDiffAt ℝ n (fun y => (B.flip (b x₀)) (a y)) x₀ :=
    (((B.flip (b x₀)).contDiff.comp ha).of_le hle).contDiffAt
  have e2 : iteratedFDeriv ℝ n (fun y => (B (a x₀)) (b y)) x₀ =
      (B (a x₀)).compContinuousMultilinearMap (iteratedFDeriv ℝ n b x₀) :=
    (B (a x₀)).iteratedFDeriv_comp_left (hb.of_le hle).contDiffAt le_rfl
  have e3 : iteratedFDeriv ℝ n (fun y => (B.flip (b x₀)) (a y)) x₀ =
      (B.flip (b x₀)).compContinuousMultilinearMap (iteratedFDeriv ℝ n a x₀) :=
    (B.flip (b x₀)).iteratedFDeriv_comp_left (ha.of_le hle).contDiffAt le_rfl
  have c12 : ContDiffAt ℝ n ((fun y => B (a' y) (b' y)) + (fun y => (B (a x₀)) (b y))) x₀ :=
    c1.add c2
  have c123 : ContDiffAt ℝ n ((fun y => B (a' y) (b' y)) + (fun y => (B (a x₀)) (b y)) +
      (fun y => (B.flip (b x₀)) (a y))) x₀ := c12.add c3
  rw [hsplit, iteratedFDeriv_sub_apply c123 contDiffAt_const,
    iteratedFDeriv_add_apply c12 c3, iteratedFDeriv_add_apply c1 c2, e2, e3,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
  have hcancel : ∀ (X Y Z : ContinuousMultilinearMap ℝ (fun _ : Fin n => D) G),
      X + Y + Z - Y - Z = X := fun X Y Z => by abel
  rw [hcancel]
  refine (B.norm_iteratedFDeriv_le_of_bilinear ha'c hb'c x₀ hle).trans ?_
  gcongr
  have hA : ∀ i, 1 ≤ i → iteratedFDeriv ℝ i a' x₀ = iteratedFDeriv ℝ i a x₀ := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e : a' = a - fun _ => a x₀ := rfl
    rw [e, iteratedFDeriv_sub_apply (ha.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      contDiffAt_const, iteratedFDeriv_succ_const]
    simp
  have hB : ∀ i, 1 ≤ i → iteratedFDeriv ℝ i b' x₀ = iteratedFDeriv ℝ i b x₀ := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e : b' = b - fun _ => b x₀ := rfl
    rw [e, iteratedFDeriv_sub_apply (hb.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      contDiffAt_const, iteratedFDeriv_succ_const]
    simp
  rw [hn, Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : (((k + 1).choose 0 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 0 a' x₀‖ *
      ‖iteratedFDeriv ℝ (k + 1 - 0) b' x₀‖ = 0 := by simp [ha']
  have hlast : (((k + 1).choose (k + 1) : ℕ) : ℝ) * ‖iteratedFDeriv ℝ (k + 1) a' x₀‖ *
      ‖iteratedFDeriv ℝ (k + 1 - (k + 1)) b' x₀‖ = 0 := by
    rw [Nat.sub_self, norm_iteratedFDeriv_zero]
    simp [hb']
  rw [h0, hlast, add_zero, add_zero]
  refine Finset.sum_le_sum fun i hi => le_of_eq ?_
  rw [Finset.mem_range] at hi
  rw [hA (i + 1) (by omega), hB (k + 1 - (i + 1)) (by omega)]

/-- The block sizes of an ordered finpartition of `n` add up to `n`. -/
theorem sum_partSize {n : ℕ} (c : OrderedFinpartition n) : ∑ i, c.partSize i = n := by
  have := Fintype.card_congr c.equivSigma
  simpa [Fintype.card_sigma] using this

/-- A partition of `n` into `n` blocks has only blocks of size one. -/
theorem partSize_eq_one_of_length_eq {n : ℕ} (c : OrderedFinpartition n) (h : c.length = n)
    (i : Fin c.length) : c.partSize i = 1 := by
  have hs := sum_partSize c
  have hpos : ∀ j, 1 ≤ c.partSize j := fun j => c.partSize_pos j
  have hsum : ∑ j, (c.partSize j - 1) = 0 := by
    have e : ∑ j, (c.partSize j - 1) + ∑ _j : Fin c.length, 1 = ∑ j, c.partSize j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hpos j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at e
    omega
  have := (Finset.sum_eq_zero_iff.1 hsum) i (Finset.mem_univ _)
  have := hpos i
  omega

/-- Faà di Bruno as a finite sum over ordered finpartitions. -/
theorem iteratedFDeriv_comp_eq_sum {g : F → G} {f : E → F}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (g ∘ f) x = ∑ c : OrderedFinpartition n,
      c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
        (fun i => iteratedFDeriv ℝ (c.partSize i) f x) := by
  rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt (WithTop.coe_le_coe.2 le_top)]
  rfl

/-- Split into the terms with `n` blocks (all of size one; these carry `D^n g`) and the rest
(`c.length ≤ n - 1`), with the rest bounded block by block. -/
theorem norm_iteratedFDeriv_comp_sub_top_le {g : F → G} {f : E → F}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x -
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition n => c.length = n),
          c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
            (fun i => iteratedFDeriv ℝ (c.partSize i) f x)‖ ≤
      ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition n => c.length ≠ n),
        ‖iteratedFDeriv ℝ c.length g (f x)‖ * ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ := by
  rw [iteratedFDeriv_comp_eq_sum hg hf n x, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : OrderedFinpartition n => c.length = n), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  exact c.norm_compAlongOrderedFinpartition_le _ _

/-- A top term (`n` blocks) is bounded by `‖D^n g‖ ‖D f‖^n`. -/
theorem norm_top_term_le {n : ℕ} (c : OrderedFinpartition n) (h : c.length = n)
    (q : ContinuousMultilinearMap ℝ (fun _ : Fin c.length => F) G) {f : E → F} (x : E) :
    ‖c.compAlongOrderedFinpartition q (fun i => iteratedFDeriv ℝ (c.partSize i) f x)‖ ≤
      ‖q‖ * ‖iteratedFDeriv ℝ 1 f x‖ ^ n := by
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans (le_of_eq ?_)
  congr 1
  have e : ∀ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := fun i => by
    rw [partSize_eq_one_of_length_eq c h i]
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h]

/-- The remaining terms use at most `n - 1` derivatives of the outer function. -/
theorem length_le_pred_of_ne {n : ℕ} (c : OrderedFinpartition n) (h : c.length ≠ n) :
    c.length ≤ n - 1 := by
  have := c.length_le
  omega

end KineticRiesz.Impl.LaneD.FdBSplit
