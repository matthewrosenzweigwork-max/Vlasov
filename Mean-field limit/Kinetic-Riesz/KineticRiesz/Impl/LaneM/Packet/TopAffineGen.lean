module

public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Basic.Real.Basic

/-!
# lem:packet S-F2, T4 (generic part): extracting a linear factor from a polynomial

Author M (Lane M). Pure algebra over an arbitrary variable type `σ` (no carrier): for a polynomial `p`, a variable `t` and a finite family of
variables `tv : ι → σ` such that every monomial of `p` contains at most one variable of the family, at most once, we have the exact decomposition
`p = rest tv p + ∑ i, extr (tv i) p * X (tv i)` together with the support / weighted-homogeneity / vanishing properties of the pieces.
Used by `TopAffine.lean` (the forced top-order decomposition of `D_{i_1}⋯D_{i_k} H_0`, source l.7428-7454).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneM.Packet.TopAffineGen

open MvPolynomial

variable {σ : Type*}

/-- The part of `p` consisting of the monomials with exponent `1` at `t`, with the factor `X t` removed. -/
@[expose] noncomputable def extr (t : σ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ := by
  classical
  exact ∑ s ∈ p.support.filter (fun s => s t = 1), monomial (s - Finsupp.single t 1) (p.coeff s)

/-- The part of `p` consisting of the monomials containing none of the variables `tv i`. -/
@[expose] noncomputable def rest {ι : Type*} [Fintype ι] (tv : ι → σ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ := by
  classical
  exact ∑ s ∈ p.support.filter (fun s => ∀ i, s (tv i) = 0), monomial s (p.coeff s)

theorem weight_split (w : σ → ℕ) {s : σ →₀ ℕ} {t : σ} (hs : s t = 1) :
    Finsupp.weight w s = Finsupp.weight w (s - Finsupp.single t 1) + w t := by
  classical
  have hle : Finsupp.single t 1 ≤ s := Finsupp.single_le_iff.2 (by omega)
  conv_lhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, Finsupp.weight_single]
  simp

theorem weight_ge_of_mem (w : σ → ℕ) {s : σ →₀ ℕ} {v : σ} (hv : v ∈ s.support) :
    w v ≤ Finsupp.weight w s := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => s i • w i) (fun _ _ => Nat.zero_le _) hv)
  have : 1 ≤ s v := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
  simpa using Nat.mul_le_mul_right (w v) this

theorem mem_support_extr {t : σ} {p : MvPolynomial σ ℝ} {u : σ →₀ ℕ} (hu : u ∈ (extr t p).support) :
    ∃ s ∈ p.support, s t = 1 ∧ u = s - Finsupp.single t 1 := by
  classical
  unfold extr at hu
  have := MvPolynomial.support_sum hu
  obtain ⟨s, hs, hu'⟩ := Finset.mem_biUnion.1 this
  have hs' := Finset.mem_filter.1 hs
  have := MvPolynomial.support_monomial_subset hu'
  exact ⟨s, hs'.1, hs'.2, Finset.mem_singleton.1 this⟩

theorem mem_support_rest {ι : Type*} [Fintype ι] {tv : ι → σ} {p : MvPolynomial σ ℝ} {u : σ →₀ ℕ}
    (hu : u ∈ (rest tv p).support) : u ∈ p.support ∧ ∀ i, u (tv i) = 0 := by
  classical
  unfold rest at hu
  have := MvPolynomial.support_sum hu
  obtain ⟨s, hs, hu'⟩ := Finset.mem_biUnion.1 this
  have hs' := Finset.mem_filter.1 hs
  have := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hu')
  subst this
  exact hs'

theorem extr_mul_X (t : σ) (p : MvPolynomial σ ℝ) :
    extr t p * X t = ∑ s ∈ p.support.filter (fun s => s t = 1), monomial s (p.coeff s) := by
  classical
  unfold extr
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : s t = 1 := (Finset.mem_filter.1 hs).2
  have hle : Finsupp.single t 1 ≤ s := Finsupp.single_le_iff.2 (by omega)
  rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]

/-- The exact decomposition, under the dichotomy hypothesis on the monomials of `p`. -/
theorem decomp {ι : Type*} [Fintype ι] (tv : ι → σ) (p : MvPolynomial σ ℝ)
    (h : ∀ s ∈ p.support, (∀ i, s (tv i) = 0) ∨ ∃ i0, s (tv i0) = 1 ∧ ∀ i, i ≠ i0 → s (tv i) = 0) :
    p = rest tv p + ∑ i, extr (tv i) p * X (tv i) := by
  classical
  simp_rw [extr_mul_X]
  unfold rest
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rcases h s hs with h0 | ⟨i0, hi0, hne⟩
  · simp [h0]
  · have hf : ¬ ∀ i, s (tv i) = 0 := fun hh => by have := hh i0; omega
    rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [hne i hi]) (fun hh => absurd (Finset.mem_univ i0) hh)]
    simp [hi0, hf]

theorem extr_supported (S : Set σ) (t : σ) {p : MvPolynomial σ ℝ}
    (hS : ∀ s ∈ p.support, s t = 1 → ∀ v ∈ (s - Finsupp.single t 1).support, v ∈ S) :
    extr t p ∈ supported ℝ S := by
  rw [mem_supported]
  intro v hv
  obtain ⟨u, hu, hvu⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hv)
  obtain ⟨s, hs, hst, rfl⟩ := mem_support_extr hu
  exact hS s hs hst v hvu

theorem rest_supported (S : Set σ) {ι : Type*} [Fintype ι] (tv : ι → σ) {p : MvPolynomial σ ℝ}
    (hS : ∀ s ∈ p.support, (∀ i, s (tv i) = 0) → ∀ v ∈ s.support, v ∈ S) :
    rest tv p ∈ supported ℝ S := by
  rw [mem_supported]
  intro v hv
  obtain ⟨u, hu, hvu⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hv)
  obtain ⟨hup, hu0⟩ := mem_support_rest hu
  exact hS u hup hu0 v hvu

theorem extr_homog (w : σ → ℕ) (t : σ) {p : MvPolynomial σ ℝ} {n : ℕ} (hp : IsWeightedHomogeneous w p n) :
    IsWeightedHomogeneous w (extr t p) (n - w t) := by
  intro u hu
  obtain ⟨s, hs, hst, rfl⟩ := mem_support_extr (MvPolynomial.mem_support_iff.2 hu)
  have h1 := hp (MvPolynomial.mem_support_iff.1 hs)
  have h2 := weight_split w hst
  omega

theorem rest_homog (w : σ → ℕ) {ι : Type*} [Fintype ι] (tv : ι → σ) {p : MvPolynomial σ ℝ} {n : ℕ}
    (hp : IsWeightedHomogeneous w p n) : IsWeightedHomogeneous w (rest tv p) n := by
  intro u hu
  exact hp (MvPolynomial.mem_support_iff.1 (mem_support_rest (MvPolynomial.mem_support_iff.2 hu)).1)

theorem extr_eq_zero (w : σ → ℕ) (t : σ) {p : MvPolynomial σ ℝ} {n : ℕ} (hp : IsWeightedHomogeneous w p n)
    (hn : n < w t) : extr t p = 0 := by
  by_contra hne
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.2 hne
  obtain ⟨s, hs, hst, rfl⟩ := mem_support_extr hu
  have h1 := hp (MvPolynomial.mem_support_iff.1 hs)
  have h2 := weight_split w hst
  omega

end KineticRiesz.Impl.LaneM.Packet.TopAffineGen
