module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Ring.GeomSum
public import KineticRiesz.Frozen.LaneF.ShortRep
public import KineticRiesz.Frozen.LaneF.GridIdx

/-!
# th:class TC-1 (eq:self, l.3916 and l.3943-3951), author A: the lattice sum behind `ε_n²`

For `q ≥ 1`, `M ≥ 1`, and the sup-norm on `ℤ^q`:
`∑_{0 < ‖k‖∞ ≤ M} ‖k‖∞^{-s} ≤ 2q 3^{q-1} (1 + log M) M^{max(q-s, 0)}`.
The source groups the nonzero grid angles by distance `≈ 2^h/m`. Here the grouping is by shells `‖k‖∞ = r`,
whose cardinality is `(2r+1)^q - (2r-1)^q ≤ 2q (3r)^{q-1}`. The harmonic bound
(`harmonic_le_one_add_log`) gives the logarithm.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open Finset

/-- Sup-norm of an integer vector. -/
@[expose] def supAbs {q : ℕ} (k : Fin q → ℤ) : ℕ := univ.sup fun ℓ => (k ℓ).natAbs

/-- The integer box `‖k‖∞ ≤ r`. -/
@[expose] def box (q r : ℕ) : Finset (Fin q → ℤ) := Fintype.piFinset fun _ => Icc (-(r : ℤ)) r

theorem mem_box {q r : ℕ} {k : Fin q → ℤ} : k ∈ box q r ↔ supAbs k ≤ r := by
  simp only [box, Fintype.mem_piFinset, mem_Icc, supAbs, Finset.sup_le_iff, mem_univ, true_imp_iff]
  refine forall_congr' fun ℓ => ?_
  rw [← abs_le, Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

theorem card_box (q r : ℕ) : (box q r).card = (2 * r + 1) ^ q := by
  rw [box, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

theorem supAbs_eq_zero {q : ℕ} {k : Fin q → ℤ} (h : supAbs k = 0) : k = 0 := by
  funext ℓ
  have : (k ℓ).natAbs ≤ supAbs k := Finset.le_sup (f := fun ℓ => (k ℓ).natAbs) (mem_univ ℓ)
  rw [h] at this
  simpa using Nat.le_zero.1 this

theorem card_shell {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (((box q r).filter fun k => supAbs k = r).card : ℝ) ≤ 2 * q * 3 ^ (q - 1) * (r : ℝ) ^ (q - 1) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := box q r) (p := fun k => supAbs k = r)
  have hlow : ((box q r).filter fun k => ¬ supAbs k = r) = box q (r - 1) := by
    ext k
    simp only [mem_filter, mem_box]
    omega
  rw [hlow, card_box, card_box] at hsplit
  have hc : (((box q r).filter fun k => supAbs k = r).card : ℝ) =
      ((2 * r + 1 : ℕ) : ℝ) ^ q - ((2 * (r - 1) + 1 : ℕ) : ℝ) ^ q := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hsplit
    push_cast at this ⊢
    linarith
  rw [hc]
  set a : ℝ := ((2 * r + 1 : ℕ) : ℝ) with ha
  set b : ℝ := ((2 * (r - 1) + 1 : ℕ) : ℝ) with hb
  have hab : a - b = 2 := by
    simp only [ha, hb]; push_cast [Nat.cast_sub hr]; ring
  have hb0 : 0 ≤ b := by positivity
  have hba : b ≤ a := by linarith
  have hgeom : a ^ q - b ^ q = (∑ i ∈ range q, a ^ i * b ^ (q - 1 - i)) * (a - b) :=
    (geom_sum₂_mul a b q).symm
  have hterm : ∀ i ∈ range q, a ^ i * b ^ (q - 1 - i) ≤ a ^ (q - 1) := by
    intro i hi
    have hi' : i ≤ q - 1 := by have := mem_range.1 hi; omega
    calc a ^ i * b ^ (q - 1 - i) ≤ a ^ i * a ^ (q - 1 - i) := by gcongr
      _ = a ^ (q - 1) := by rw [← pow_add]; congr 1; omega
  have hsum : ∑ i ∈ range q, a ^ i * b ^ (q - 1 - i) ≤ q * a ^ (q - 1) := by
    have := sum_le_sum hterm
    simpa [sum_const, card_range, nsmul_eq_mul] using this
  have ha3 : a ≤ 3 * r := by
    simp only [ha]; push_cast
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have ha0 : 0 ≤ a := by positivity
  calc a ^ q - b ^ q = (∑ i ∈ range q, a ^ i * b ^ (q - 1 - i)) * 2 := by rw [hgeom, hab]
    _ ≤ (q * a ^ (q - 1)) * 2 := by gcongr
    _ ≤ (q * (3 * r) ^ (q - 1)) * 2 := by gcongr
    _ = 2 * q * 3 ^ (q - 1) * (r : ℝ) ^ (q - 1) := by rw [mul_pow]; ring

/-- `r^{q-1} r^{-s} ≤ r^{-1} M^{max(q-s,0)}` for `1 ≤ r ≤ M`. -/
theorem pow_rpow_le {q r M : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) (hrM : r ≤ M) (s : ℝ) :
    (r : ℝ) ^ (q - 1) * (r : ℝ) ^ (-s) ≤ (r : ℝ)⁻¹ * (M : ℝ) ^ max ((q : ℝ) - s) 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrM' : (r : ℝ) ≤ M := by exact_mod_cast hrM
  have e : (r : ℝ) ^ (q - 1) * (r : ℝ) ^ (-s) = (r : ℝ)⁻¹ * (r : ℝ) ^ ((q : ℝ) - s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0, ← Real.rpow_neg_one, ← Real.rpow_add hr0]
    congr 1
    push_cast [Nat.cast_sub hq]
    ring
  rw [e]
  gcongr
  rcases le_total 0 ((q : ℝ) - s) with h | h
  · rw [max_eq_left h]; exact Real.rpow_le_rpow hr0.le hrM' h
  · rw [max_eq_right h, Real.rpow_zero]; exact Real.rpow_le_one_of_one_le_of_nonpos hr1 h

/-- **Lattice sum** (eq:self core). -/
theorem lattice_sum_le {q M : ℕ} (hq : 1 ≤ q) (s : ℝ) :
    ∑ k ∈ (box q M).filter (· ≠ 0), ((supAbs k : ℕ) : ℝ) ^ (-s) ≤
      2 * q * 3 ^ (q - 1) * (1 + Real.log M) * (M : ℝ) ^ max ((q : ℝ) - s) 0 := by
  set C : ℝ := 2 * q * 3 ^ (q - 1) with hC
  set P : ℝ := (M : ℝ) ^ max ((q : ℝ) - s) 0 with hP
  have hC0 : 0 ≤ C := by positivity
  have hP0 : 0 ≤ P := by positivity
  set g : ℕ → ℝ := fun r => ∑ k ∈ ((box q M).filter (· ≠ 0)).filter (fun k => supAbs k = r),
    ((supAbs k : ℕ) : ℝ) ^ (-s) with hg
  have hfib : ∑ k ∈ (box q M).filter (· ≠ 0), ((supAbs k : ℕ) : ℝ) ^ (-s) =
      ∑ r ∈ range (M + 1), g r := by
    rw [hg]
    refine (Finset.sum_fiberwise_of_maps_to (g := supAbs) (t := range (M + 1)) ?_ _).symm
    intro k hk
    rw [mem_range, Nat.lt_succ_iff, ← mem_box]
    exact (mem_filter.1 hk).1
  have hg0 : g 0 = 0 := by
    rw [hg]
    refine sum_eq_zero fun k hk => ?_
    simp only [mem_filter] at hk
    exact absurd (supAbs_eq_zero hk.2) hk.1.2
  have hgr : ∀ i ∈ range M, g (i + 1) ≤ C * P * ((i + 1 : ℕ) : ℝ)⁻¹ := by
    intro i hi
    have hiM : i + 1 ≤ M := mem_range.1 hi
    have hcong : g (i + 1) = (((box q M).filter (· ≠ 0)).filter
        (fun k => supAbs k = i + 1)).card * (((i + 1 : ℕ) : ℝ) ^ (-s)) := by
      rw [hg]; dsimp only
      rw [sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], sum_const, nsmul_eq_mul]
    have hsub : (((box q M).filter (· ≠ 0)).filter (fun k => supAbs k = i + 1)) ⊆
        (box q (i + 1)).filter fun k => supAbs k = i + 1 := by
      intro k hk
      simp only [mem_filter] at hk ⊢
      exact ⟨mem_box.2 hk.2.le, hk.2⟩
    have hcard := (Nat.cast_le (α := ℝ)).2 (card_le_card hsub)
    have hsh := card_shell (r := i + 1) hq (by omega)
    have hpow := pow_rpow_le hq (by omega : 1 ≤ i + 1) hiM s
    rw [hcong]
    calc ((((box q M).filter (· ≠ 0)).filter (fun k => supAbs k = i + 1)).card : ℝ) *
          ((i + 1 : ℕ) : ℝ) ^ (-s)
        ≤ (C * ((i + 1 : ℕ) : ℝ) ^ (q - 1)) * ((i + 1 : ℕ) : ℝ) ^ (-s) := by
          gcongr; exact hcard.trans hsh
      _ = C * (((i + 1 : ℕ) : ℝ) ^ (q - 1) * ((i + 1 : ℕ) : ℝ) ^ (-s)) := by ring
      _ ≤ C * (((i + 1 : ℕ) : ℝ)⁻¹ * P) := by gcongr
      _ = C * P * ((i + 1 : ℕ) : ℝ)⁻¹ := by ring
  have hharm : ∑ i ∈ range M, ((i + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log M := by
    have h := harmonic_le_one_add_log M
    have e : ((harmonic M : ℚ) : ℝ) = ∑ i ∈ range M, ((i + 1 : ℕ) : ℝ)⁻¹ := by
      simp [harmonic]
    rw [← e]; exact h
  rw [hfib, sum_range_succ', hg0, add_zero]
  calc ∑ i ∈ range M, g (i + 1) ≤ ∑ i ∈ range M, C * P * ((i + 1 : ℕ) : ℝ)⁻¹ := sum_le_sum hgr
    _ = C * P * ∑ i ∈ range M, ((i + 1 : ℕ) : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ C * P * (1 + Real.log M) := by gcongr
    _ = C * (1 + Real.log M) * P := by ring

open KineticRiesz.LaneF in
theorem natAbs_shortRep_le {m : ℕ} (k : Fin m) : (shortRep k).natAbs ≤ m := by
  have := k.isLt
  unfold shortRep; split_ifs <;> omega

open KineticRiesz.LaneF in
theorem shortRep_injective {m : ℕ} : Function.Injective (shortRep (m := m)) := by
  intro k k' h
  have := k.isLt; have := k'.isLt
  unfold shortRep at h
  ext; split_ifs at h <;> omega

open KineticRiesz.LaneF in
/-- The shortest-representative vector of a grid index. -/
@[expose] def repVec {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) : Fin q → ℤ :=
  fun ℓ => shortRep (α ℓ)

open KineticRiesz.LaneF in
/-- **Grid form of the eq:self sum.** The sum runs over the nonzero indices of a grid whose sides are `≤ M`,
using the same filter as the frozen `selfForce`. -/
theorem grid_sum_le {q : ℕ} (hq : 1 ≤ q) {side : Fin q → ℕ} {M : ℕ} (hM : ∀ ℓ, side ℓ ≤ M)
    (s : ℝ) :
    ∑ α ∈ univ.filter (fun α : GridIdx side => ∃ ℓ, (α ℓ).val ≠ 0),
        ((supAbs (repVec α) : ℕ) : ℝ) ^ (-s) ≤
      2 * q * 3 ^ (q - 1) * (1 + Real.log M) * (M : ℝ) ^ max ((q : ℝ) - s) 0 := by
  have hinj : Set.InjOn (repVec (side := side))
      (univ.filter (fun α : GridIdx side => ∃ ℓ, (α ℓ).val ≠ 0) : Set (GridIdx side)) := by
    intro α _ α' _ h
    funext ℓ
    exact shortRep_injective (congrFun h ℓ)
  rw [← sum_image (f := fun k => ((supAbs k : ℕ) : ℝ) ^ (-s)) hinj]
  refine le_trans ?_ (lattice_sum_le (M := M) hq s)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro k hk
  obtain ⟨α, hα, rfl⟩ := mem_image.1 hk
  obtain ⟨ℓ, hℓ⟩ := (mem_filter.1 hα).2
  refine mem_filter.2 ⟨mem_box.2 ?_, ?_⟩
  · refine Finset.sup_le fun ℓ' _ => (natAbs_shortRep_le (α ℓ')).trans (hM ℓ')
  · intro h0
    have h1 : shortRep (α ℓ) = shortRep (⟨0, by have := (α ℓ).isLt; omega⟩ : Fin (side ℓ)) := by
      have := congrFun h0 ℓ
      simp only [repVec, Pi.zero_apply] at this
      rw [this]; simp [shortRep]
    exact hℓ (congrArg Fin.val (shortRep_injective h1))

end KineticRiesz.Impl.LaneA.ThClass
