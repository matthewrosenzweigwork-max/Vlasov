module

public import KineticRiesz.Impl.LaneD.FdBTop

/-!
# lem:local, node L4 step 3c-5 (L4Pt-a, part 1): the transport remainder, affine in the top flow order (lane D)

Source: proof of lem:local, l.9745-9748 (homogeneous bounds by Faà di Bruno and the variation system). The first
remainder term of `l4_phi_int` is
`TT = Σ_{i ≤ k} C(k+1, i+1) ‖D^{i+1}(Df₀ ∘ Z₀) z‖ ‖D^{k-i}(DZ₀) z‖`.
It contains flow derivatives of order at most `k + 1 = m - 1`. Order `k + 1` is the top order. It is bounded only in
integral form (FlowDerivInt) by the Gronwall unknown, as `D^{k+1} + h'`. For `k ≥ 1`, each product has at most one
top-order factor, so

`tt_bound`: `TT ≤ c_k A D^{k+2} (1 + h')` when `‖D^i f₀ (Z₀ z)‖ ≤ A` (`i ≤ k+2`), `‖D^l Z₀ z‖ ≤ D^l` (`1 ≤ l ≤ k`)
and `‖D^{k+1} Z₀ z‖ ≤ D^{k+1} + h'`, with `D ≥ 1`.

Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open Function

namespace KineticRiesz.Impl.LaneD.L4PtA

open KineticRiesz.Impl.LaneD.FdBTop KineticRiesz.Impl.LaneD.FdBSplit

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem le_top_nat' (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

/-- Two marks that are never both on. -/
theorem mark_mul_le {h : ℝ} (hh : 0 ≤ h) (p q : Prop) [Decidable p] [Decidable q] (hpq : ¬(p ∧ q)) :
    (1 + if p then h else 0) * (1 + if q then h else 0) ≤ 1 + h := by
  by_cases h1 : p
  · have h2 : ¬q := fun h2 => hpq ⟨h1, h2⟩
    simp only [h1, h2, ↓reduceIte, add_zero, mul_one, le_refl]
  · simp only [h1, ↓reduceIte, add_zero, one_mul]
    split_ifs <;> linarith

theorem one_le_mark {h : ℝ} (hh : 0 ≤ h) (p : Prop) [Decidable p] : 1 ≤ 1 + if p then h else 0 := by
  split_ifs <;> linarith

/-- The Faà di Bruno constant used below. -/
@[expose] noncomputable def cFdB (N : ℕ) : ℝ := (N.factorial : ℝ) + Fintype.card (OrderedFinpartition N)

theorem cFdB_nonneg (N : ℕ) : 0 ≤ cFdB N := by unfold cFdB; positivity

/-- Faà di Bruno with the top order in the inner map, marked. -/
theorem norm_comp_le_marked {g : F → G} {f : E → F}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {N : ℕ} (hN : 2 ≤ N) (x : E) {C D h' : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hh' : 0 ≤ h')
    (hgl : ∀ j, j ≤ N → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hfl : ∀ l, 1 ≤ l → l < N → ‖iteratedFDeriv ℝ l f x‖ ≤ D ^ l)
    (hfn : ‖iteratedFDeriv ℝ N f x‖ ≤ D ^ N + h') {n : ℕ} (hnN : n ≤ N) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ cFdB N * C * D ^ n * (1 + if n = N then h' else 0) := by
  have hD0 : 0 ≤ D := by linarith
  have hDn : 1 ≤ D ^ n := one_le_pow₀ hD
  rcases Nat.lt_or_ge n N with hlt | hge
  · simp only [hlt.ne, ↓reduceIte, add_zero, mul_one]
    have h := norm_iteratedFDeriv_comp_le hg hf (le_top_nat' n) x (C := C) (D := D)
      (fun i hi => hgl i (by omega)) (fun i h1 h2 => hfl i h1 (by omega))
    refine h.trans ?_
    have hfac : (n.factorial : ℝ) ≤ cFdB N := by
      unfold cFdB
      have : (n.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hlt.le
      have : (0 : ℝ) ≤ Fintype.card (OrderedFinpartition N) := by positivity
      linarith
    have := mul_nonneg hC (pow_nonneg hD0 n)
    nlinarith
  · have hnE : n = N := le_antisymm hnN hge
    subst hnE
    simp only [↓reduceIte]
    have h := norm_iteratedFDeriv_comp_le_top hg hf hN x hC hD0 le_rfl hh'
      (fun j hj => hgl j hj.le) ((hgl n le_rfl).trans (by linarith)) hfl hfn
    refine h.trans ?_
    have hcard : (Fintype.card (OrderedFinpartition n) : ℝ) ≤ cFdB n := by
      unfold cFdB; have : (0 : ℝ) ≤ n.factorial := by positivity
      linarith
    have e : C * D ^ n + D ^ n * 0 + C * h' ≤ C * D ^ n * (1 + h') := by
      have := mul_le_mul_of_nonneg_left hDn (mul_nonneg hC hh')
      nlinarith
    have hpos : 0 ≤ C * D ^ n + D ^ n * 0 + C * h' := by positivity
    calc (Fintype.card (OrderedFinpartition n) : ℝ) * (C * D ^ n + D ^ n * 0 + C * h')
        ≤ cFdB n * (C * D ^ n * (1 + h')) :=
          mul_le_mul hcard e hpos (cFdB_nonneg n)
      _ = cFdB n * C * D ^ n * (1 + h') := by ring

/-- One summand of `TT`. -/
theorem tt_term_le {f₀ : F → ℝ} {Z0 : E → F}
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hZ0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z0)
    {k : ℕ} (hk : 1 ≤ k) (z : E) {A D h' : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D) (hh' : 0 ≤ h')
    (hf : ∀ i, i ≤ k + 2 → ‖iteratedFDeriv ℝ i f₀ (Z0 z)‖ ≤ A)
    (hZl : ∀ l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l Z0 z‖ ≤ D ^ l)
    (hZt : ‖iteratedFDeriv ℝ (k + 1) Z0 z‖ ≤ D ^ (k + 1) + h') {i : ℕ} (hi : i < k + 1) :
    ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z0 y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ Z0) z‖ ≤
      cFdB (k + 1) * A * D ^ (k + 2) * (1 + h') := by
  have hD0 : 0 ≤ D := by linarith
  have hDf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f₀) :=
    hf₀.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  -- first factor
  have h1 : ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z0 y)) z‖ ≤
      cFdB (k + 1) * A * D ^ (i + 1) * (1 + if i + 1 = k + 1 then h' else 0) := by
    have := norm_comp_le_marked hDf hZ0 (N := k + 1) (by omega) z hA hD hh'
      (fun j hj => by rw [norm_iteratedFDeriv_fderiv]; exact hf _ (by omega))
      (fun l h1 h2 => hZl l h1 (by omega)) hZt (n := i + 1) (by omega)
    exact this
  -- second factor
  have h2 : ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ Z0) z‖ ≤
      D ^ (k + 1 - i) * (1 + if i = 0 then h' else 0) := by
    rw [norm_iteratedFDeriv_fderiv, show k + 1 - (i + 1) + 1 = k + 1 - i by omega]
    split_ifs with hi0
    · subst hi0
      have : D ^ (k + 1) * 1 ≤ D ^ (k + 1) * (1 + h') :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hD0 _)
      simp only [Nat.sub_zero]
      have hpow : 1 ≤ D ^ (k + 1) := one_le_pow₀ hD
      nlinarith
    · rw [add_zero, mul_one]
      exact hZl _ (by omega) (by omega)
  have hm := mark_mul_le hh' (i + 1 = k + 1) (i = 0) (by omega)
  have hc0 : 0 ≤ cFdB (k + 1) * A * D ^ (i + 1) := by
    have := cFdB_nonneg (k + 1); positivity
  have hp : D ^ (i + 1) * D ^ (k + 1 - i) = D ^ (k + 2) := by
    rw [← pow_add]; congr 1; omega
  calc _ ≤ (cFdB (k + 1) * A * D ^ (i + 1) * (1 + if i + 1 = k + 1 then h' else 0)) *
        (D ^ (k + 1 - i) * (1 + if i = 0 then h' else 0)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hc0 (by linarith [one_le_mark hh' (i + 1 = k + 1)]))
    _ = cFdB (k + 1) * A * (D ^ (i + 1) * D ^ (k + 1 - i)) *
        ((1 + if i + 1 = k + 1 then h' else 0) * (1 + if i = 0 then h' else 0)) := by ring
    _ ≤ cFdB (k + 1) * A * (D ^ (i + 1) * D ^ (k + 1 - i)) * (1 + h') := by
        have := cFdB_nonneg (k + 1)
        exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = cFdB (k + 1) * A * D ^ (k + 2) * (1 + h') := by rw [hp]

/-- **L4Pt-a, part 1.** The transport remainder `TT`, affine in the top flow excess `h'`. -/
theorem tt_bound (k : ℕ) (hk : 1 ≤ k) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {f₀ : F → ℝ} {Z0 : E → F}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z0 → ∀ (z : E) {A D h' : ℝ}, 0 ≤ A → 1 ≤ D → 0 ≤ h' →
      (∀ i, i ≤ k + 2 → ‖iteratedFDeriv ℝ i f₀ (Z0 z)‖ ≤ A) →
      (∀ l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l Z0 z‖ ≤ D ^ l) →
      ‖iteratedFDeriv ℝ (k + 1) Z0 z‖ ≤ D ^ (k + 1) + h' →
      ∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
          ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z0 y)) z‖ *
          ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ Z0) z‖ ≤
        c * A * D ^ (k + 2) * (1 + h') := by
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨S * cFdB (k + 1), mul_nonneg hS0 (cFdB_nonneg _), fun {f₀ Z0} hf₀ hZ0 z {A D h'} hA hD hh'
    hf hZl hZt => ?_⟩
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
        (cFdB (k + 1) * A * D ^ (k + 2) * (1 + h')) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (tt_term_le hf₀ hZ0 hk z hA hD hh' hf hZl hZt (Finset.mem_range.1 hi)) (by positivity)
    _ = S * cFdB (k + 1) * A * D ^ (k + 2) * (1 + h') := by
        rw [hS, ← Finset.sum_mul]; ring

end KineticRiesz.Impl.LaneD.L4PtA
