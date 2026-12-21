module

public import KineticRiesz.Impl.LaneA.LocalFlowJC
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# lem:local, node L5 (ε → 0), part F: the time-regularity classes (lane F)

Source: proof of lem:local, l.9802-9804 ("passing to the limit in the time integral of the
equation and then differentiating it gives a smooth solution"). Joint smoothness in `(t, z)` is
obtained by a bootstrap on the number of time derivatives.

* `Gr M φ`: for every `m ∈ M` and every `k`, `‖D^k (φ t) z‖ ≤ C (1 + ‖z‖)^m` uniformly in `t`;
* `Dt a b φ ψ`: `ψ` is the time derivative of `φ` within `[a, b]`;
* `TD a b M n φ`: `φ` is `IsJC` with growth `M`, and has `n` successive time derivatives of the
  same kind.

Closure lemmas: monotonicity, zero, time-independent maps, continuous linear maps on the left and
on the right, sums.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set
open KineticRiesz.LaneA.LocalFlow
open scoped ContDiff

variable {X X' F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Growth class: every state derivative grows at most like `(1 + ‖z‖)^m`, for every `m ∈ M`,
uniformly in time. -/
@[expose] def Gr (M : Set ℝ) (φ : ℝ → X → F) : Prop :=
  ∀ m ∈ M, ∀ k : ℕ, ∃ C : ℝ, ∀ t z, ‖iteratedFDeriv ℝ k (φ t) z‖ ≤ C * (1 + ‖z‖) ^ m

/-- `ψ` is the time derivative of `φ` within `[a, b]`. -/
@[expose] def Dt (a b : ℝ) (φ ψ : ℝ → X → F) : Prop :=
  ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => φ u z) (ψ t z) (Icc a b) t

/-- `n` successive time derivatives, each `IsJC` with growth `M`. -/
@[expose] def TD (a b : ℝ) (M : Set ℝ) : ℕ → (ℝ → X → F) → Prop
  | 0, φ => IsJC φ ∧ Gr M φ
  | n + 1, φ => IsJC φ ∧ Gr M φ ∧ ∃ ψ, Dt a b φ ψ ∧ TD a b M n ψ

theorem le_top_nat (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

omit [NormedSpace ℝ X] in
theorem one_le_weight (z : X) : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]

omit [NormedSpace ℝ X] in
theorem weight_pos (z : X) : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]

omit [NormedSpace ℝ X] in
theorem weight_rpow_nonneg (z : X) (m : ℝ) : 0 ≤ (1 + ‖z‖) ^ m :=
  Real.rpow_nonneg (weight_pos z).le m

theorem nonneg_of_bound {φ : ℝ → X → F} {k : ℕ} {m C : ℝ}
    (hC : ∀ t z, ‖iteratedFDeriv ℝ k (φ t) z‖ ≤ C * (1 + ‖z‖) ^ m) : 0 ≤ C := by
  have h := (norm_nonneg _).trans (hC 0 0)
  simpa using h

variable {a b : ℝ} {M M' : Set ℝ}

theorem TD.isJC {n : ℕ} {φ : ℝ → X → F} (h : TD a b M n φ) : IsJC φ := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1

theorem TD.gr {n : ℕ} {φ : ℝ → X → F} (h : TD a b M n φ) : Gr M φ := by
  cases n with
  | zero => exact h.2
  | succ n => exact h.2.1

theorem TD.of_succ {n : ℕ} : ∀ {φ : ℝ → X → F}, TD a b M (n + 1) φ → TD a b M n φ := by
  induction n with
  | zero => intro φ h; exact ⟨h.1, h.2.1⟩
  | succ n ih =>
    intro φ h
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    exact ⟨h1, h2, ψ, hψ, ih hT⟩

theorem Gr.weaken {φ : ℝ → X → F} (hM : ∀ m' ∈ M', ∃ m ∈ M, m ≤ m') (h : Gr M φ) :
    Gr M' φ := by
  intro m' hm' k
  obtain ⟨m, hm, hle⟩ := hM m' hm'
  obtain ⟨C, hC⟩ := h m hm k
  have hC0 := nonneg_of_bound hC
  exact ⟨C, fun t z => (hC t z).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_weight z) hle) hC0)⟩

theorem TD.weaken (hM : ∀ m' ∈ M', ∃ m ∈ M, m ≤ m') {n : ℕ} :
    ∀ {φ : ℝ → X → F}, TD a b M n φ → TD a b M' n φ := by
  induction n with
  | zero => intro φ h; exact ⟨h.1, h.2.weaken hM⟩
  | succ n ih =>
    intro φ h
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    exact ⟨h1, h2.weaken hM, ψ, hψ, ih hT⟩

theorem Gr.zero : Gr M (fun (_ : ℝ) (_ : X) => (0 : F)) := by
  intro m _ k
  refine ⟨0, fun t z => ?_⟩
  rw [iteratedFDeriv_fun_zero]
  simp

theorem TD.zero {n : ℕ} : TD a b M n (fun (_ : ℝ) (_ : X) => (0 : F)) := by
  induction n with
  | zero => exact ⟨isJC_const contDiff_const, Gr.zero⟩
  | succ n ih =>
    exact ⟨isJC_const contDiff_const, Gr.zero, fun _ _ => 0,
      fun _ _ _ => hasDerivWithinAt_const _ _ _, ih⟩

/-- A time-independent map. -/
theorem TD.const {c : X → F} (hc : ContDiff ℝ ∞ c) (hg : Gr M (fun (_ : ℝ) => c)) {n : ℕ} :
    TD a b M n (fun (_ : ℝ) => c) := by
  cases n with
  | zero => exact ⟨isJC_const hc, hg⟩
  | succ n =>
    exact ⟨isJC_const hc, hg, fun _ _ => 0, fun _ _ _ => hasDerivWithinAt_const _ _ _, TD.zero⟩

theorem Gr.clm_left (L : F →L[ℝ] G) {φ : ℝ → X → F} (hφ : ∀ t, ContDiff ℝ ∞ (φ t))
    (h : Gr M φ) : Gr M (fun t z => L (φ t z)) := by
  intro m hm k
  obtain ⟨C, hC⟩ := h m hm k
  refine ⟨‖L‖ * C, fun t z => ?_⟩
  have e := L.norm_iteratedFDeriv_comp_left (x := z) (n := k) ((hφ t).contDiffAt) (le_top_nat k)
  calc ‖iteratedFDeriv ℝ k (fun z => L (φ t z)) z‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (φ t) z‖ := e
    _ ≤ ‖L‖ * (C * (1 + ‖z‖) ^ m) := mul_le_mul_of_nonneg_left (hC t z) (norm_nonneg _)
    _ = ‖L‖ * C * (1 + ‖z‖) ^ m := by ring

theorem TD.clm_left (L : F →L[ℝ] G) {n : ℕ} :
    ∀ {φ : ℝ → X → F}, TD a b M n φ → TD a b M n (fun t z => L (φ t z)) := by
  induction n with
  | zero => intro φ h; exact ⟨isJC_clm_comp L h.1, h.2.clm_left L h.1.1⟩
  | succ n ih =>
    intro φ h
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    refine ⟨isJC_clm_comp L h1, h2.clm_left L h1.1, fun t z => L (ψ t z), fun t ht z => ?_, ih hT⟩
    exact L.hasFDerivAt.comp_hasDerivWithinAt t (hψ t ht z)

theorem Gr.add {φ φ' : ℝ → X → F} (hφ : ∀ t, ContDiff ℝ ∞ (φ t))
    (hφ' : ∀ t, ContDiff ℝ ∞ (φ' t)) (h : Gr M φ) (h' : Gr M φ') :
    Gr M (fun t z => φ t z + φ' t z) := by
  intro m hm k
  obtain ⟨C, hC⟩ := h m hm k
  obtain ⟨C', hC'⟩ := h' m hm k
  refine ⟨C + C', fun t z => ?_⟩
  show ‖iteratedFDeriv ℝ k (fun z => φ t z + φ' t z) z‖ ≤ _
  have e : (fun z => φ t z + φ' t z) = φ t + φ' t := rfl
  rw [e, iteratedFDeriv_add_apply ((hφ t).contDiffAt.of_le (le_top_nat k))
    ((hφ' t).contDiffAt.of_le (le_top_nat k))]
  calc _ ≤ ‖iteratedFDeriv ℝ k (φ t) z‖ + ‖iteratedFDeriv ℝ k (φ' t) z‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖z‖) ^ m + C' * (1 + ‖z‖) ^ m := add_le_add (hC t z) (hC' t z)
    _ = (C + C') * (1 + ‖z‖) ^ m := by ring

theorem TD.add {n : ℕ} :
    ∀ {φ φ' : ℝ → X → F}, TD a b M n φ → TD a b M n φ' →
      TD a b M n (fun t z => φ t z + φ' t z) := by
  induction n with
  | zero => intro φ φ' h h'; exact ⟨isJC_add h.1 h'.1, h.2.add h.1.1 h'.1.1 h'.2⟩
  | succ n ih =>
    intro φ φ' h h'
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    obtain ⟨h1', h2', ψ', hψ', hT'⟩ := h'
    exact ⟨isJC_add h1 h1', h2.add h1.1 h1'.1 h2', fun t z => ψ t z + ψ' t z,
      fun t ht z => HasDerivWithinAt.add (hψ t ht z) (hψ' t ht z), ih hT hT'⟩

/-- Pairs, as `inl φ + inr χ`. -/
theorem TD.prodMk {n : ℕ} {φ : ℝ → X → F} {χ : ℝ → X → G} (h : TD a b M n φ)
    (h' : TD a b M n χ) : TD a b M n (fun t z => (φ t z, χ t z)) := by
  have e : (fun t z => (φ t z, χ t z)) = fun t z =>
      ContinuousLinearMap.inl ℝ F G (φ t z) + ContinuousLinearMap.inr ℝ F G (χ t z) := by
    funext t z; simp
  rw [e]
  exact (h.clm_left _).add (h'.clm_left _)

theorem Gr.comp_clm_right (π : X' →L[ℝ] X) (hπ : ∀ z, ‖π z‖ ≤ ‖z‖) (hM : ∀ m ∈ M, 0 ≤ m)
    {φ : ℝ → X → F} (hφ : ∀ t, ContDiff ℝ ∞ (φ t)) (h : Gr M φ) :
    Gr M (fun t z => φ t (π z)) := by
  intro m hm k
  obtain ⟨C, hC⟩ := h m hm k
  have hC0 := nonneg_of_bound hC
  have hπ1 : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun z => by simpa using hπ z
  refine ⟨C, fun t z => ?_⟩
  show ‖iteratedFDeriv ℝ k (fun z => φ t (π z)) z‖ ≤ _
  have e : (fun z => φ t (π z)) = φ t ∘ π := rfl
  rw [e, π.iteratedFDeriv_comp_right (hφ t) z (le_top_nat k)]
  calc _ ≤ ‖iteratedFDeriv ℝ k (φ t) (π z)‖ * ∏ _ : Fin k, ‖π‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (C * (1 + ‖π z‖) ^ m) * 1 := by
        gcongr
        · exact hC t (π z)
        · exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hπ1
    _ ≤ C * (1 + ‖z‖) ^ m := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (weight_pos _).le
          (by linarith [hπ z]) (hM m hm)) hC0

theorem TD.comp_clm_right (π : X' →L[ℝ] X) (hπ : ∀ z, ‖π z‖ ≤ ‖z‖) (hM : ∀ m ∈ M, 0 ≤ m)
    {n : ℕ} : ∀ {φ : ℝ → X → F}, TD a b M n φ → TD a b M n (fun t z => φ t (π z)) := by
  induction n with
  | zero => intro φ h; exact ⟨isJC_comp_clm π h.1, h.2.comp_clm_right π hπ hM h.1.1⟩
  | succ n ih =>
    intro φ h
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    exact ⟨isJC_comp_clm π h1, h2.comp_clm_right π hπ hM h1.1, fun t z => ψ t (π z),
      fun t ht z => hψ t ht (π z), ih hT⟩

end KineticRiesz.Impl.LaneD.LocalLimit
