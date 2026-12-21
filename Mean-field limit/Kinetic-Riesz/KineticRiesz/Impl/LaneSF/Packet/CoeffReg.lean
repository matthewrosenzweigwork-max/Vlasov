module

public import KineticRiesz.Impl.LaneO.Packet.TopCarrier
public import KineticRiesz.Impl.LaneN.Packet.Section0c
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Supported

/-! # lem:packet S-F3a: regularity transfer for polynomials in `C^n` generators (T6 `CoeffRegStmt`), lane SF

Statement: lane H, Workers/H/probes/SF0_Carrier_v4.lean l.176-182 (`CoeffRegStmt d`, hash e0d7d3c8b3f2747d), accepted by lane X
(Workers/H/notes/SF0_STATEMENTS_ACCEPTED.txt).  The theorem `coeffReg_holds` states the expanded body (rule C3, no `def ... : Prop`).
The tie `example : CoeffRegStmt d := coeffReg_holds d` against H's text is kept in Workers/SF/probes (`CoeffReg_tie_*.lean`).

Route: a polynomial is the sum over its support of `coeff * ∏ γ_i ^ m_i`; `CkBOn n` is stable under `+`, scalar multiples, and
`*` with the constant `2^n` (Leibniz, `norm_iteratedFDeriv_mul_le`); each monomial of degree `k` gets the bound
`(2^n)^(k + #vars) * K^k`, and `K^k ≤ K^(totalDegree p)` since `K ≥ 1`.  No hypothesis beyond the source's. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneSF.Packet.CoeffReg

open MvPolynomial KineticRiesz KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneH.Packet.TopCarrier
open scoped ContDiff

section generic

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem ckBOn_nonneg {n : ℕ} {A : ℝ} {f : X → ℝ} (h : CkBOn n A f) : 0 ≤ A :=
  (norm_nonneg _).trans (h.2 0 (Nat.zero_le _) 0)

theorem ckBOn_mono {n : ℕ} {A B : ℝ} {f : X → ℝ} (hAB : A ≤ B) (h : CkBOn n A f) : CkBOn n B f :=
  ⟨h.1, fun j hj x => (h.2 j hj x).trans hAB⟩

theorem ckBOn_const_one (n : ℕ) : CkBOn n 1 (fun _ : X => (1 : ℝ)) := by
  refine ⟨contDiff_const, fun j _ x => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simp

theorem ckBOn_mul {n : ℕ} {A B : ℝ} {f g : X → ℝ} (hf : CkBOn n A f) (hg : CkBOn n B g) :
    CkBOn n (2 ^ n * A * B) (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun j hj x => ?_⟩
  have hA : 0 ≤ A := ckBOn_nonneg hf
  have hB : 0 ≤ B := ckBOn_nonneg hg
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (n := j) (by exact_mod_cast hj)).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.1 hi
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul (hf.2 i (by omega) x) (hg.2 (j - i) (by omega) x) (norm_nonneg _) hA
    _ = 2 ^ j * (A * B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
    _ ≤ 2 ^ n * A * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hA hB)

theorem ckBOn_sum {n : ℕ} {ι : Type} (s : Finset ι) (A : ι → ℝ) (f : ι → X → ℝ)
    (h : ∀ i ∈ s, CkBOn n (A i) (f i)) : CkBOn n (∑ i ∈ s, A i) (fun x => ∑ i ∈ s, f i x) := by
  refine ⟨ContDiff.sum (fun i hi => (h i hi).1), fun j hj x => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((h i hi).1.of_le (by exact_mod_cast hj)).contDiffAt)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).2 j hj x)

theorem ckBOn_const_mul {n : ℕ} {A : ℝ} {f : X → ℝ} (c : ℝ) (hf : CkBOn n A f) :
    CkBOn n (|c| * A) (fun x => c * f x) := by
  refine ⟨contDiff_const.mul hf.1, fun j hj x => ?_⟩
  have e : (fun x => c * f x) = fun x => c • f x := by
    funext x
    simp [smul_eq_mul]
  rw [e, iteratedFDeriv_const_smul_apply' ((hf.1.of_le (by exact_mod_cast hj)).contDiffAt), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 j hj x) (abs_nonneg c)

theorem ckBOn_pow {n : ℕ} {K : ℝ} {f : X → ℝ} (hf : CkBOn n K f) (e : ℕ) :
    CkBOn n ((2 ^ n) ^ e * K ^ e) (fun x => f x ^ e) := by
  induction e with
  | zero => simpa using ckBOn_const_one (X := X) n
  | succ e ih =>
    have h3 := ckBOn_mul ih hf
    have e1 : (fun x => f x ^ (e + 1)) = fun x => f x ^ e * f x := by
      funext x
      rw [pow_succ]
    have e2 : (2 : ℝ) ^ n * ((2 ^ n) ^ e * K ^ e) * K = (2 ^ n) ^ (e + 1) * K ^ (e + 1) := by ring
    rw [e1]
    rw [e2] at h3
    exact h3

theorem ckBOn_prod_pow {n : ℕ} {K : ℝ} {ι : Type} [DecidableEq ι] (γ : ι → X → ℝ) (m : ι → ℕ)
    (s : Finset ι) (h : ∀ v ∈ s, CkBOn n K (γ v)) :
    CkBOn n ((2 ^ n) ^ (∑ v ∈ s, m v + s.card) * K ^ (∑ v ∈ s, m v)) (fun x => ∏ v ∈ s, γ v x ^ m v) := by
  induction s using Finset.induction_on with
  | empty => simpa using ckBOn_const_one (X := X) n
  | insert a s ha ih =>
    have h1 := ckBOn_pow (h a (Finset.mem_insert_self a s)) (m a)
    have h2 := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
    have h3 := ckBOn_mul h1 h2
    have e1 : (fun x => ∏ v ∈ insert a s, γ v x ^ m v) = fun x => γ a x ^ m a * ∏ v ∈ s, γ v x ^ m v := by
      funext x
      rw [Finset.prod_insert ha]
    have e2 : (2 : ℝ) ^ n * ((2 ^ n) ^ m a * K ^ m a) *
        ((2 ^ n) ^ (∑ v ∈ s, m v + s.card) * K ^ (∑ v ∈ s, m v)) =
        (2 ^ n) ^ (∑ v ∈ insert a s, m v + (insert a s).card) * K ^ (∑ v ∈ insert a s, m v) := by
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      ring
    rw [e1]
    rw [e2] at h3
    exact h3

end generic

/-- **T6 (S-F3 engine) `CoeffRegStmt`**: regularity transfer of a polynomial in `C^n` generators; expanded body of H's accepted text
(Workers/H/probes/SF0_Carrier_v4.lean l.176-182). -/
theorem coeffReg_holds (d : ℕ) :
    ∀ (p : TPoly d) (S : Set (TVar d)), p ∈ supported ℝ S → ∀ n : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (γ : TVar d → X → ℝ) (K : ℝ),
        1 ≤ K → (∀ v ∈ S, CkBOn n K (γ v)) →
          CkBOn n (C * K ^ p.totalDegree) (fun x => MvPolynomial.eval (fun v => γ v x) p) := by
  intro p S hp n
  refine ⟨∑ m ∈ p.support, |p.coeff m| * (2 ^ n) ^ (∑ i ∈ m.support, m i + m.support.card),
    Finset.sum_nonneg fun m _ => by positivity, ?_⟩
  intro X _ _ γ K hK hγ
  have hsub : ∀ m ∈ p.support, ∀ v ∈ m.support, v ∈ S := by
    intro m hm v hv
    exact mem_supported.1 hp (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨m, hm, hv⟩))
  have hterm : ∀ m ∈ p.support,
      CkBOn n (|p.coeff m| * ((2 ^ n) ^ (∑ i ∈ m.support, m i + m.support.card) * K ^ (∑ i ∈ m.support, m i)))
        (fun x => p.coeff m * ∏ i ∈ m.support, γ i x ^ m i) := by
    intro m hm
    exact ckBOn_const_mul _ (ckBOn_prod_pow γ (fun i => m i) m.support (fun v hv => hγ v (hsub m hm v hv)))
  have hsum := ckBOn_sum p.support
    (fun m => |p.coeff m| * ((2 ^ n) ^ (∑ i ∈ m.support, m i + m.support.card) * K ^ (∑ i ∈ m.support, m i)))
    (fun m x => p.coeff m * ∏ i ∈ m.support, γ i x ^ m i) hterm
  have heval : (fun x => MvPolynomial.eval (fun v => γ v x) p) =
      fun x => ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, γ i x ^ m i := by
    funext x
    rw [eval_eq]
  rw [heval]
  refine ckBOn_mono ?_ hsum
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  have hpow : K ^ (∑ i ∈ m.support, m i) ≤ K ^ p.totalDegree := pow_le_pow_right₀ hK (le_totalDegree hm)
  calc |p.coeff m| * ((2 ^ n) ^ (∑ i ∈ m.support, m i + m.support.card) * K ^ (∑ i ∈ m.support, m i))
      = |p.coeff m| * (2 ^ n) ^ (∑ i ∈ m.support, m i + m.support.card) * K ^ (∑ i ∈ m.support, m i) := by ring
    _ ≤ |p.coeff m| * (2 ^ n) ^ (∑ i ∈ m.support, m i + m.support.card) * K ^ p.totalDegree :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

end KineticRiesz.Impl.LaneSF.Packet.CoeffReg

end
