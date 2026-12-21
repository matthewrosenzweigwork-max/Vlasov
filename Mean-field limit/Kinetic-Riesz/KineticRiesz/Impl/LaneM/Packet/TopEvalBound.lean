module

public import KineticRiesz.Impl.LaneO.Packet.TopCarrier
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Abs

/-!
# lem:packet S-F2, T5: sup bound of a carrier polynomial (`eval_bound`)

Author M (Lane M). Accepted statement text: `Workers/H/probes/SF0_Carrier_v4.lean` lines 169-172 (`EvalBoundStmt`, hash f699879f218feb0f),
accepted by X (REVIEW_SF0.md) and recorded in `Workers/H/notes/SF0_STATEMENTS_ACCEPTED.txt`; source l.7428-7454 ("`‖R_k‖ ≤ C(K)`", "`a_k` bounded").
The carrier is `KineticRiesz.Impl.LaneO.Packet.TopCarrier` (O, not copied). Rule C3: no `def …Stmt : Prop` here; the theorem is stated with the expanded body.
`mvpoly_eval_bound` is the generic helper (any variable type): `C = ∑ |coeff|`, each monomial has degree `≤ totalDegree`, `K ≥ 1`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneM.Packet.TopEvalBound

open MvPolynomial KineticRiesz KineticRiesz.Impl.LaneH.Packet.TopCarrier

/-- Generic sup bound for a real polynomial: if all variables of `p` lie in `S` and `|γ v| ≤ K` on `S` with `K ≥ 1`, then
`|eval γ p| ≤ (∑ |coeff|) K^{totalDegree p}`. -/
theorem mvpoly_eval_bound {σ : Type*} (p : MvPolynomial σ ℝ) (S : Set σ) (hp : p ∈ supported ℝ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : σ → ℝ) (K : ℝ), 1 ≤ K → (∀ v ∈ S, |γ v| ≤ K) →
      |MvPolynomial.eval γ p| ≤ C * K ^ p.totalDegree := by
  classical
  refine ⟨∑ s ∈ p.support, |p.coeff s|, Finset.sum_nonneg fun s _ => abs_nonneg _, fun γ K hK hγ => ?_⟩
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [abs_mul, Finset.abs_prod]
  have hK0 : 0 ≤ K := by linarith
  have hprod : ∏ i ∈ s.support, |γ i ^ s i| ≤ ∏ i ∈ s.support, K ^ s i := by
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => ?_
    rw [abs_pow]
    have hiS : i ∈ S := (mem_supported.1 hp) ((mem_vars_iff_mem_support i).2 ⟨s, hs, hi⟩)
    exact pow_le_pow_left₀ (abs_nonneg _) (hγ i hiS) _
  have hdeg : ∏ i ∈ s.support, K ^ s i ≤ K ^ p.totalDegree := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hK (MvPolynomial.le_totalDegree hs)
  exact mul_le_mul_of_nonneg_left (hprod.trans hdeg) (abs_nonneg _)


/-- (T5, S-F2) Sup bound: a carrier polynomial supported on `S` is bounded by `C K^deg` when all generators in `S` are `≤ K` (`K ≥ 1`); `C` depends only on `p`. -/
theorem eval_bound (d : ℕ) :
    ∀ (p : TPoly d) (S : Set (TVar d)), p ∈ supported ℝ S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : TVar d → ℝ) (K : ℝ), 1 ≤ K → (∀ v ∈ S, |γ v| ≤ K) →
        |MvPolynomial.eval γ p| ≤ C * K ^ p.totalDegree :=
  fun p S hp => mvpoly_eval_bound p S hp

end KineticRiesz.Impl.LaneM.Packet.TopEvalBound
