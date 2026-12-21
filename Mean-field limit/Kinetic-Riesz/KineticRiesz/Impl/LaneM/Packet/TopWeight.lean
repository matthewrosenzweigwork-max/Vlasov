module

public import KineticRiesz.Impl.LaneO.Packet.TopCarrier
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# lem:packet S-F2, T3 and T3': weight lemma and `G`-degree lemma

The proofs are MOVED VERBATIM from lane H's accepted probe `Workers/H/probes/SF0_Carrier_v4.lean` (sha256 f6601dac88dc08226d9260da60e6c517be9f30177b26aecc99161f4fa85af1c7,
lines 196-310; own-bytes gate rc=0, re-gated by X, REVIEW_SF0.md): `derivation_weighted`, `Dgen_wt`, `Dgen_gdeg`, `Dop_weighted` are unchanged; `weight_stmt` / `gdeg_stmt`
are re-stated as `weight_lemma` / `gdeg_lemma` with expanded bodies (rule C3, no `def …Stmt : Prop`). Accepted statement texts: v4 lines 142-143 (T3, hash ab2d1e6221189638)
and 146-147 (T3', hash 24714ea96d671a43). The carrier is `KineticRiesz.Impl.LaneO.Packet.TopCarrier` (O, not copied). Source l.7428-7454 (`q + Σ(i_l - 1) = k`, one factor `D_w^q G`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneM.Packet.TopWeight

open MvPolynomial KineticRiesz KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneH.Packet.TopCarrier

variable {d : ℕ}

/-- A derivation `mkDerivation f` with `f v` homogeneous of weight `w v + c` raises weighted degrees by `c`. -/
theorem derivation_weighted {σ : Type} (w : σ → ℕ) (f : σ → MvPolynomial σ ℝ) (c : ℕ)
    (hf : ∀ v, IsWeightedHomogeneous w (f v) (w v + c)) {n : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsWeightedHomogeneous w p n) :
    IsWeightedHomogeneous w (MvPolynomial.mkDerivation ℝ f p) (n + c) := by
  refine IsWeightedHomogeneous.induction_on
    (motive := fun p _ => IsWeightedHomogeneous w (MvPolynomial.mkDerivation ℝ f p) (n + c))
    ?_ (fun p q hp hq ihp ihq => ?_) (fun s r hr => ?_) hp
  · simpa using isWeightedHomogeneous_zero ℝ w (n + c)
  · rw [map_add]
    exact ihp.add ihq
  · rw [MvPolynomial.mkDerivation_monomial]
    have key : IsWeightedHomogeneous w
        (s.sum fun i k => monomial (s - Finsupp.single i 1) (k : ℝ) • f i) (n + c) := by
      unfold Finsupp.sum
      refine IsWeightedHomogeneous.sum _ _ _ (fun i hi => ?_)
      beta_reduce
      rw [smul_eq_mul]
      have hle : Finsupp.single i 1 ≤ s := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
      have hw : Finsupp.weight w (s - Finsupp.single i 1) + w i = n := by
        have h := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le hle)
        rw [map_add, hr] at h
        simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h
      have h1 := (isWeightedHomogeneous_monomial w (s - Finsupp.single i 1) ((s i : ℕ) : ℝ) rfl).mul
        (hf i)
      have h2 : Finsupp.weight w (s - Finsupp.single i 1) + (w i + c) = n + c := by omega
      rwa [h2] at h1
    have hmem := (weightedHomogeneousSubmodule ℝ w (n + c)).smul_mem r
      ((mem_weightedHomogeneousSubmodule ℝ w (n + c) _).2 key)
    exact (mem_weightedHomogeneousSubmodule ℝ w (n + c) _).1 hmem

theorem Dgen_wt (l : Fin d) (v : TVar d) :
    IsWeightedHomogeneous (twt (d := d)) (Dgen l v) (twt v + 1) := by
  cases v with
  | bv a b =>
    unfold Dgen
    refine IsWeightedHomogeneous.neg (IsWeightedHomogeneous.sum _ _ _ fun c _ =>
      IsWeightedHomogeneous.sum _ _ _ fun e _ => ?_)
    have h := ((isWeightedHomogeneous_X ℝ (twt (d := d)) (TVar.bv a c)).mul
      (isWeightedHomogeneous_X ℝ (twt (d := d)) (TVar.pv c [l, e] (by simp)))).mul
      (isWeightedHomogeneous_X ℝ (twt (d := d)) (TVar.bv e b))
    simpa [twt] using h
  | dv =>
    unfold Dgen
    refine IsWeightedHomogeneous.neg ((isWeightedHomogeneous_X ℝ (twt (d := d)) TVar.dv).mul
      (IsWeightedHomogeneous.sum _ _ _ fun e _ => IsWeightedHomogeneous.sum _ _ _ fun c _ => ?_))
    have h := (isWeightedHomogeneous_X ℝ (twt (d := d)) (TVar.bv e c)).mul
      (isWeightedHomogeneous_X ℝ (twt (d := d)) (TVar.pv c [l, e] (by simp)))
    simpa [twt] using h
  | gv L =>
    unfold Dgen
    simpa [twt] using isWeightedHomogeneous_X ℝ (twt (d := d)) (TVar.gv (l :: L))
  | pv a L h =>
    unfold Dgen
    have h2 := isWeightedHomogeneous_X ℝ (twt (d := d)) (TVar.pv a (l :: L) (by simp; omega))
    simp only [twt, List.length_cons] at h2 ⊢
    convert h2 using 1
    omega

theorem Dgen_gdeg (l : Fin d) (v : TVar d) :
    IsWeightedHomogeneous (tgdeg (d := d)) (Dgen l v) (tgdeg v + 0) := by
  cases v with
  | bv a b =>
    unfold Dgen
    refine IsWeightedHomogeneous.neg (IsWeightedHomogeneous.sum _ _ _ fun c _ =>
      IsWeightedHomogeneous.sum _ _ _ fun e _ => ?_)
    have h := ((isWeightedHomogeneous_X ℝ (tgdeg (d := d)) (TVar.bv a c)).mul
      (isWeightedHomogeneous_X ℝ (tgdeg (d := d)) (TVar.pv c [l, e] (by simp)))).mul
      (isWeightedHomogeneous_X ℝ (tgdeg (d := d)) (TVar.bv e b))
    simpa [tgdeg] using h
  | dv =>
    unfold Dgen
    refine IsWeightedHomogeneous.neg ((isWeightedHomogeneous_X ℝ (tgdeg (d := d)) TVar.dv).mul
      (IsWeightedHomogeneous.sum _ _ _ fun e _ => IsWeightedHomogeneous.sum _ _ _ fun c _ => ?_))
    have h := (isWeightedHomogeneous_X ℝ (tgdeg (d := d)) (TVar.bv e c)).mul
      (isWeightedHomogeneous_X ℝ (tgdeg (d := d)) (TVar.pv c [l, e] (by simp)))
    simpa [tgdeg] using h
  | gv L =>
    unfold Dgen
    simpa [tgdeg] using isWeightedHomogeneous_X ℝ (tgdeg (d := d)) (TVar.gv (l :: L))
  | pv a L h =>
    unfold Dgen
    simpa [tgdeg] using
      isWeightedHomogeneous_X ℝ (tgdeg (d := d)) (TVar.pv a (l :: L) (by simp; omega))

theorem Dop_weighted {w : TVar d → ℕ} (hw : ∀ l i, w (TVar.bv l i) = 0) (c : ℕ)
    (hD : ∀ l : Fin d, ∀ {n : ℕ} {p : TPoly d}, IsWeightedHomogeneous w p n →
      IsWeightedHomogeneous w (Dpol l p) (n + c))
    (i : Fin d) {n : ℕ} {p : TPoly d} (hp : IsWeightedHomogeneous w p n) :
    IsWeightedHomogeneous w (Dop i p) (n + c) := by
  unfold Dop
  refine IsWeightedHomogeneous.sum _ _ _ fun l _ => ?_
  have h := (isWeightedHomogeneous_X ℝ w (TVar.bv l i)).mul (hD l hp)
  rwa [hw, zero_add] at h

/-- (T3, S-F2 part 1) Weight lemma: `k` applications of `D` to `H_0` are homogeneous of weight `k` (the source's `q + Σ(i_l - 1) = k`). -/
theorem weight_lemma (d : ℕ) :
    ∀ il : List (Fin d), IsWeightedHomogeneous (twt (d := d)) (DopList il H0pol) il.length := by
  intro il
  induction il with
  | nil =>
    have h := (isWeightedHomogeneous_X ℝ (twt (d := d)) (TVar.gv [])).mul
      (isWeightedHomogeneous_X ℝ (twt (d := d)) TVar.dv)
    simpa [DopList, H0pol, twt] using h
  | cons i L ih =>
    have := Dop_weighted (w := twt (d := d)) (fun _ _ => rfl) 1
      (fun l n p hp => derivation_weighted twt (Dgen l) 1 (Dgen_wt l) hp) i ih
    simpa [DopList] using this

/-- (T3', S-F2 part 2) Every term is linear in the `G`-generators (source: one factor `D_w^q G`; gives the `ξ`-support). -/
theorem gdeg_lemma (d : ℕ) :
    ∀ il : List (Fin d), IsWeightedHomogeneous (tgdeg (d := d)) (DopList il H0pol) 1 := by
  intro il
  induction il with
  | nil =>
    have h := (isWeightedHomogeneous_X ℝ (tgdeg (d := d)) (TVar.gv [])).mul
      (isWeightedHomogeneous_X ℝ (tgdeg (d := d)) TVar.dv)
    simpa [DopList, H0pol, tgdeg] using h
  | cons i L ih =>
    have := Dop_weighted (w := tgdeg (d := d)) (fun _ _ => rfl) 0
      (fun l n p hp => derivation_weighted tgdeg (Dgen l) 0 (Dgen_gdeg l) hp) i ih
    simpa [DopList] using this

end KineticRiesz.Impl.LaneM.Packet.TopWeight
