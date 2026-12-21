module

public import KineticRiesz.Impl.LaneO.Packet.TopCarrier
public import KineticRiesz.Impl.LaneM.Packet.TopWeight
public import KineticRiesz.Impl.LaneM.Packet.TopAffineGen

/-!
# lem:packet S-F2, T4: the forced top-order decomposition (`affine_top_structure`)

Author M (Lane M). Accepted statement text: `Workers/H/probes/SF0_Carrier_v4.lean` lines 153-165 (`AffineTopStmt`, hash 2ff92e224db7cb97), accepted by X
(REVIEW_SF0.md; `3 ≤ m` is necessary and sufficient). Source l.7428-7454. Rule C3: no `def …Stmt : Prop` here, the theorem carries the expanded body.
The carrier is `KineticRiesz.Impl.LaneO.Packet.TopCarrier` (O, not copied).

Proof route (recorded as a route deviation: the obvious route inducts on `il` through `Dop`/Leibniz; this one does not): by `TopWeight.weight_lemma` and `gdeg_lemma`
the polynomial `P = D_{i_1}⋯D_{i_k} H_0` is homogeneous of weight `k ≤ m` and of `G`-degree 1. Every top generator `topVar a σ` has weight `≥ m - 1 ≥ 2`, so a monomial of weight
`k ≤ m` contains at most one top generator, at most once (`m ≥ 3`). The pieces are `A a σ = extr (topVar a σ) P`, `A' a σ = extr (topVar a σ) P` for the orders `m`, `m + 1`
and `R = rest tv P` (`TopAffineGen`); the weights/supports follow from `weight s = weight (s - single t 1) + twt t`. The statement and its hypotheses are not changed.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneM.Packet.TopAffine

open MvPolynomial KineticRiesz KineticRiesz.Impl.LaneH.Packet.TopCarrier
  KineticRiesz.Impl.LaneM.Packet.TopAffineGen KineticRiesz.Impl.LaneM.Packet.TopWeight

/-- Index of all top generators (orders `m` and `m + 1`). -/
abbrev TopIdx (d m : ℕ) := (Fin d × (Fin m → Fin d)) ⊕ (Fin d × (Fin (m + 1) → Fin d))

/-- The top generator with a given index. -/
@[expose] def topIdxVar {d : ℕ} (m : ℕ) (hm : 2 ≤ m) : TopIdx d m → TVar d
  | .inl x => topVar hm x.1 x.2
  | .inr x => topVar (by omega) x.1 x.2

theorem twt_topVar {d n : ℕ} (h : 2 ≤ n) (a : Fin d) (σ : Fin n → Fin d) :
    twt (topVar h a σ) = n - 1 := by
  simp [twt, topVar]

theorem tgdeg_topVar {d n : ℕ} (h : 2 ≤ n) (a : Fin d) (σ : Fin n → Fin d) :
    tgdeg (topVar h a σ) = 0 := by
  simp [tgdeg, topVar]

theorem topVar_eq_iff {d n n' : ℕ} (h : 2 ≤ n) (h' : 2 ≤ n') (a a' : Fin d) (σ : Fin n → Fin d)
    (σ' : Fin n' → Fin d) (he : topVar h a σ = topVar h' a' σ') : a = a' ∧ List.ofFn σ = List.ofFn σ' := by
  simpa [topVar] using he

theorem topIdxVar_injective {d : ℕ} (m : ℕ) (hm : 2 ≤ m) : Function.Injective (topIdxVar (d := d) m hm) := by
  rintro (⟨a, σ⟩ | ⟨a, σ⟩) (⟨a', σ'⟩ | ⟨a', σ'⟩) he
  · obtain ⟨rfl, hL⟩ := topVar_eq_iff hm hm a a' σ σ' he
    rw [List.ofFn_injective hL]
  · obtain ⟨-, hL⟩ := topVar_eq_iff hm (by omega) a a' σ σ' he
    have := congrArg List.length hL
    simp at this
  · obtain ⟨-, hL⟩ := topVar_eq_iff (by omega) hm a a' σ σ' he
    have := congrArg List.length hL
    simp at this
  · obtain ⟨rfl, hL⟩ := topVar_eq_iff (by omega) (by omega) a a' σ σ' he
    rw [List.ofFn_injective hL]

theorem twt_topIdxVar {d : ℕ} (m : ℕ) (hm : 2 ≤ m) (i : TopIdx d m) : m - 1 ≤ twt (topIdxVar m hm i) := by
  rcases i with ⟨a, σ⟩ | ⟨a, σ⟩
  · simp [topIdxVar, twt_topVar]
  · simp [topIdxVar, twt_topVar]

theorem tgdeg_topIdxVar {d : ℕ} (m : ℕ) (hm : 2 ≤ m) (i : TopIdx d m) : tgdeg (topIdxVar m hm i) = 0 := by
  rcases i with ⟨a, σ⟩ | ⟨a, σ⟩
  · exact tgdeg_topVar hm a σ
  · exact tgdeg_topVar (by omega) a σ

theorem list_ofFn_get {d : ℕ} (L : List (Fin d)) (n : ℕ) (hn : L.length = n) :
    ∃ σ : Fin n → Fin d, List.ofFn σ = L :=
  ⟨fun j => L.get ⟨j, by have := j.2; omega⟩, List.ext_getElem (by simp [hn]) (by intro j h1 h2; simp)⟩

/-- Every top generator is `topIdxVar i` for some index `i`. -/
theorem exists_topIdx {d : ℕ} (m : ℕ) (hm : 2 ≤ m) (v : TVar d) (hv : IsTop m v) : ∃ i, topIdxVar m hm i = v := by
  cases v with
  | bv l i => exact absurd hv (by simp [KineticRiesz.Impl.LaneH.Packet.TopCarrier.IsTop])
  | dv => exact absurd hv (by simp [KineticRiesz.Impl.LaneH.Packet.TopCarrier.IsTop])
  | gv L => exact absurd hv (by simp [KineticRiesz.Impl.LaneH.Packet.TopCarrier.IsTop])
  | pv a L hL =>
    have hv' : L.length = m ∨ L.length = m + 1 := hv
    have key : ∀ (L' : List (Fin d)) (e : L' = L) (p : 2 ≤ L'.length), TVar.pv a L' p = TVar.pv a L hL := by
      rintro L' rfl p; rfl
    rcases hv' with h | h
    · obtain ⟨σ, hσ⟩ := list_ofFn_get L m h
      exact ⟨.inl (a, σ), key _ hσ _⟩
    · obtain ⟨σ, hσ⟩ := list_ofFn_get L (m + 1) h
      exact ⟨.inr (a, σ), key _ hσ _⟩

/-- The sum of the exponents of top generators in a monomial of weight `k ≤ m` is at most one, and it is attained at most once. -/
theorem top_dichotomy {d : ℕ} (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k ≤ m) (s : TVar d →₀ ℕ)
    (hs : Finsupp.weight (twt (d := d)) s = k) :
    (∀ i, s (topIdxVar m (by omega) i) = 0) ∨
      ∃ i0, s (topIdxVar m (by omega) i0) = 1 ∧ ∀ i, i ≠ i0 → s (topIdxVar m (by omega) i) = 0 := by
  classical
  set tv := topIdxVar (d := d) m (by omega) with htv
  have hinj : Function.Injective tv := topIdxVar_injective m _
  have hle : ∑ i, s (tv i) * twt (tv i) ≤ k := by
    rw [← hs, Finsupp.weight_apply]
    have h1 : ∑ i, s (tv i) * twt (tv i) = ∑ v ∈ Finset.univ.image tv, s v * twt v := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    have h2 : s.sum (fun v c => c • twt v) = ∑ v ∈ s.support ∪ Finset.univ.image tv, s v • twt v :=
      Finsupp.sum_of_support_subset s Finset.subset_union_left _ (fun _ _ => zero_smul _ _)
    rw [h1, h2]
    exact Finset.sum_le_sum_of_subset (f := fun v => s v • twt v) Finset.subset_union_right
  have hN : (∑ i, s (tv i)) * (m - 1) ≤ k := by
    rw [Finset.sum_mul]
    exact le_trans (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (twt_topIdxVar m (by omega) i)) hle
  have hN1 : ∑ i, s (tv i) ≤ 1 := by
    by_contra hcon
    have h2 : 2 ≤ ∑ i, s (tv i) := by omega
    have := Nat.mul_le_mul_right (m - 1) h2
    omega
  by_cases hall : ∀ i, s (tv i) = 0
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => s (tv i)) (Finset.mem_univ i0)
    have h1 : s (tv i0) = 1 := by omega
    refine Or.inr ⟨i0, h1, fun i hi => ?_⟩
    have hz : ∑ j ∈ Finset.univ.erase i0, s (tv j) = 0 := by omega
    exact (Finset.sum_eq_zero_iff.1 hz) i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

/-- The decomposition for an arbitrary carrier polynomial of weight `k ≤ m` and `G`-degree `1`. -/
theorem affine_top_of_homog {d : ℕ} (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k ≤ m) (P : TPoly d)
    (hw : IsWeightedHomogeneous (twt (d := d)) P k) (hg : IsWeightedHomogeneous (tgdeg (d := d)) P 1) :
    ∃ (A : Fin d → (Fin m → Fin d) → TPoly d) (A' : Fin d → (Fin (m + 1) → Fin d) → TPoly d) (R : TPoly d),
      P = (∑ a : Fin d, ∑ σ : Fin m → Fin d, A a σ * X (topVar (by omega) a σ))
          + (∑ a : Fin d, ∑ σ : Fin (m + 1) → Fin d, A' a σ * X (topVar (by omega) a σ)) + R ∧
      (∀ a σ, A a σ ∈ supported ℝ {v : TVar d | twt v ≤ 1}) ∧
      (∀ a σ, A' a σ ∈ supported ℝ {v : TVar d | twt v = 0}) ∧
      R ∈ supported ℝ {v : TVar d | twt v ≤ k ∧ ¬ IsTop m v} ∧
      (∀ a σ, IsWeightedHomogeneous (tgdeg (d := d)) (A a σ) 1) ∧
      (∀ a σ, IsWeightedHomogeneous (tgdeg (d := d)) (A' a σ) 1) ∧
      IsWeightedHomogeneous (tgdeg (d := d)) R 1 ∧
      (k + 1 < m → ∀ a σ, A a σ = 0) ∧ (k < m → ∀ a σ, A' a σ = 0) := by
  have hm2 : 2 ≤ m := by omega
  set tv := topIdxVar (d := d) m hm2 with htv
  have hdich : ∀ s ∈ P.support, (∀ i, s (tv i) = 0) ∨ ∃ i0, s (tv i0) = 1 ∧ ∀ i, i ≠ i0 → s (tv i) = 0 :=
    fun s hs => top_dichotomy m hm k hk s (hw (MvPolynomial.mem_support_iff.1 hs))
  have hdec := decomp tv P hdich
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hdec
  -- weights of a monomial of `P`
  have hwt : ∀ s ∈ P.support, Finsupp.weight (twt (d := d)) s = k := fun s hs => hw (MvPolynomial.mem_support_iff.1 hs)
  refine ⟨fun a σ => extr (topVar hm2 a σ) P, fun a σ => extr (topVar (by omega) a σ) P, rest tv P,
    hdec.trans (add_comm _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a σ
    refine extr_supported _ _ fun s hs hst v hv => ?_
    have h1 := weight_split (twt (d := d)) hst
    have h2 := weight_ge_of_mem (twt (d := d)) hv
    have h3 := hwt s hs
    have h4 := twt_topVar hm2 a σ
    show twt v ≤ 1
    omega
  · intro a σ
    refine extr_supported _ _ fun s hs hst v hv => ?_
    have h1 := weight_split (twt (d := d)) hst
    have h2 := weight_ge_of_mem (twt (d := d)) hv
    have h3 := hwt s hs
    have h4 := twt_topVar (show 2 ≤ m + 1 by omega) a σ
    show twt v = 0
    omega
  · refine rest_supported _ tv fun s hs h0 v hv => ?_
    refine ⟨?_, fun htop => ?_⟩
    · have := weight_ge_of_mem (twt (d := d)) hv
      have := hwt s hs
      omega
    · obtain ⟨i, hi⟩ := exists_topIdx m hm2 v htop
      have := h0 i
      rw [htv, hi] at this
      exact (Finsupp.mem_support_iff.1 hv) this
  · intro a σ
    have := extr_homog (tgdeg (d := d)) (topVar hm2 a σ) hg
    rwa [tgdeg_topVar, Nat.sub_zero] at this
  · intro a σ
    have := extr_homog (tgdeg (d := d)) (topVar (show 2 ≤ m + 1 by omega) a σ) hg
    rwa [tgdeg_topVar, Nat.sub_zero] at this
  · exact rest_homog _ tv hg
  · intro hlt a σ
    exact extr_eq_zero (twt (d := d)) _ hw (by rw [twt_topVar]; omega)
  · intro hlt a σ
    exact extr_eq_zero (twt (d := d)) _ hw (by rw [twt_topVar]; omega)

/-- (T4, S-F2) The top-order decomposition of `D_{i_1}⋯D_{i_k} H_0`, `k ≤ m`, `m ≥ 3`: statement exactly as accepted (`AffineTopStmt`). -/
theorem affine_top_structure (d m : ℕ) (hm : 3 ≤ m) (il : List (Fin d)) :
    il.length ≤ m →
    ∃ (A : Fin d → (Fin m → Fin d) → TPoly d) (A' : Fin d → (Fin (m + 1) → Fin d) → TPoly d) (R : TPoly d),
      DopList il H0pol =
          (∑ a : Fin d, ∑ σ : Fin m → Fin d, A a σ * X (topVar (by omega) a σ))
        + (∑ a : Fin d, ∑ σ : Fin (m + 1) → Fin d, A' a σ * X (topVar (by omega) a σ)) + R ∧
      (∀ a σ, A a σ ∈ supported ℝ {v : TVar d | twt v ≤ 1}) ∧
      (∀ a σ, A' a σ ∈ supported ℝ {v : TVar d | twt v = 0}) ∧
      R ∈ supported ℝ {v : TVar d | twt v ≤ il.length ∧ ¬ IsTop m v} ∧
      (∀ a σ, IsWeightedHomogeneous (tgdeg (d := d)) (A a σ) 1) ∧
      (∀ a σ, IsWeightedHomogeneous (tgdeg (d := d)) (A' a σ) 1) ∧
      IsWeightedHomogeneous (tgdeg (d := d)) R 1 ∧
      (il.length + 1 < m → ∀ a σ, A a σ = 0) ∧ (il.length < m → ∀ a σ, A' a σ = 0) :=
  fun hl => affine_top_of_homog m hm il.length hl _ (weight_lemma d il) (gdeg_lemma d il)

end KineticRiesz.Impl.LaneM.Packet.TopAffine
