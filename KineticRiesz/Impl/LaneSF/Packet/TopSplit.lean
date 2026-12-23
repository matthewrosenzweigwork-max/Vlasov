module

public import KineticRiesz.Impl.LaneD.FdBSplit
public import KineticRiesz.Impl.LaneD.JointCont
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! # lem:packet S-F4 (top_order_equation), part 2: the polarized Faà di Bruno split of the two top orders (lane SF)

Source: l.7455-7490.  For `k ∈ {m, m+1}` every term of Faà di Bruno
`D^k(g ∘ f)(x) = Σ_c c.compAlongOrderedFinpartition (D^{|c|} g (f x)) (D^{partSize} f x)` is of exactly one kind:
* a block of size `≥ m` (`|c| ≤ 2`, the other block of size one): the term is linear in `(D^m f, D^{m+1} f)`, with a
  coefficient made of `D^1 g, D^2 g` at `f x` and `D^1 f`: this is `Lc` (the `L_u P` of the source);
* `|c| ≥ m` (all blocks of size `≤ 2`): the term is `D^{|c|} g (f x)` contracted with `D^1 f, D^2 f`: this is `Ac`
  (the `A_{j,u} (D^j E_u)(Y_u)` of the source);
* otherwise (`|c| ≤ m-1`, all blocks of size `≤ m-1`): `Rc` (the remainder `R_u`).
Tensors in all directions, so polarization is built in.  `term_split` is the termwise identity, `fdb_split` the sum.
`finiteDimensional_cmm`: finite dimension of the tensor spaces.
`continuous_Rterm`: joint continuity of the remainder.
`norm_Rterm_le` bounds the remainder by lower orders only.  The coefficient maps are `C^∞` (`contDiff_Aterm`,
`contDiff_Lterm`) and `Lterm` is linear in the field tensors (`Lterm_smul`).
Reuse: `LaneD.FdBSplit.iteratedFDeriv_comp_eq_sum`, `sum_partSize` (staged, lane D).
Proof-internal helpers; no frozen statement. -/

set_option autoImplicit false

public section

open Set
open scoped ContDiff

namespace KineticRiesz.Impl.LaneSF.Packet

open KineticRiesz.Impl.LaneD.FdBSplit

/-- continuous multilinear maps between finite-dimensional spaces form a finite-dimensional space. -/
theorem finiteDimensional_cmm {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ E G) :=
  Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

attribute [local instance] finiteDimensional_cmm

section cast

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- identification of `E [×a]→L G` with `E [×b]→L G` when `a = b` (zero otherwise). -/
noncomputable def castM (a b : ℕ) : (E [×a]→L[ℝ] G) →L[ℝ] (E [×b]→L[ℝ] G) :=
  if h : a = b then by subst h; exact ContinuousLinearMap.id ℝ _ else 0

theorem castM_self (a : ℕ) (x : E [×a]→L[ℝ] G) : castM a a x = x := by
  unfold castM
  rw [dif_pos rfl]
  rfl

/-- selector of the tensors of order one and two. -/
noncomputable def sel12 (n : ℕ) : (E [×1]→L[ℝ] G) × (E [×2]→L[ℝ] G) →L[ℝ] (E [×n]→L[ℝ] G) :=
  if n = 1 then castM 1 n ∘L ContinuousLinearMap.fst ℝ _ _ else castM 2 n ∘L ContinuousLinearMap.snd ℝ _ _

end cast

theorem castM_iteratedFDeriv {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : X → E) (x : X) {a b : ℕ} (h : a = b) :
    castM a b (iteratedFDeriv ℝ a f x) = iteratedFDeriv ℝ b f x := by
  subst h
  exact castM_self _ _

theorem sel12_iteratedFDeriv {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : X → E) (x : X) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    sel12 n (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) = iteratedFDeriv ℝ n f x := by
  unfold sel12
  split_ifs with h
  · simpa using castM_iteratedFDeriv f x h.symm
  · simpa using castM_iteratedFDeriv f x (show 2 = n by omega)

/-- `partSize i + (|c| - 1) ≤ n`. -/
theorem partSize_add_length_le {n : ℕ} (c : OrderedFinpartition n) (i : Fin c.length) :
    c.partSize i + (c.length - 1) ≤ n := by
  have hs := sum_partSize c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
  have h : (Finset.univ.erase i).card ≤ ∑ j ∈ Finset.univ.erase i, c.partSize j := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun j _ => Nat.succ_le_of_lt (c.partSize_pos j)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
  omega

/-- `partSize i + partSize j + (|c| - 2) ≤ n` for `i ≠ j`. -/
theorem partSize_add_partSize_le {n : ℕ} (c : OrderedFinpartition n) (i j : Fin c.length) (hij : i ≠ j) :
    c.partSize i + c.partSize j + (c.length - 2) ≤ n := by
  have hs := sum_partSize c
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj] at hs
  have h : ((Finset.univ.erase i).erase j).card ≤ ∑ k ∈ (Finset.univ.erase i).erase j, c.partSize k := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun k _ => Nat.succ_le_of_lt (c.partSize_pos k)
  rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at h
  omega

variable {D F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- the pair `P = (D^m f, D^{m+1} f)` and its selector. -/
noncomputable def topSel (m n : ℕ) : (D [×m]→L[ℝ] F) × (D [×(m + 1)]→L[ℝ] F) →L[ℝ] (D [×n]→L[ℝ] F) :=
  if n = m then castM m n ∘L ContinuousLinearMap.fst ℝ _ _ else castM (m + 1) n ∘L ContinuousLinearMap.snd ℝ _ _

theorem topSel_iteratedFDeriv (f : D → F) (x : D) {m n : ℕ} (h1 : m ≤ n) (h2 : n ≤ m + 1) :
    topSel m n (iteratedFDeriv ℝ m f x, iteratedFDeriv ℝ (m + 1) f x) = iteratedFDeriv ℝ n f x := by
  unfold topSel
  split_ifs with h
  · simpa using castM_iteratedFDeriv f x h.symm
  · simpa using castM_iteratedFDeriv f x (show m + 1 = n by omega)

/-- top-field part of the term of `c`: `T ↦ c.compAlong (T) (D^1 f, D^2 f blocks)` if `|c| = j`. -/
noncomputable def Ac {k : ℕ} (c : OrderedFinpartition k) (j : ℕ) (J : (D [×1]→L[ℝ] F) × (D [×2]→L[ℝ] F)) :
    (F [×j]→L[ℝ] G) →L[ℝ] (D [×k]→L[ℝ] G) :=
  if c.length = j then
    ContinuousMultilinearMap.apply ℝ _ _ (fun i => sel12 (c.partSize i) J) ∘L
      (c.compAlongOrderedFinpartitionL ℝ D F G ∘L castM j c.length)
  else 0

/-- top-position part of the term of `c`: linear in `P = (D^m f, D^{m+1} f)` if a block has size `≥ m`. -/
noncomputable def Lc (m : ℕ) {k : ℕ} (c : OrderedFinpartition k) (T : (F [×1]→L[ℝ] G) × (F [×2]→L[ℝ] G))
    (ℓ : D [×1]→L[ℝ] F) : (D [×m]→L[ℝ] F) × (D [×(m + 1)]→L[ℝ] F) →L[ℝ] (D [×k]→L[ℝ] G) :=
  if h : ∃ i, m ≤ c.partSize i then
    (c.compAlongOrderedFinpartitionL ℝ D F G (sel12 c.length T)).toContinuousLinearMap
      (fun i => castM 1 (c.partSize i) ℓ) h.choose ∘L topSel m (c.partSize h.choose)
  else 0

/-- remainder part of the term of `c`. -/
noncomputable def Rc (m : ℕ) {k : ℕ} (c : OrderedFinpartition k) (T : F [×c.length]→L[ℝ] G)
    (B : ∀ i, D [×c.partSize i]→L[ℝ] F) : D [×k]→L[ℝ] G :=
  if (∃ i, m ≤ c.partSize i) ∨ m ≤ c.length then 0 else c.compAlongOrderedFinpartition T B

noncomputable def Aterm (k j : ℕ) (J : (D [×1]→L[ℝ] F) × (D [×2]→L[ℝ] F)) :
    (F [×j]→L[ℝ] G) →L[ℝ] (D [×k]→L[ℝ] G) :=
  ∑ c : OrderedFinpartition k, Ac c j J

noncomputable def Lterm (m k : ℕ) (T : (F [×1]→L[ℝ] G) × (F [×2]→L[ℝ] G)) (ℓ : D [×1]→L[ℝ] F) :
    (D [×m]→L[ℝ] F) × (D [×(m + 1)]→L[ℝ] F) →L[ℝ] (D [×k]→L[ℝ] G) :=
  ∑ c : OrderedFinpartition k, Lc m c T ℓ

noncomputable def Rterm (m k : ℕ) (g : F → G) (f : D → F) (x : D) : D [×k]→L[ℝ] G :=
  ∑ c : OrderedFinpartition k, Rc m c (iteratedFDeriv ℝ c.length g (f x))
    (fun i => iteratedFDeriv ℝ (c.partSize i) f x)

/-- The termwise split (`3 ≤ m`, `k ≤ m + 1`). -/
theorem term_split {m k : ℕ} (hm : 3 ≤ m) (hk : k ≤ m + 1) (c : OrderedFinpartition k) (g : F → G) (f : D → F)
    (x : D) :
    c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
        (fun i => iteratedFDeriv ℝ (c.partSize i) f x) =
      Lc m c (iteratedFDeriv ℝ 1 g (f x), iteratedFDeriv ℝ 2 g (f x)) (iteratedFDeriv ℝ 1 f x)
          (iteratedFDeriv ℝ m f x, iteratedFDeriv ℝ (m + 1) f x) +
        Ac c m (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ m g (f x)) +
        Ac c (m + 1) (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ (m + 1) g (f x)) +
        Rc m c (iteratedFDeriv ℝ c.length g (f x)) (fun i => iteratedFDeriv ℝ (c.partSize i) f x) := by
  have hlen := c.length_le
  by_cases hY : ∃ i, m ≤ c.partSize i
  · -- a top block: `|c| ≤ 2`, the other blocks have size one
    have hi0 : m ≤ c.partSize hY.choose := hY.choose_spec
    have hl2 : c.length ≤ 2 := by have := partSize_add_length_le c hY.choose; omega
    have hl1 : 1 ≤ c.length := by have := hY.choose.2; omega
    have hother : ∀ j, j ≠ hY.choose → c.partSize j = 1 := by
      intro j hj
      have := partSize_add_partSize_le c hY.choose j (Ne.symm hj)
      have := c.partSize_pos j
      omega
    have hA1 : Ac (G := G) c m (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) = 0 := by
      unfold Ac; rw [if_neg (by omega)]
    have hA2 : Ac (G := G) c (m + 1) (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) = 0 := by
      unfold Ac; rw [if_neg (by omega)]
    have hR : Rc m c (iteratedFDeriv ℝ c.length g (f x)) (fun i => iteratedFDeriv ℝ (c.partSize i) f x) = 0 := by
      unfold Rc; rw [if_pos (Or.inl hY)]
    rw [hA1, hA2, hR, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, add_zero, add_zero,
      add_zero]
    unfold Lc
    rw [dif_pos hY, ContinuousLinearMap.comp_apply,
      topSel_iteratedFDeriv f x hi0 (by have := partSize_add_length_le c hY.choose; omega),
      ContinuousMultilinearMap.toContinuousLinearMap_apply,
      sel12_iteratedFDeriv g (f x) hl1 hl2]
    congr 1
    funext j
    by_cases hj : j = hY.choose
    · subst hj
      rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact (castM_iteratedFDeriv f x (hother j hj).symm).symm
  · have hL : Lc m c (iteratedFDeriv ℝ 1 g (f x), iteratedFDeriv ℝ 2 g (f x)) (iteratedFDeriv ℝ 1 f x) = 0 := by
      unfold Lc; rw [dif_neg hY]
    rw [hL, ContinuousLinearMap.zero_apply, zero_add]
    by_cases hE : m ≤ c.length
    · have hsz : ∀ i, 1 ≤ c.partSize i ∧ c.partSize i ≤ 2 := fun i => by
        have := partSize_add_length_le c i
        have := c.partSize_pos i
        omega
      have hR : Rc m c (iteratedFDeriv ℝ c.length g (f x)) (fun i => iteratedFDeriv ℝ (c.partSize i) f x) = 0 := by
        unfold Rc; rw [if_pos (Or.inr hE)]
      rw [hR, add_zero]
      have hB : (fun i => sel12 (c.partSize i) (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x)) =
          fun i => iteratedFDeriv ℝ (c.partSize i) f x :=
        funext fun i => sel12_iteratedFDeriv f x (hsz i).1 (hsz i).2
      rcases (show c.length = m ∨ c.length = m + 1 by omega) with h | h
      · have hA2 : Ac (G := G) c (m + 1) (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) = 0 := by
          unfold Ac; rw [if_neg (by omega)]
        rw [hA2, ContinuousLinearMap.zero_apply, add_zero]
        unfold Ac
        rw [if_pos h]
        simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, hB]
        rw [castM_iteratedFDeriv g (f x) h.symm]
        rfl
      · have hA1 : Ac (G := G) c m (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) = 0 := by
          unfold Ac; rw [if_neg (by omega)]
        rw [hA1, ContinuousLinearMap.zero_apply, zero_add]
        unfold Ac
        rw [if_pos h]
        simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, hB]
        rw [castM_iteratedFDeriv g (f x) h.symm]
        rfl
    · have hA1 : Ac (G := G) c m (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) = 0 := by
        unfold Ac; rw [if_neg (by omega)]
      have hA2 : Ac (G := G) c (m + 1) (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) = 0 := by
        unfold Ac; rw [if_neg (by omega)]
      rw [hA1, hA2, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, add_zero, zero_add]
      unfold Rc
      rw [if_neg (by tauto)]

/-- The split of `D^k (g ∘ f)` (`3 ≤ m`, `k ≤ m + 1`). -/
theorem fdb_split {m k : ℕ} (hm : 3 ≤ m) (hk : k ≤ m + 1) {g : F → G} {f : D → F}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (x : D) :
    iteratedFDeriv ℝ k (g ∘ f) x =
      Lterm m k (iteratedFDeriv ℝ 1 g (f x), iteratedFDeriv ℝ 2 g (f x)) (iteratedFDeriv ℝ 1 f x)
          (iteratedFDeriv ℝ m f x, iteratedFDeriv ℝ (m + 1) f x) +
        Aterm k m (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ m g (f x)) +
        Aterm k (m + 1) (iteratedFDeriv ℝ 1 f x, iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ (m + 1) g (f x)) +
        Rterm m k g f x := by
  rw [iteratedFDeriv_comp_eq_sum hg hf k x]
  simp only [Lterm, Aterm, Rterm, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => term_split hm hk c g f x

/-- The remainder involves only `D^{≤ m-1} g` and `D^{1..m-1} f`. -/
theorem norm_Rterm_le {m k : ℕ} (hk : k ≤ m + 1) (g : F → G) (f : D → F) (x : D) {B R : ℝ} (hR : 1 ≤ R)
    (hg : ∀ r ≤ m - 1, ‖iteratedFDeriv ℝ r g (f x)‖ ≤ B)
    (hf : ∀ r, 1 ≤ r → r ≤ m - 1 → ‖iteratedFDeriv ℝ r f x‖ ≤ R) :
    ‖Rterm m k g f x‖ ≤ Fintype.card (OrderedFinpartition k) * (B * R ^ (m + 1)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg 0 (Nat.zero_le _))
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  unfold Rterm
  refine (norm_sum_le _ _).trans ?_
  have hc : ∀ c : OrderedFinpartition k, ‖Rc m c (iteratedFDeriv ℝ c.length g (f x))
      (fun i => iteratedFDeriv ℝ (c.partSize i) f x)‖ ≤ B * R ^ (m + 1) := by
    intro c
    unfold Rc
    split_ifs with h
    · rw [norm_zero]; positivity
    · push_neg at h
      refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
      have hl : c.length ≤ m - 1 := by omega
      have hp : ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤ ∏ _i : Fin c.length, R :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
          hf _ (c.partSize_pos i) (by have := h.1 i; omega)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
      have hpow : R ^ c.length ≤ R ^ (m + 1) := pow_le_pow_right₀ hR (by have := c.length_le; omega)
      exact mul_le_mul (hg _ hl) (hp.trans hpow) (by positivity) hB
  refine (Finset.sum_le_sum fun c _ => hc c).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `Lterm` is linear in the field tensors. -/
theorem Lterm_smul (m k : ℕ) (t : ℝ) (T : (F [×1]→L[ℝ] G) × (F [×2]→L[ℝ] G)) (ℓ : D [×1]→L[ℝ] F) :
    Lterm m k (t • T) ℓ = t • Lterm m k T ℓ := by
  unfold Lterm
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold Lc
  split_ifs with h
  · have e : c.compAlongOrderedFinpartitionL ℝ D F G (sel12 c.length (t • T)) =
        t • c.compAlongOrderedFinpartitionL ℝ D F G (sel12 c.length T) := by
      rw [map_smul, map_smul]
    have e2 : ∀ (f : ContinuousMultilinearMap ℝ (fun i : Fin c.length => D [×c.partSize i]→L[ℝ] F)
        (D [×k]→L[ℝ] G)) (B : ∀ i : Fin c.length, D [×c.partSize i]→L[ℝ] F) (i : Fin c.length),
        (t • f).toContinuousLinearMap B i = t • f.toContinuousLinearMap B i := fun f B i => by
      ext y
      simp [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    rw [e, e2, ContinuousLinearMap.smul_comp]
  · rw [smul_zero]

/-- Joint continuity of the remainder in a parameter (for `JC` families). -/
theorem continuous_Rterm {X : Type} [TopologicalSpace X] {g : X → F → G} {f : X → D → F}
    (hg : KineticRiesz.Impl.LaneD.JointCont.JC g) (hf : KineticRiesz.Impl.LaneD.JointCont.JC f) (m k : ℕ) :
    Continuous (fun q : X × D => Rterm m k (g q.1) (f q.1) q.2) := by
  unfold Rterm
  refine continuous_finsetSum _ fun c _ => ?_
  unfold Rc
  by_cases h : (∃ i, m ≤ c.partSize i) ∨ m ≤ c.length
  · simp only [h, if_true]
    exact continuous_const
  · simp only [h, if_false]
    have hA : Continuous (fun q : X × D => c.compAlongOrderedFinpartitionL ℝ D F G
        (iteratedFDeriv ℝ c.length (g q.1) (f q.1 q.2))) :=
      (c.compAlongOrderedFinpartitionL ℝ D F G).continuous.comp
        ((hg.2 c.length).comp (continuous_fst.prodMk hf.continuous))
    have hB : Continuous (fun q : X × D => fun i => iteratedFDeriv ℝ (c.partSize i) (f q.1) q.2) :=
      continuous_pi fun i => hf.2 (c.partSize i)
    exact continuous_eval.comp (hA.prodMk hB)

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ D] in
theorem contDiff_Aterm (k j : ℕ) : ContDiff ℝ ∞ (Aterm (D := D) (F := F) (G := G) k j) := by
  rw [contDiff_clm_apply_iff]
  intro T
  simp only [Aterm, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  refine ContDiff.sum fun c _ => ?_
  unfold Ac
  split_ifs
  · simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    exact (ContinuousMultilinearMap.contDiff _).comp
      (contDiff_pi.2 fun i => ContinuousLinearMap.contDiff (𝕜 := ℝ) (sel12 (E := D) (G := F) (c.partSize i)))
  · simp only [ContinuousLinearMap.zero_apply]
    exact contDiff_const

omit [FiniteDimensional ℝ G] in
theorem contDiff_Lterm (m k : ℕ) :
    ContDiff ℝ ∞ (fun q : ((F [×1]→L[ℝ] G) × (F [×2]→L[ℝ] G)) × (D [×1]→L[ℝ] F) =>
      Lterm (D := D) m k q.1 q.2) := by
  rw [contDiff_clm_apply_iff]
  intro P
  simp only [Lterm, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  refine ContDiff.sum fun c _ => ?_
  unfold Lc
  split_ifs with h
  · simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply]
    have hfam : ContDiff ℝ ∞ (fun ℓ : D [×1]→L[ℝ] F => Function.update (fun i => castM 1 (c.partSize i) ℓ)
        h.choose (topSel m (c.partSize h.choose) P)) := by
      refine contDiff_pi.2 fun j => ?_
      by_cases hj : j = h.choose
      · subst hj
        simp only [Function.update_self]
        exact contDiff_const
      · simp only [Function.update_of_ne hj]
        exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (castM (E := D) (G := F) 1 (c.partSize j))
    have e : ∀ q : ((F [×1]→L[ℝ] G) × (F [×2]→L[ℝ] G)) × (D [×1]→L[ℝ] F),
        (c.compAlongOrderedFinpartitionL ℝ D F G (sel12 c.length q.1))
          (Function.update (fun i => castM 1 (c.partSize i) q.2) h.choose (topSel m (c.partSize h.choose) P)) =
        ((c.compAlongOrderedFinpartitionL ℝ D F G ∘L sel12 c.length).flipMultilinear
          (Function.update (fun i => castM 1 (c.partSize i) q.2) h.choose
            (topSel m (c.partSize h.choose) P))) q.1 := fun q => rfl
    simp only [e]
    exact ((ContinuousMultilinearMap.contDiff _).comp (hfam.comp contDiff_snd)).clm_apply contDiff_fst
  · simp only [ContinuousLinearMap.zero_apply]
    exact contDiff_const

end KineticRiesz.Impl.LaneSF.Packet

end
