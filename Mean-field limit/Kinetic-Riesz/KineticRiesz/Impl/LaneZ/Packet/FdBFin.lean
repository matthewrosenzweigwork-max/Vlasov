module

public import KineticRiesz.Impl.LaneD.FdBTop
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# lem:packet S-D2 (`ysmall_Ck`), file 1: Faà di Bruno affine in the top order at finite smoothness (lane Z, Sonnet 5.5)

Source: l.7355-7372 (the bound `|R_{k,v}| ≤ C_k Σ_{j=2}^k |D^j E_v(Y_v)| Σ Π |D^{i_l} Y_v|`, `b_k ≤ C_k λ M/(s-δ) (1+b_k)`).
Plan: Workers/H/notes/P12_P16_SPLIT.txt, S-D2 (sha e18352a0).

The staged `LaneD.FdBTop.norm_iteratedFDeriv_comp_le_top` needs `C^∞` outer and inner maps. S-D2 only has `CkB (m-1)` for `E_v`
(Section 0), so this file proves the same affine bound for `C^n` maps, reusing the combinatorial lemmas of `FdBSplit` / `FdBTop`
(`sum_partSize`, `partSize_lt_of_two_le`, `prod_eq_of_length_one`):

* `iteratedFDeriv_comp_eq_sum_fin`: Faà di Bruno as a sum over ordered finpartitions for `C^n` maps;
* `norm_iteratedFDeriv_comp_le_top_fin`: if `‖D^j g (f x)‖ ≤ C` for `j ≤ n`, `‖D^l f x‖ ≤ D^l` for `1 ≤ l < n`
  and `‖D^n f x‖ ≤ D^n + h'`, then `‖D^n (g ∘ f) x‖ ≤ #OFP(n) · (C D^n + C h')` (affine in the top excess `h'`);
* `JCn n g`: smooth-to-order-`n` slices with jointly continuous state derivatives of order `≤ n` (the finite-order analogue of
  `LaneD.JointCont.JC`), with `JCn.continuous` and `JCn.comp` (Faà di Bruno with a parameter).

No frozen statement; helper definitions only for internal use.
-/

set_option autoImplicit false

public section

open Function Set

namespace KineticRiesz.Impl.LaneZ.Packet

open KineticRiesz.Impl.LaneD.FdBSplit KineticRiesz.Impl.LaneD.FdBTop

variable {X : Type*} [TopologicalSpace X]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Faà di Bruno as a finite sum over ordered finpartitions, for `C^n` maps. -/
theorem iteratedFDeriv_comp_eq_sum_fin {g : F → G} {f : E → F} {n : ℕ}
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) (hf : ContDiff ℝ (n : WithTop ℕ∞) f) (x : E) :
    iteratedFDeriv ℝ n (g ∘ f) x = ∑ c : OrderedFinpartition n,
      c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
        (fun i => iteratedFDeriv ℝ (c.partSize i) f x) := by
  rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt le_rfl]
  rfl

/-- **Faà di Bruno, affine in the top order, finite smoothness.** -/
theorem norm_iteratedFDeriv_comp_le_top_fin {g : F → G} {f : E → F} {n : ℕ}
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) (hf : ContDiff ℝ (n : WithTop ℕ∞) f) (hn : 1 ≤ n) (x : E)
    {C D h' : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hh' : 0 ≤ h')
    (hgl : ∀ j, j ≤ n → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hfl : ∀ l, 1 ≤ l → l < n → ‖iteratedFDeriv ℝ l f x‖ ≤ D ^ l)
    (hfn : ‖iteratedFDeriv ℝ n f x‖ ≤ D ^ n + h') :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      (Fintype.card (OrderedFinpartition n) : ℝ) * (C * D ^ n + C * h') := by
  rw [iteratedFDeriv_comp_eq_sum_fin hg hf x]
  have hDn : 0 ≤ D ^ n := pow_nonneg hD n
  have hterm : ∀ c : OrderedFinpartition n,
      ‖c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
        (fun i => iteratedFDeriv ℝ (c.partSize i) f x)‖ ≤ C * D ^ n + C * h' := by
    intro c
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    have hgle : c.length ≤ n := by
      have := sum_partSize c
      calc c.length = ∑ _i : Fin c.length, 1 := by simp
        _ ≤ ∑ i, c.partSize i := Finset.sum_le_sum fun i _ => c.partSize_pos i
        _ = n := this
    have hg1 : ‖iteratedFDeriv ℝ c.length g (f x)‖ ≤ C := hgl _ hgle
    rcases Nat.lt_or_ge c.length 2 with hl | hl
    · -- one block (zero blocks is impossible since `n ≥ 1`)
      have hl1 : c.length = 1 := by
        rcases Nat.lt_or_ge c.length 1 with h0 | h0
        · have hs := sum_partSize c
          have : c.length = 0 := by omega
          have hz : ∑ i, c.partSize i = 0 := by
            rw [Finset.univ_eq_empty_iff.2 (by rw [this]; exact Fin.isEmpty')]; rfl
          omega
        · omega
      have hp := prod_eq_of_length_one c hl1 (fun l => ‖iteratedFDeriv ℝ l f x‖)
      rw [hp]
      calc ‖iteratedFDeriv ℝ c.length g (f x)‖ * ‖iteratedFDeriv ℝ n f x‖ ≤ C * (D ^ n + h') :=
            mul_le_mul hg1 hfn (norm_nonneg _) hC
        _ = C * D ^ n + C * h' := by ring
    · -- at least two blocks: every block is below the top order
      have hprod : ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤ D ^ n := by
        calc ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤ ∏ i, D ^ (c.partSize i) :=
              Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
                hfl _ (c.partSize_pos i) (partSize_lt_of_two_le c hl i)
          _ = D ^ n := by rw [Finset.prod_pow_eq_pow_sum, sum_partSize]
      calc ‖iteratedFDeriv ℝ c.length g (f x)‖ * ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤
            C * D ^ n := mul_le_mul hg1 hprod (Finset.prod_nonneg fun i _ => norm_nonneg _) hC
        _ ≤ C * D ^ n + C * h' := by nlinarith [mul_nonneg hC hh']
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ => hterm c).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Slices are `C^n` and the state derivatives of order `≤ n` are jointly continuous in `(parameter, state)`:
the finite-order analogue of `LaneD.JointCont.JC`. -/
@[expose] def JCn (n : ℕ) (g : X → E → F) : Prop :=
  (∀ x, ContDiff ℝ (n : WithTop ℕ∞) (g x)) ∧
    ∀ j : ℕ, j ≤ n → Continuous (fun p : X × E => iteratedFDeriv ℝ j (g p.1) p.2)

theorem JCn.continuous {n : ℕ} {g : X → E → F} (h : JCn n g) :
    Continuous (fun p : X × E => g p.1 p.2) :=
  ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp (h.2 0 (Nat.zero_le n))).congr
    fun p => by simp [iteratedFDeriv_zero_eq_comp]

/-- Faà di Bruno with a parameter, finite order. -/
theorem JCn.comp {n : ℕ} {g : X → F → G} {f : X → E → F} (hg : JCn n g) (hf : JCn n f) :
    JCn n (fun x => g x ∘ f x) := by
  refine ⟨fun x => (hg.1 x).comp (hf.1 x), fun j hj => ?_⟩
  have hjn : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hj
  have e : ∀ p : X × E, iteratedFDeriv ℝ j (g p.1 ∘ f p.1) p.2 =
      ∑ c : OrderedFinpartition j, c.compAlongOrderedFinpartitionL ℝ E F G
        (iteratedFDeriv ℝ c.length (g p.1) (f p.1 p.2))
        (fun m => iteratedFDeriv ℝ (c.partSize m) (f p.1) p.2) := by
    intro p
    rw [iteratedFDeriv_comp (hg.1 p.1).contDiffAt (hf.1 p.1).contDiffAt hjn]
    rfl
  have hfc := hf.continuous
  refine (continuous_finsetSum _ fun c _ => ?_).congr fun p => (e p).symm
  have hlen : c.length ≤ n := by
    have := c.length_le
    omega
  have hsz : ∀ m : Fin c.length, c.partSize m ≤ n := fun m => by
    have h1 := sum_partSize c
    have h2 : c.partSize m ≤ ∑ i, c.partSize i :=
      Finset.single_le_sum (f := fun i => c.partSize i) (fun i _ => Nat.zero_le _) (Finset.mem_univ m)
    omega
  have hA : Continuous (fun p : X × E => c.compAlongOrderedFinpartitionL ℝ E F G
      (iteratedFDeriv ℝ c.length (g p.1) (f p.1 p.2))) :=
    (c.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp
      ((hg.2 c.length hlen).comp (continuous_fst.prodMk hfc))
  have hB : Continuous (fun p : X × E => fun m => iteratedFDeriv ℝ (c.partSize m) (f p.1) p.2) :=
    continuous_pi fun m => hf.2 (c.partSize m) (hsz m)
  exact continuous_eval.comp (hA.prodMk hB)

end KineticRiesz.Impl.LaneZ.Packet
