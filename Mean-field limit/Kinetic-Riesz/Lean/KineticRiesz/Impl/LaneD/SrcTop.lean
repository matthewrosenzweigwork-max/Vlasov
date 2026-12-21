module

public import KineticRiesz.Impl.LaneD.VarTop
public import KineticRiesz.Frozen.Shared.Phase

/-!
# lem:local, node L2 (§13 (c4c)): the costly source term for the kinetic field (lane D)

Source: proof of lem:local, l.9648-9660 (only the terms with `|η| = |β| = m`, which carry `∂^m F`, remain).

For the kinetic field `H_r(x, v) = (v, G_r(x))`, where `X_r = fst ∘ Z_r`:
`srcTop` writes the top-order source `(Sv r e) w` of VarTop as an exact sum over the Faà di Bruno partitions with
`n` blocks. Each summand is `inr(D^n(DG_r)(X_r z)[DX_r z ·] (fst(DZ_r z w)))`, which carries `D^{n+1}G_r`. The remainder
uses only `D^{i+1}(DH_r ∘ Z_r)` with `i < n - 1`, `D^{≤ n}(DZ_r)`, and the Faà di Bruno blocks with fewer than `n` parts
(`D^{≤ n-1}(DG_r)`).
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open KineticRiesz

namespace KineticRiesz.Impl.LaneD.SrcTop

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.FdBSplit KineticRiesz.Impl.LaneD.VarTop

/-- `D^n(c + L ∘ f) = L ∘ D^n f` for `n ≠ 0`. -/
theorem iteratedFDeriv_const_add_clm {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : G) (L : F →L[ℝ] G) {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {n : ℕ}
    (hn : n ≠ 0) (x : E) :
    iteratedFDeriv ℝ n (fun y => c + L (f y)) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) := by
  have h : (fun y => c + L (f y)) = (fun _ => c) + L ∘ f := rfl
  rw [h, iteratedFDeriv_add_apply contDiffAt_const
      ((L.contDiff.comp hf).contDiffAt.of_le (le_top_nat n)),
    iteratedFDeriv_const_of_ne hn, Pi.zero_apply, zero_add,
    L.iteratedFDeriv_comp_left hf.contDiffAt (le_top_nat n)]

/-- The operator norm of the composition map, as an abstract nonnegative constant. -/
theorem exists_norm_compL {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] :
    ∃ K : ℝ, 0 ≤ K ∧ K = ‖ContinuousLinearMap.compL ℝ B B B‖ :=
  ⟨_, ContinuousLinearMap.opNorm_nonneg _, rfl⟩

variable {d : ℕ}

/-- `N ↦ inr ∘ N ∘ fst`. -/
@[expose] noncomputable def kinJ (d : ℕ) : (Pos d →L[ℝ] Pos d) →L[ℝ] (Phase d →L[ℝ] Phase d) :=
  (ContinuousLinearMap.compL ℝ (Phase d) (Pos d) (Phase d)
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).comp
    ((ContinuousLinearMap.compL ℝ (Phase d) (Pos d) (Pos d)).flip
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))

/-- The free part `(x, v) ↦ (v, 0)` of the kinetic derivative. -/
@[expose] noncomputable def kinC0 (d : ℕ) : Phase d →L[ℝ] Phase d :=
  (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))

theorem kinJ_apply (N : Pos d →L[ℝ] Pos d) (h : Phase d) : kinJ d N h = ((0 : Pos d), N h.1) := rfl

theorem fderiv_kin {G : Pos d → Pos d} (hG : Differentiable ℝ G) (p : Phase d) :
    fderiv ℝ (fun p : Phase d => (p.2, G p.1)) p = kinC0 d + kinJ d (fderiv ℝ G p.1) := by
  have hd : HasFDerivAt (fun p : Phase d => (p.2, G p.1))
      ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).prod
        ((fderiv ℝ G p.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) p :=
    hasFDerivAt_snd.prodMk ((hG p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  rw [hd.fderiv]
  refine ContinuousLinearMap.ext fun h => ?_
  simp [kinC0, kinJ]

/-- The costly source term, exactly, plus a lower-order remainder. -/
theorem srcTop : ∃ K : ℝ, 0 ≤ K ∧ ∀ {H Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d},
    JC H → JC Z → (∀ r p, H r p = (p.2, G r p.1)) →
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G r)) →
    ∀ (k : ℕ) (z : Phase d) (r : ℝ) (e : Fin (k + 1) → Phase d) (w : Phase d),
    ‖(Sv H Z (k + 1) z r e) w -
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ((0 : Pos d), (c.compAlongOrderedFinpartition
            (iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1)
            (fun i => iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z)) e
              (fderiv ℝ (Z r) z w).1)‖ ≤
      (K *
          ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖) * (∏ j, ‖e j‖) * ‖w‖ := by
  obtain ⟨K, hK0, hKe⟩ := exists_norm_compL (B := Phase d)
  refine ⟨K, hK0, fun {H Z G} hH hZ hHG hG k z r e w => ?_⟩
  set X : Phase d → Pos d := fun y => (Z r y).1 with hX
  have hXs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X := contDiff_fst.comp (hZ.1 r)
  have hDG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (G r)) := (hG r).fderiv_right le_rfl
  -- the kinetic structure of `DH_r ∘ Z_r`
  have hHr : H r = fun p : Phase d => (p.2, G r p.1) := funext (hHG r)
  have hDH : (fun y => fderiv ℝ (H r) (Z r y)) =
      fun y => kinC0 d + kinJ d (fderiv ℝ (G r) (X y)) := by
    funext y
    rw [hHr, fderiv_kin ((hG r).differentiable (by simp))]
  have hDn : iteratedFDeriv ℝ (k + 1) (fun y => fderiv ℝ (H r) (Z r y)) z =
      (kinJ d).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 1) (fderiv ℝ (G r) ∘ X) z) := by
    rw [hDH]
    exact iteratedFDeriv_const_add_clm (kinC0 d) (kinJ d) (hDG.comp hXs) (Nat.succ_ne_zero k) z
  -- the two remainders
  set T1 := ((ContinuousLinearMap.compL ℝ (Phase d) (Phase d) (Phase d)).flip
    (fderiv ℝ (Z r) z)).compContinuousMultilinearMap
      (iteratedFDeriv ℝ (k + 1) (fun y => fderiv ℝ (H r) (Z r y)) z) with hT1
  have h1 := norm_Sv_sub_le hH hZ k z r
  rw [← hKe] at h1
  set Top := ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
    c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (X z))
      (fun i => iteratedFDeriv ℝ (c.partSize i) X z) with hTop
  have h2 := norm_iteratedFDeriv_comp_sub_top_le hDG hXs (k + 1) z
  set Mr := iteratedFDeriv ℝ (k + 1) (fderiv ℝ (G r) ∘ X) z - Top with hMr
  have hT1v : T1 e w = ((0 : Pos d), iteratedFDeriv ℝ (k + 1) (fderiv ℝ (G r) ∘ X) z e
      (fderiv ℝ (Z r) z w).1) := by
    simp only [hT1, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_comp, hDn]
    rfl
  have hsum : ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
      ((0 : Pos d), (c.compAlongOrderedFinpartition
        (iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1)
        (fun i => iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z)) e
          (fderiv ℝ (Z r) z w).1) = ((0 : Pos d), Top e (fderiv ℝ (Z r) z w).1) := by
    rw [hTop, sum_apply, sum_apply, Prod.ext_iff]
    simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_const_zero, true_and]
    rfl
  rw [hsum]
  have hsplit : (Sv H Z (k + 1) z r e) w - ((0 : Pos d), Top e (fderiv ℝ (Z r) z w).1) =
      ((Sv H Z (k + 1) z r - T1) e) w + ((0 : Pos d), Mr e (fderiv ℝ (Z r) z w).1) := by
    rw [sub_apply, sub_apply, hT1v, hMr,
      sub_apply, sub_apply]
    ext <;> simp
  rw [hsplit]
  have hE : 0 ≤ ∏ j, ‖e j‖ := Finset.prod_nonneg fun j _ => norm_nonneg _
  have hA : ‖((Sv H Z (k + 1) z r - T1) e) w‖ ≤ ‖Sv H Z (k + 1) z r - T1‖ * (∏ j, ‖e j‖) * ‖w‖ :=
    ((((Sv H Z (k + 1) z r - T1) e).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((Sv H Z (k + 1) z r - T1).le_opNorm e) (norm_nonneg _)))
  have hB : ‖((0 : Pos d), Mr e (fderiv ℝ (Z r) z w).1)‖ ≤
      ‖Mr‖ * (∏ j, ‖e j‖) * (‖fderiv ℝ (Z r) z‖ * ‖w‖) := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    calc ‖Mr e (fderiv ℝ (Z r) z w).1‖ ≤ ‖Mr e‖ * ‖(fderiv ℝ (Z r) z w).1‖ := (Mr e).le_opNorm _
      _ ≤ (‖Mr‖ * ∏ j, ‖e j‖) * (‖fderiv ℝ (Z r) z‖ * ‖w‖) :=
          mul_le_mul (Mr.le_opNorm e) ((norm_fst_le _).trans ((fderiv ℝ (Z r) z).le_opNorm w))
            (norm_nonneg _) (by positivity)
  calc ‖((Sv H Z (k + 1) z r - T1) e) w + ((0 : Pos d), Mr e (fderiv ℝ (Z r) z w).1)‖
      ≤ ‖Sv H Z (k + 1) z r - T1‖ * (∏ j, ‖e j‖) * ‖w‖ +
          ‖Mr‖ * (∏ j, ‖e j‖) * (‖fderiv ℝ (Z r) z‖ * ‖w‖) := (norm_add_le _ _).trans (add_le_add hA hB)
    _ = (‖Sv H Z (k + 1) z r - T1‖ + ‖Mr‖ * ‖fderiv ℝ (Z r) z‖) * (∏ j, ‖e j‖) * ‖w‖ := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE) (norm_nonneg _)
        exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

end KineticRiesz.Impl.LaneD.SrcTop
