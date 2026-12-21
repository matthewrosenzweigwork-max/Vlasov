module

public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.LaneN.Packet.Section0c
public import KineticRiesz.Impl.LaneP.YSmallSupport
public import KineticRiesz.Impl.LaneSF.Packet.TopBounds
public import KineticRiesz.Impl.LaneSF.Packet.TopSplit
public import KineticRiesz.Impl.LaneSF.Packet.TopTime
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # lem:packet S-F4 `top_order_equation` (P13a; source l.7455-7490), lane SF (Opus 5.5)

Statement: Lane H, Workers/H/probes/SF4_TopOrder_v1.lean (sha256 23c90a0a...), `TopOrderStmt d m`; accepted by lane X
(Workers/X/REVIEW_SF4_STMT.md).  The theorem `topOrder_holds` states the body of `TopOrderStmt` verbatim (byte-copied by
script, Workers/SF/notes/make_toporder.py); the definitions `PTen`, `FTen`, `TopPair`, `topPair` are byte-copied from the same probe.
Route (H's plan, Workers/H/notes/SF4_STATEMENT.txt section 4):
* ODE to integral equation: `LaneP.YSmallSupport.IE_of_ode` (staged, lane P; shared with lane Z);
* `m`, `m+1` phase derivatives under the integral: `TopTime.iteratedFDeriv_affine_add_integral` (uses `LaneD.ParamInt`);
* polarized Faà di Bruno split of the two top orders: `TopSplit.fdb_split` (uses `LaneD.FdBSplit`); `L`, `A₁`, `A₂` are the
  explicit coefficient maps `PhiL`, `PsiA`, `R` the remainder `Rterm`, so the integrated identity is an exact computation;
* bounds: `TopSplit.norm_Rterm_le` (remainder: `‖D^{≤m-1} E‖ ≤ M (1-u)^{-δ}`, `‖D^{1..m-1} Y‖ ≤ K₀`), `TopBounds.exists_bound_comp`
  and `exists_bound_comp_lin` (compactness; the constants depend only on `d, m, K₀`; `L` is linear in the field, so its
  bound is linear in `M`);
* joint continuity: `LaneD.JointCont` closure lemmas after extension in time by `projIcc` (`TopTime.JC_projIcc`). -/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneSF.Packet.TopOrder

open Set MeasureTheory KineticRiesz KineticRiesz.Impl.LaneN.Packet
open scoped ContDiff
open KineticRiesz.Impl.LaneSF.Packet KineticRiesz.Impl.LaneD.JointCont

attribute [local instance] KineticRiesz.Impl.LaneSF.Packet.finiteDimensional_cmm

/-- the tensors `D^k Y_u(p)`: continuous `k`-linear maps on phase space with values in `Pos d`. -/
abbrev PTen (d k : ℕ) : Type := ContinuousMultilinearMap ℝ (fun _ : Fin k => Phase d) (Pos d)

/-- the tensors `D^j E_u(x)`: continuous `j`-linear maps on `Pos d` with values in `Pos d`. -/
abbrev FTen (d j : ℕ) : Type := ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos d) (Pos d)

/-- the space of `P_u = (D^m Y_u, D^{m+1} Y_u)`. -/
abbrev TopPair (d m : ℕ) : Type := PTen d m × PTen d (m + 1)

/-- `P_u(p) = (D^m Y_u(p), D^{m+1} Y_u(p))` (all directions in the phase variable `p = (ξ, w)`). -/
noncomputable def topPair {d : ℕ} (m : ℕ) (Y : ℝ → Phase d → Pos d) (u : ℝ) (p : Phase d) : TopPair d m :=
  (iteratedFDeriv ℝ m (Y u) p, iteratedFDeriv ℝ (m + 1) (Y u) p)

/-- the coefficient of the top field derivative `D^j E` (`j = m, m+1`) in `(D^m, D^{m+1})(E ∘ Y)`; it depends on `(D^1 Y, D^2 Y)`. -/
noncomputable def PsiA (d m j : ℕ) (J : PTen d 1 × PTen d 2) : FTen d j →L[ℝ] TopPair d m :=
  (Aterm m j J).prod (Aterm (m + 1) j J)

/-- the coefficient `L` of `P = (D^m Y, D^{m+1} Y)`; it depends on `(D^1 E, D^2 E)` at `Y` and on `D^1 Y`, linearly on the former. -/
noncomputable def PhiL (d m : ℕ) (q : (FTen d 1 × FTen d 2) × PTen d 1) : TopPair d m →L[ℝ] TopPair d m :=
  (Lterm m m q.1 q.2).prod (Lterm m (m + 1) q.1 q.2)

theorem contDiff_PsiA (d m j : ℕ) : ContDiff ℝ ∞ (PsiA d m j) := by
  rw [contDiff_clm_apply_iff]
  intro T
  show ContDiff ℝ ∞ (fun J : PTen d 1 × PTen d 2 => (Aterm m j J T, Aterm (m + 1) j J T))
  exact ((contDiff_Aterm (D := Phase d) (F := Pos d) (G := Pos d) m j).clm_apply contDiff_const).prodMk
    ((contDiff_Aterm (D := Phase d) (F := Pos d) (G := Pos d) (m + 1) j).clm_apply contDiff_const)

theorem contDiff_PhiL (d m : ℕ) : ContDiff ℝ ∞ (PhiL d m) := by
  rw [contDiff_clm_apply_iff]
  intro P
  show ContDiff ℝ ∞ (fun q : (FTen d 1 × FTen d 2) × PTen d 1 => (Lterm m m q.1 q.2 P, Lterm m (m + 1) q.1 q.2 P))
  exact ((contDiff_Lterm (D := Phase d) (F := Pos d) (G := Pos d) m m).clm_apply contDiff_const).prodMk
    ((contDiff_Lterm (D := Phase d) (F := Pos d) (G := Pos d) m (m + 1)).clm_apply contDiff_const)

theorem PhiL_smul (d m : ℕ) (t : ℝ) (a : FTen d 1 × FTen d 2) (b : PTen d 1) :
    PhiL d m (t • a, b) = t • PhiL d m (a, b) := by
  refine ContinuousLinearMap.ext fun P => ?_
  simp only [PhiL, ContinuousLinearMap.prod_apply, Lterm_smul, ContinuousLinearMap.smul_apply, Prod.smul_mk]

theorem ckBOn_mono {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {B B' : ℝ} {f : E → F} (h : CkBOn k B f) (hB : B ≤ B') : CkBOn k B' f :=
  ⟨h.1, fun j hj x => (h.2 j hj x).trans hB⟩

theorem contDiff_iter {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (iteratedFDeriv ℝ j f) :=
  hf.iteratedFDeriv_right (by exact_mod_cast le_top)

/-- (c2) for one time: the bound of `L`, linear in the size `μ` of the field. -/
theorem L_bound (d m : ℕ) (hm : 8 ≤ m) (K : ℝ) (hK : 1 ≤ K) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ (μ : ℝ) (f : Pos d → Pos d) (y : Phase d → Pos d), 0 ≤ μ →
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ y → (∀ r ≤ m - 1, ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ μ) →
      (∀ r, 1 ≤ r → r ≤ m - 1 → ∀ p, ‖iteratedFDeriv ℝ r y p‖ ≤ K) →
      CkBOn 2 (CL * μ) (fun p => PhiL d m ((iteratedFDeriv ℝ 1 f (y p), iteratedFDeriv ℝ 2 f (y p)),
        iteratedFDeriv ℝ 1 y p)) := by
  obtain ⟨C0, hC0, hb⟩ := exists_bound_comp_lin (contDiff_PhiL d m) (PhiL_smul d m) K hK
  refine ⟨C0 * (2 * K ^ 2), mul_nonneg hC0 (by positivity), ?_⟩
  intro μ f y hμ hf hy hfb hyb
  have ha : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i (fun x => (iteratedFDeriv ℝ 1 f (y x),
      iteratedFDeriv ℝ 2 f (y x))) x‖ ≤ 2 * μ * K ^ 2 := by
    intro i hi x
    exact norm_iteratedFDeriv_prodMk_le ((contDiff_iter hf 1).comp hy) ((contDiff_iter hf 2).comp hy) i x
      (norm_iteratedFDeriv_comp_iteratedFDeriv_le hf hy 1 hK (fun r _ z => hfb r (by omega) z)
        (fun r h1 _ z => hyb r h1 (by omega) z) i hi x)
      (norm_iteratedFDeriv_comp_iteratedFDeriv_le hf hy 2 hK (fun r _ z => hfb r (by omega) z)
        (fun r h1 _ z => hyb r h1 (by omega) z) i hi x)
  have hbb : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ 1 y) x‖ ≤ K := by
    intro i hi x
    rw [norm_iteratedFDeriv_iteratedFDeriv']
    exact hyb _ (by omega) (by omega) x
  have h := hb (fun x => (iteratedFDeriv ℝ 1 f (y x), iteratedFDeriv ℝ 2 f (y x))) (iteratedFDeriv ℝ 1 y)
    (2 * μ * K ^ 2) (mul_nonneg (mul_nonneg zero_le_two hμ) (pow_nonneg (zero_le_one.trans hK) 2))
    (((contDiff_iter hf 1).comp hy).prodMk ((contDiff_iter hf 2).comp hy)) (contDiff_iter hy 1) ha hbb
  refine ckBOn_mono h (le_of_eq ?_)
  ring

/-- (c4) for one time: the `M`-free bound of `A_j`. -/
theorem A_bound (d m j : ℕ) (hm : 8 ≤ m) (K : ℝ) (hK : 1 ≤ K) :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∀ (y : Phase d → Pos d), ContDiff ℝ ∞ y →
      (∀ r, 1 ≤ r → r ≤ m - 1 → ∀ p, ‖iteratedFDeriv ℝ r y p‖ ≤ K) →
      CkBOn 2 CA (fun p => PsiA d m j (iteratedFDeriv ℝ 1 y p, iteratedFDeriv ℝ 2 y p)) := by
  obtain ⟨CA, hCA, hb⟩ := exists_bound_comp (contDiff_PsiA d m j) K hK
  refine ⟨CA, hCA, fun y hy hyb => ?_⟩
  have hJ : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i
      (fun x => (iteratedFDeriv ℝ 1 y x, iteratedFDeriv ℝ 2 y x)) x‖ ≤ K := by
    intro i hi x
    refine norm_iteratedFDeriv_prodMk_le (contDiff_iter hy 1) (contDiff_iter hy 2) i x ?_ ?_
    · rw [norm_iteratedFDeriv_iteratedFDeriv']; exact hyb _ (by omega) (by omega) x
    · rw [norm_iteratedFDeriv_iteratedFDeriv']; exact hyb _ (by omega) (by omega) x
  exact hb _ ((contDiff_iter hy 1).prodMk (contDiff_iter hy 2)) hJ

/-- (c3) for one time and phase point: the remainder. -/
theorem R_bound (d m : ℕ) {μ K : ℝ} (hK : 1 ≤ K) (f : Pos d → Pos d) (y : Phase d → Pos d) (p : Phase d)
    (hfb : ∀ r ≤ m - 1, ‖iteratedFDeriv ℝ r f (y p)‖ ≤ μ)
    (hyb : ∀ r, 1 ≤ r → r ≤ m - 1 → ‖iteratedFDeriv ℝ r y p‖ ≤ K) :
    ‖((Rterm m m f y p, Rterm m (m + 1) f y p) : TopPair d m)‖ ≤
      ((Fintype.card (OrderedFinpartition m) + Fintype.card (OrderedFinpartition (m + 1)) : ℕ) : ℝ) *
        K ^ (m + 1) * μ := by
  have hμ : 0 ≤ μ := (norm_nonneg _).trans (hfb 0 (Nat.zero_le _))
  have hKp : 0 ≤ K ^ (m + 1) := pow_nonneg (zero_le_one.trans hK) _
  have h1 := norm_Rterm_le (Nat.le_succ m) f y p hK hfb hyb
  have h2 := norm_Rterm_le (le_refl (m + 1)) f y p hK hfb hyb
  have c1 : (Fintype.card (OrderedFinpartition m) : ℝ) ≤
      ((Fintype.card (OrderedFinpartition m) + Fintype.card (OrderedFinpartition (m + 1)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  have c2 : (Fintype.card (OrderedFinpartition (m + 1)) : ℝ) ≤
      ((Fintype.card (OrderedFinpartition m) + Fintype.card (OrderedFinpartition (m + 1)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left _ _
  refine norm_prod_le_iff.2 ⟨h1.trans ?_, h2.trans ?_⟩
  · calc _ ≤ ((Fintype.card (OrderedFinpartition m) + Fintype.card (OrderedFinpartition (m + 1)) : ℕ) : ℝ) *
          (μ * K ^ (m + 1)) := mul_le_mul_of_nonneg_right c1 (mul_nonneg hμ hKp)
      _ = _ := by ring
  · calc _ ≤ ((Fintype.card (OrderedFinpartition m) + Fintype.card (OrderedFinpartition (m + 1)) : ℕ) : ℝ) *
          (μ * K ^ (m + 1)) := mul_le_mul_of_nonneg_right c2 (mul_nonneg hμ hKp)
      _ = _ := by ring

/-- (c5)-(c8): joint continuity, from the time extension by `projIcc`. -/
theorem top_cont (d m : ℕ) {ustar : ℝ} (h0 : 0 ≤ ustar) {Y : ℝ → Phase d → Pos d} {E : ℝ → Pos d → Pos d}
    (hEs : ∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (E u))
    (hEc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2) (Icc 0 ustar ×ˢ univ))
    (hYs : ∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (Y u))
    (hYc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2) (Icc 0 ustar ×ˢ univ)) :
    (∀ i : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (fun p =>
      PhiL d m ((iteratedFDeriv ℝ 1 (E q.1) (Y q.1 p), iteratedFDeriv ℝ 2 (E q.1) (Y q.1 p)),
        iteratedFDeriv ℝ 1 (Y q.1) p)) q.2) (Icc 0 ustar ×ˢ univ)) ∧
    (∀ j i : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (fun p =>
      PsiA d m j (iteratedFDeriv ℝ 1 (Y q.1) p, iteratedFDeriv ℝ 2 (Y q.1) p)) q.2) (Icc 0 ustar ×ˢ univ)) ∧
    ContinuousOn (fun q : ℝ × Phase d =>
      ((Rterm m m (E q.1) (Y q.1) q.2, Rterm m (m + 1) (E q.1) (Y q.1) q.2) : TopPair d m))
      (Icc 0 ustar ×ˢ univ) := by
  have hEt := JC_projIcc h0 hEs hEc
  have hYt := JC_projIcc h0 hYs hYc
  have hproj : ∀ u ∈ Icc (0 : ℝ) ustar, ((projIcc 0 ustar h0 u : Icc (0 : ℝ) ustar) : ℝ) = u :=
    fun u hu => by rw [projIcc_of_mem h0 hu]
  have hJt := JC.prodMk (JC_iter hYt 1) (JC_iter hYt 2)
  have hat := JC.prodMk (JC.comp (JC_iter hEt 1) hYt) (JC.comp (JC_iter hEt 2) hYt)
  have hLt := JC.comp (JC.const (X := ℝ) (contDiff_PhiL d m)) (JC.prodMk hat (JC_iter hYt 1))
  refine ⟨fun i => ((hLt.2 i).continuousOn).congr fun q hq => ?_, fun j i => ?_, ?_⟩
  · simp only [Function.comp_def, hproj q.1 hq.1]
  · have hAt := JC.comp (JC.const (X := ℝ) (contDiff_PsiA d m j)) hJt
    refine ((hAt.2 i).continuousOn).congr fun q hq => ?_
    simp only [Function.comp_def, hproj q.1 hq.1]
  · refine (((continuous_Rterm hEt hYt m m).prodMk
      (continuous_Rterm hEt hYt m (m + 1))).continuousOn).congr fun q hq => ?_
    simp only [hproj q.1 hq.1]

/-- the polarized Faà di Bruno identity for the two top orders, at one time. -/
theorem top_bracket (d m : ℕ) (hm3 : 3 ≤ m) {f : Pos d → Pos d} {y : Phase d → Pos d}
    (hf : ContDiff ℝ ∞ f) (hy : ContDiff ℝ ∞ y) (p : Phase d) :
    PhiL d m ((iteratedFDeriv ℝ 1 f (y p), iteratedFDeriv ℝ 2 f (y p)), iteratedFDeriv ℝ 1 y p)
        (iteratedFDeriv ℝ m y p, iteratedFDeriv ℝ (m + 1) y p) +
      ((Rterm m m f y p, Rterm m (m + 1) f y p) : TopPair d m) +
      PsiA d m m (iteratedFDeriv ℝ 1 y p, iteratedFDeriv ℝ 2 y p) (iteratedFDeriv ℝ m f (y p)) +
      PsiA d m (m + 1) (iteratedFDeriv ℝ 1 y p, iteratedFDeriv ℝ 2 y p) (iteratedFDeriv ℝ (m + 1) f (y p)) =
    (iteratedFDeriv ℝ m (f ∘ y) p, iteratedFDeriv ℝ (m + 1) (f ∘ y) p) := by
  rw [fdb_split hm3 (Nat.le_succ m) hf hy p, fdb_split hm3 le_rfl hf hy p]
  refine Prod.ext ?_ ?_
  · simp only [PhiL, PsiA, Prod.fst_add, ContinuousLinearMap.prod_apply]
    abel
  · simp only [PhiL, PsiA, Prod.snd_add, ContinuousLinearMap.prod_apply]
    abel

theorem cont_smul_pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (G : ℝ → E → F) (hG : JC G) {c : ℝ → ℝ} (hc : Continuous c) (a b : ℕ) (p : E) :
    Continuous (fun v => c v • (iteratedFDeriv ℝ a (G v) p, iteratedFDeriv ℝ b (G v) p)) :=
  hc.smul (((hG.2 a).comp (continuous_id.prodMk continuous_const)).prodMk
    ((hG.2 b).comp (continuous_id.prodMk continuous_const)))

/-- (c1): the integrated top-order system, from the integral equation of `Y` (`IE_of_ode`, lane P). -/
theorem top_IE {d m : ℕ} (hm : 8 ≤ m) {s lam ustar : ℝ} {Y : ℝ → Phase d → Pos d} {E : ℝ → Pos d → Pos d}
    (hu0 : 0 < ustar) (hu1 : ustar < 1)
    (hEs : ∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (E u))
    (hEc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2) (Icc 0 ustar ×ˢ univ))
    (hYs : ∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (Y u))
    (hYc : ∀ j : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2) (Icc 0 ustar ×ˢ univ))
    (hode : ∀ p : Phase d, ContDiffOn ℝ 2 (fun u => Y u p) (Icc 0 ustar) ∧ Y 0 p = p.1 ∧
        derivWithin (fun u => Y u p) (Icc 0 ustar) 0 = p.2 ∧
        ∀ u ∈ Icc (0 : ℝ) ustar, derivWithin (derivWithin (fun u => Y u p) (Icc 0 ustar)) (Icc 0 ustar) u =
          lam • ((1 - u) ^ (s - 2) • E u (Y u p))) :
    ∀ u ∈ Icc (0 : ℝ) ustar, ∀ p : Phase d, topPair m Y u p = lam • ∫ v in (0 : ℝ)..u,
      (u - v) • ((1 - v) ^ (s - 2) •
        (PhiL d m ((iteratedFDeriv ℝ 1 (E v) (Y v p), iteratedFDeriv ℝ 2 (E v) (Y v p)),
            iteratedFDeriv ℝ 1 (Y v) p) (topPair m Y v p) +
          ((Rterm m m (E v) (Y v) p, Rterm m (m + 1) (E v) (Y v) p) : TopPair d m) +
          PsiA d m m (iteratedFDeriv ℝ 1 (Y v) p, iteratedFDeriv ℝ 2 (Y v) p)
            (iteratedFDeriv ℝ m (E v) (Y v p)) +
          PsiA d m (m + 1) (iteratedFDeriv ℝ 1 (Y v) p, iteratedFDeriv ℝ 2 (Y v) p)
            (iteratedFDeriv ℝ (m + 1) (E v) (Y v p)))) := by
  intro u hu p
  have h0 : (0 : ℝ) ≤ ustar := hu0.le
  have hEt := JC_projIcc h0 hEs hEc
  have hYt := JC_projIcc h0 hYs hYc
  have hproj : ∀ v ∈ Icc (0 : ℝ) ustar, ((projIcc 0 ustar h0 v : Icc (0 : ℝ) ustar) : ℝ) = v :=
    fun v hv => by rw [projIcc_of_mem h0 hv]
  have hG : JC (fun v => E (projIcc 0 ustar h0 v) ∘ Y (projIcc 0 ustar h0 v)) := JC.comp hEt hYt
  have hpos : ∀ v, 0 < 1 - ((projIcc 0 ustar h0 v : Icc (0 : ℝ) ustar) : ℝ) := fun v => by
    have := (projIcc 0 ustar h0 v).2.2
    linarith
  obtain ⟨cf, hcf⟩ : ∃ cf : ℝ → ℝ,
      cf = fun v => (u - v) * (1 - ((projIcc 0 ustar h0 v : Icc (0 : ℝ) ustar) : ℝ)) ^ (s - 2) := ⟨_, rfl⟩
  have hcfc : Continuous cf := by
    rw [hcf]
    exact (continuous_const.sub continuous_id).mul
      ((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).rpow_const
        fun v => Or.inl (hpos v).ne')
  have hsub : ∀ v ∈ uIcc (0 : ℝ) u, v ∈ Icc (0 : ℝ) ustar := fun v hv => by
    rw [uIcc_of_le hu.1] at hv
    exact ⟨hv.1, hv.2.trans hu.2⟩
  have hYeq : ∀ q : Phase d, Y u q = (ContinuousLinearMap.fst ℝ (Pos d) (Pos d) +
      u • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) q + lam • ∫ v in (0 : ℝ)..u,
        cf v • (E (projIcc 0 ustar h0 v) ∘ Y (projIcc 0 ustar h0 v)) q := by
    intro q
    have hq : Y u q = q.1 + u • q.2 + lam • ∫ v in (0 : ℝ)..u, (u - v) • (1 - v) ^ (s - 2) • E v (Y v q) :=
      KineticRiesz.Impl.LaneP.YSmallSupport.IE_of_ode E (fun u => Y u q) q.1 q.2 (hode q).1
        (hode q).2.1 (hode q).2.2.1 (hode q).2.2.2 u hu
    have hi : ∫ v in (0 : ℝ)..u, (u - v) • (1 - v) ^ (s - 2) • E v (Y v q) =
        ∫ v in (0 : ℝ)..u, cf v • (E (projIcc 0 ustar h0 v) ∘ Y (projIcc 0 ustar h0 v)) q := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      simp only [hcf, Function.comp_apply, hproj v (hsub v hv), smul_smul]
    rw [hq, hi]
    simp
  have hDk : ∀ k, 2 ≤ k → iteratedFDeriv ℝ k (Y u) p = lam • ∫ v in (0 : ℝ)..u,
      cf v • iteratedFDeriv ℝ k (E (projIcc 0 ustar h0 v) ∘ Y (projIcc 0 ustar h0 v)) p :=
    fun k hk => iteratedFDeriv_affine_add_integral _ lam 0 u hcfc hG (hYs u hu) hYeq hk p
  obtain ⟨H, hH⟩ : ∃ H : ℝ → TopPair d m, H = fun v => cf v •
      (iteratedFDeriv ℝ m (E (projIcc 0 ustar h0 v) ∘ Y (projIcc 0 ustar h0 v)) p,
        iteratedFDeriv ℝ (m + 1) (E (projIcc 0 ustar h0 v) ∘ Y (projIcc 0 ustar h0 v)) p) := ⟨_, rfl⟩
  have hHc : Continuous H := by
    rw [hH]
    exact cont_smul_pair _ hG hcfc m (m + 1) p
  have hHi : IntervalIntegrable H MeasureTheory.volume 0 u := hHc.intervalIntegrable 0 u
  rw [intervalIntegral.integral_congr (g := H) fun v hv => ?_]
  · have h1 := (ContinuousLinearMap.fst ℝ (PTen d m) (PTen d (m + 1))).intervalIntegral_comp_comm hHi
    have h2 := (ContinuousLinearMap.snd ℝ (PTen d m) (PTen d (m + 1))).intervalIntegral_comp_comm hHi
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1 h2
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, ← h1, topPair, hDk m (by omega), hH]
      rfl
    · rw [Prod.smul_snd, ← h2, topPair, hDk (m + 1) (by omega), hH]
      rfl
  · have hvI := hsub v hv
    try dsimp only
    rw [show topPair m Y v p = (iteratedFDeriv ℝ m (Y v) p, iteratedFDeriv ℝ (m + 1) (Y v) p) from rfl,
      top_bracket d m (by omega) (hEs v hvI) (hYs v hvI) p, hH, hcf]
    simp only [hproj v hvI, smul_smul]

/-- **S-F4 `top_order_equation`** (source l.7455-7490).  The body is `TopOrderStmt d m` of H's probe, verbatim. -/
theorem topOrder_holds (d m : ℕ) :
  8 ≤ m → ∀ K₀ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s δ M lam ustar : ℝ) (Y : ℝ → Phase d → Pos d) (E : ℝ → Pos d → Pos d),
      0 < ustar → ustar < 1 →
      (∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (E u)) →
      (∀ u ∈ Icc (0 : ℝ) ustar, CkBOn (m - 1) (M * (1 - u) ^ (-δ)) (E u)) →
      (∀ j : ℕ, ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2) (Icc 0 ustar ×ˢ univ)) →
      (∀ u ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ∞ (Y u)) →
      (∀ j : ℕ, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2) (Icc 0 ustar ×ˢ univ)) →
      (∀ p : Phase d, ContDiffOn ℝ 2 (fun u => Y u p) (Icc 0 ustar) ∧ Y 0 p = p.1 ∧
        derivWithin (fun u => Y u p) (Icc 0 ustar) 0 = p.2 ∧
        ∀ u ∈ Icc (0 : ℝ) ustar, derivWithin (derivWithin (fun u => Y u p) (Icc 0 ustar)) (Icc 0 ustar) u =
          lam • ((1 - u) ^ (s - 2) • E u (Y u p))) →
      (∀ u ∈ Icc (0 : ℝ) ustar, ∀ (p : Phase d) (i : ℕ), 1 ≤ i → i ≤ m - 1 → ‖iteratedFDeriv ℝ i (Y u) p‖ ≤ K₀) →
      ∃ (L : ℝ → Phase d → (TopPair d m →L[ℝ] TopPair d m))
        (A₁ : ℝ → Phase d → (FTen d m →L[ℝ] TopPair d m))
        (A₂ : ℝ → Phase d → (FTen d (m + 1) →L[ℝ] TopPair d m))
        (R : ℝ → Phase d → TopPair d m),
        (∀ u ∈ Icc (0 : ℝ) ustar, ∀ p : Phase d, topPair m Y u p = lam • ∫ v in (0 : ℝ)..u,
            (u - v) • ((1 - v) ^ (s - 2) • (L v p (topPair m Y v p) + R v p +
              A₁ v p (iteratedFDeriv ℝ m (E v) (Y v p)) + A₂ v p (iteratedFDeriv ℝ (m + 1) (E v) (Y v p))))) ∧
        (∀ u ∈ Icc (0 : ℝ) ustar, CkBOn 2 (C * M * (1 - u) ^ (-δ)) (L u)) ∧
        (∀ u ∈ Icc (0 : ℝ) ustar, ∀ p : Phase d, ‖R u p‖ ≤ C * M * (1 - u) ^ (-δ)) ∧
        (∀ u ∈ Icc (0 : ℝ) ustar, CkBOn 2 C (A₁ u) ∧ CkBOn 2 C (A₂ u)) ∧
        (∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (L q.1) q.2) (Icc 0 ustar ×ˢ univ)) ∧
        (∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (A₁ q.1) q.2) (Icc 0 ustar ×ˢ univ)) ∧
        (∀ i ≤ 2, ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ i (A₂ q.1) q.2) (Icc 0 ustar ×ˢ univ)) ∧
        ContinuousOn (fun q : ℝ × Phase d => R q.1 q.2) (Icc 0 ustar ×ˢ univ)
    := by
  intro hm K₀
  have hK1 : (1 : ℝ) ≤ max K₀ 1 := le_max_right _ _
  have hL := L_bound d m hm (max K₀ 1) hK1
  have hA1 := A_bound d m m hm (max K₀ 1) hK1
  have hA2 := A_bound d m (m + 1) hm (max K₀ 1) hK1
  have hNR0 : 0 ≤ ((Fintype.card (OrderedFinpartition m) + Fintype.card (OrderedFinpartition (m + 1)) : ℕ) : ℝ) *
      (max K₀ 1) ^ (m + 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hK1) _)
  have hCL := hL.choose_spec.1
  have hCA1 := hA1.choose_spec.1
  have hCA2 := hA2.choose_spec.1
  refine ⟨hL.choose + hA1.choose + hA2.choose +
    ((Fintype.card (OrderedFinpartition m) + Fintype.card (OrderedFinpartition (m + 1)) : ℕ) : ℝ) *
      (max K₀ 1) ^ (m + 1), by linarith, ?_⟩
  intro s δ M lam ustar Y E hu0 hu1 hEs hEb hEc hYs hYc hode hYb
  have hμ : ∀ u ∈ Icc (0 : ℝ) ustar, 0 ≤ M * (1 - u) ^ (-δ) := fun u hu =>
    (norm_nonneg _).trans ((hEb u hu).2 0 (Nat.zero_le _) 0)
  have hYK : ∀ u ∈ Icc (0 : ℝ) ustar, ∀ r, 1 ≤ r → r ≤ m - 1 → ∀ p,
      ‖iteratedFDeriv ℝ r (Y u) p‖ ≤ max K₀ 1 :=
    fun u hu r h1 h2 p => (hYb u hu p r h1 h2).trans (le_max_left _ _)
  have hTC := top_cont d m hu0.le hEs hEc hYs hYc
  refine ⟨fun u p => PhiL d m ((iteratedFDeriv ℝ 1 (E u) (Y u p), iteratedFDeriv ℝ 2 (E u) (Y u p)),
      iteratedFDeriv ℝ 1 (Y u) p),
    fun u p => PsiA d m m (iteratedFDeriv ℝ 1 (Y u) p, iteratedFDeriv ℝ 2 (Y u) p),
    fun u p => PsiA d m (m + 1) (iteratedFDeriv ℝ 1 (Y u) p, iteratedFDeriv ℝ 2 (Y u) p),
    fun u p => ((Rterm m m (E u) (Y u) p, Rterm m (m + 1) (E u) (Y u) p) : TopPair d m),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact top_IE hm hu0 hu1 hEs hEc hYs hYc hode
  · intro u hu
    refine ckBOn_mono (hL.choose_spec.2 _ (E u) (Y u) (hμ u hu) (hEs u hu) (hYs u hu) (hEb u hu).2
      (hYK u hu)) ?_
    rw [mul_assoc _ M]
    exact mul_le_mul_of_nonneg_right (by linarith) (hμ u hu)
  · intro u hu p
    refine (R_bound d m hK1 (E u) (Y u) p (fun r hr => (hEb u hu).2 r hr _)
      (fun r h1 h2 => hYK u hu r h1 h2 p)).trans ?_
    rw [mul_assoc _ M]
    exact mul_le_mul_of_nonneg_right (by linarith) (hμ u hu)
  · intro u hu
    exact ⟨ckBOn_mono (hA1.choose_spec.2 (Y u) (hYs u hu) (hYK u hu)) (by linarith),
      ckBOn_mono (hA2.choose_spec.2 (Y u) (hYs u hu) (hYK u hu)) (by linarith)⟩
  · exact fun i _ => hTC.1 i
  · exact fun i _ => hTC.2.1 m i
  · exact fun i _ => hTC.2.1 (m + 1) i
  · exact hTC.2.2

end KineticRiesz.Impl.LaneSF.Packet.TopOrder

end
