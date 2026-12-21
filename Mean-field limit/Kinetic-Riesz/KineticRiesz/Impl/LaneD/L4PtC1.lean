module

public import KineticRiesz.Impl.LaneD.L4W
public import KineticRiesz.Impl.LaneD.FdBSplit

/-!
# lem:local, node L4 step 3c-5 (L4Pt-c, part 1): the `w` and `a` hypotheses of `bIneq` (lane D)

Source: proof of lem:local, l.9681-9700 (the hypotheses of eq:regularavg along the characteristic `w_r(v)` and the
directions `a_{c,r}(v)`). For the member flow `Z` with terminal time `t`:
* `norm_D2Z_le_exp`: `‖D²Z_r z‖ ≤ e^{KT} K₂ D₁² (t - r)` from `L4W.norm_D2Z_le` and `L4W.norm_propagator_le`;
* `w_hyps`: `w r v = (Z r (x, v)).1` satisfies the three `w` hypotheses of `BIneq.bIneq` on `0 < r < t`;
* `aRep_apply_eq`: each entry of `aRep` (atomic Faà di Bruno term) is `v ↦ (DZ_r(z) e).1` for a fixed `e = E i`;
* `a_hyps`: the three `a` hypotheses of `BIneq.bIneq` (for every partition `c`, including the zero entries).
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4PtC1

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4Rep KineticRiesz.Impl.LaneD.FdBSplit
  KineticRiesz.Impl.LaneD.L4W KineticRiesz.Impl.LaneD.VarTop

variable {d : ℕ}

theorem iteratedFDeriv_of_eq_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (z : E) :
    ∀ {n : ℕ} (hn : n = 1) (v : Fin n → E), iteratedFDeriv ℝ n g z v = fderiv ℝ g z (v ⟨0, by omega⟩)
  | _, rfl, v => iteratedFDeriv_one_apply v

/-- Each entry of `aRep` for an atomic partition is a fixed direction pushed through `DZ_r`. -/
theorem aRep_apply_eq {k : ℕ} (Z : ℝ → Phase d → Phase d) {c : OrderedFinpartition (k + 1)}
    (h : c.length = k + 1) (r : ℝ) (hZ : Differentiable ℝ (Z r)) (E : Fin (k + 2) → Phase d)
    (j : Fin (k + 2)) : ∃ i : Fin (k + 2), ∀ z, aRep Z c z r E j = (fderiv ℝ (Z r) z (E i)).1 := by
  induction j using Fin.lastCases with
  | last => exact ⟨Fin.last (k + 1), fun z => by rw [aRep_of_length Z h, Fin.snoc_last]⟩
  | cast i =>
    have h1 : c.partSize (Fin.cast h.symm i) = 1 := partSize_eq_one_of_length_eq c h _
    refine ⟨Fin.castSucc (c.emb (Fin.cast h.symm i) ⟨0, by omega⟩), fun z => ?_⟩
    rw [aRep_of_length Z h, Fin.snoc_castSucc, iteratedFDeriv_of_eq_one _ z h1,
      ((hZ z).hasFDerivAt.fst).fderiv]
    rfl

theorem aRep_of_ne {k : ℕ} (Z : ℝ → Phase d → Phase d) {c : OrderedFinpartition (k + 1)}
    (h : c.length ≠ k + 1) (z : Phase d) (r : ℝ) (E : Fin (k + 2) → Phase d) : aRep Z c z r E = 0 := by
  unfold aRep; rw [dite_eq_right_iff.2 (fun h' => absurd h' h)]

/-- The slice `v ↦ (Dg(x, v) e).1`: `C¹`, value and derivative bounds. -/
theorem dirSlice_props {g : Phase d → Phase d} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (x : Pos d)
    (e : Phase d) :
    ContDiff ℝ 1 (fun v : Pos d => (fderiv ℝ g (x, v) e).1) ∧
    (∀ v, ‖(fderiv ℝ g (x, v) e).1‖ ≤ ‖fderiv ℝ g (x, v)‖ * ‖e‖) ∧
    ∀ v, ‖fderiv ℝ (fun v : Pos d => (fderiv ℝ g (x, v) e).1) v‖ ≤ ‖iteratedFDeriv ℝ 2 g (x, v)‖ * ‖e‖ := by
  set Λ : (Phase d →L[ℝ] Phase d) →L[ℝ] Pos d :=
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.apply ℝ (Phase d) e) with hΛ
  have hg2 : ContDiff ℝ 1 (fderiv ℝ g) := (hg.fderiv_right le_rfl).of_le (WithTop.coe_le_coe.2 le_top)
  have hfe : (fun v : Pos d => (fderiv ℝ g (x, v) e).1) = fun v => Λ (fderiv ℝ g (x, v)) := rfl
  refine ⟨?_, fun v => ?_, fun v => ?_⟩
  · rw [hfe]
    exact Λ.contDiff.comp (hg2.comp (contDiff_const.prodMk contDiff_id))
  · exact (norm_fst_le _).trans ((fderiv ℝ g (x, v)).le_opNorm e)
  · have hd : HasFDerivAt (fun v : Pos d => Λ (fderiv ℝ g (x, v)))
        (Λ.comp ((fderiv ℝ (fderiv ℝ g) (x, v)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))) v :=
      Λ.hasFDerivAt.comp v (((hg2.differentiable (by simp)) (x, v)).hasFDerivAt.comp v
        (hasFDerivAt_prodMk_right x v))
    rw [hfe, hd.fderiv]
    have hB : ‖fderiv ℝ (fderiv ℝ g) (x, v)‖ = ‖iteratedFDeriv ℝ 2 g (x, v)‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [← hB]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hw : ‖(((0 : Pos d), w) : Phase d)‖ = ‖w‖ := by simp [Prod.norm_def]
    calc ‖Λ ((fderiv ℝ (fderiv ℝ g) (x, v)) ((0 : Pos d), w))‖
        ≤ ‖(fderiv ℝ (fderiv ℝ g) (x, v)) ((0 : Pos d), w) e‖ := norm_fst_le _
      _ ≤ ‖(fderiv ℝ (fderiv ℝ g) (x, v)) ((0 : Pos d), w)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ g) (x, v)‖ * ‖(((0 : Pos d), w) : Phase d)‖ * ‖e‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ g) (x, v)‖ * ‖e‖ * ‖w‖ := by rw [hw]; ring

/-- Second flow derivative with an explicit constant (terminal time `t`). -/
theorem norm_D2Z_le_exp {H Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} (hH : JC H) (hZ : JC Z)
    (hHG : ∀ r p, H r p = (p.2, G r p.1)) {t : ℝ}
    (hvar : ∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z))
    {P : Phase d → ℝ → ℝ → Phase d →L[ℝ] Phase d} (hP : ∀ z, Continuous (uncurry (P z)))
    (hPi : ∀ z u r, P z u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P z s r))
    {T K K₂ D1 : ℝ} (hK : 0 ≤ K) (htT : t ≤ T)
    (hHK : ∀ s ∈ Icc 0 t, ∀ p, ‖fderiv ℝ (H s) p‖ ≤ K)
    (hG2 : ∀ s ∈ Icc 0 t, ∀ y, ‖iteratedFDeriv ℝ 2 (G s) y‖ ≤ K₂)
    (hD1 : ∀ s ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (Z s) z‖ ≤ D1) :
    ∀ u ∈ Icc 0 t, ∀ z, ‖iteratedFDeriv ℝ 2 (Z u) z‖ ≤ exp (K * T) * (K₂ * D1 ^ 2) * (t - u) := by
  intro u hu z
  have hK₂ : 0 ≤ K₂ := (norm_nonneg _).trans (hG2 0 ⟨le_rfl, hu.1.trans hu.2⟩ 0)
  rw [← norm_iteratedFDeriv_fderiv]
  refine norm_D2Z_le hH hZ hvar z (hP z) (hPi z) hu.2 (fun r hr => ?_) (fun r hr => ?_)
  · refine (norm_propagator_le (hP z) (hPi z) hK (u0 := u) (r := r) (fun s hs => hHK s
      ⟨hu.1.trans hs.1, hs.2.trans hr.2⟩ _) u ⟨le_rfl, hr.1⟩).trans ?_
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hu.1, hr.2]) hK)
  · have hr' : r ∈ Icc 0 t := ⟨hu.1.trans hr.1, hr.2⟩
    refine (norm_Sv_one_le hH hZ hHG z r).trans ?_
    have h1 := hD1 r hr' z
    have h0 : 0 ≤ ‖fderiv ℝ (Z r) z‖ := norm_nonneg _
    calc ‖iteratedFDeriv ℝ 2 (G r) (Z r z).1‖ * ‖fderiv ℝ (Z r) z‖ ^ 2 ≤ K₂ * D1 ^ 2 := by
          gcongr
          exact hG2 r hr' _

/-- The three `w` hypotheses of `bIneq` for `w r v = (Z r (x, v)).1`. -/
theorem w_hyps {H Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} (hH : JC H) (hZ : JC Z)
    (hHG : ∀ r p, H r p = (p.2, G r p.1)) {t : ℝ}
    (hvar : ∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z))
    {M1 M : ℝ} (hM1 : 0 ≤ M1) (hsmall : M1 * t ^ 2 ≤ 1 / 2)
    (hN : ∀ r ∈ Icc 0 t, ∀ y, ‖fderiv ℝ (G r) y‖ ≤ M1)
    (hD2 : ∀ u ∈ Icc 0 t, ∀ z, ‖iteratedFDeriv ℝ 2 (Z u) z‖ ≤ M * (t - u)) (x : Pos d) :
    ∀ r ∈ Ioo 0 t, ContDiff ℝ 2 (fun v => (Z r (x, v)).1) ∧
      (∀ v, ‖fderiv ℝ (fun v => (Z r (x, v)).1) v + (t - r) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤
        (t - r) / 2) ∧
      ∀ v, ‖iteratedFDeriv ℝ 2 (fun v => (Z r (x, v)).1) v‖ ≤ M * (t - r) := by
  intro r hr
  have hrI : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le⟩
  refine ⟨?_, fun v => ?_, fun v => (norm_iteratedFDeriv_slice_le (hZ.1 r) 2 x v).trans (hD2 r hrI _)⟩
  · exact (contDiff_fst.comp ((hZ.1 r).comp (contDiff_const.prodMk contDiff_id))).of_le
      (WithTop.coe_le_coe.2 le_top)
  · have htr : 0 ≤ t - r := by linarith [hr.2]
    have hsq : (t - r) ^ 2 ≤ t ^ 2 := by nlinarith [hr.1, hr.2]
    have hs' : M1 * (t - r) ^ 2 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hsq hM1).trans hsmall
    refine (norm_fderiv_slice_add_le hH hZ hHG hvar hr.2.le hM1 hs' x v
      (fun s hs => hN s ⟨hr.1.le.trans hs.1, hs.2⟩ _)).trans ?_
    have : M1 * (t - r) ^ 3 = (M1 * (t - r) ^ 2) * (t - r) := by ring
    rw [this]
    nlinarith

/-- The three `a` hypotheses of `bIneq` for `a c r j v = aRep Z c (x, v) r E j`, every partition `c`. -/
theorem a_hyps {Z : ℝ → Phase d → Phase d} {k : ℕ} (E : Fin (k + 2) → Phase d) (hE : ∀ i, ‖E i‖ ≤ 1)
    (r : ℝ) (hZr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Z r)) {D1 D2 : ℝ} (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hZ1 : ∀ z, ‖fderiv ℝ (Z r) z‖ ≤ D1) (hZ2 : ∀ z, ‖iteratedFDeriv ℝ 2 (Z r) z‖ ≤ D2) (x : Pos d)
    (c : OrderedFinpartition (k + 1)) (j : Fin (k + 2)) :
    ContDiff ℝ 1 (fun v => aRep Z c (x, v) r E j) ∧ (∀ v, ‖aRep Z c (x, v) r E j‖ ≤ D1) ∧
      ∀ v, ‖fderiv ℝ (fun v => aRep Z c (x, v) r E j) v‖ ≤ D2 := by
  by_cases h : c.length = k + 1
  · obtain ⟨i, hi⟩ := aRep_apply_eq Z h r (hZr.differentiable (by simp)) E j
    have he : (fun v => aRep Z c (x, v) r E j) = fun v => (fderiv ℝ (Z r) (x, v) (E i)).1 :=
      funext fun v => hi _
    obtain ⟨h1, h2, h3⟩ := dirSlice_props hZr x (E i)
    refine ⟨he ▸ h1, fun v => ?_, fun v => ?_⟩
    · rw [hi]
      exact (h2 v).trans ((mul_le_of_le_one_right (norm_nonneg _) (hE i)).trans (hZ1 _))
    · rw [he]
      exact (h3 v).trans ((mul_le_of_le_one_right (norm_nonneg _) (hE i)).trans (hZ2 _))
  · have he : (fun v => aRep Z c (x, v) r E j) = fun _ => 0 :=
      funext fun v => by rw [aRep_of_ne Z h]; rfl
    refine ⟨he ▸ contDiff_const, fun v => ?_, fun v => ?_⟩
    · rw [aRep_of_ne Z h]; simpa using hD1
    · rw [he]; simpa using hD2

end KineticRiesz.Impl.LaneD.L4PtC1
