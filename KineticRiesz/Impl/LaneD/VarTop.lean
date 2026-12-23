module

public import KineticRiesz.Impl.LaneD.FlowDeriv
public import KineticRiesz.Impl.LaneD.Duhamel
public import KineticRiesz.Impl.LaneD.FdBSplit

/-!
# lem:local, node L2 (B-bound, part b): the top-order variation equation and its Duhamel form (lane D)

Source: proof of lem:local, l.9636-9672 (the order-`m` system along `Z_{r,t}` with the terms
`|η| = |β| = m`, solved by variation of constants with the propagator `U`). Route RD-L2 (PRD-28).

For the backward flow `Z` with `DZ_u = 1 - ∫_u^t Gi_r dr`, `Gi_r = DH_r(Z_r) ∘ DZ_r` (FlowDeriv's
hypothesis), `n = k + 1`, fixed `z`, `e : Fin n → B`, `w : B`:

* `Sv r := D^n Gi_r z - (DH_r(Z_r z) ∘ ·) ∘ D^n(DZ_r) z` (the source of the top-order equation);
* `varTop_duhamel`: `(D^n(DZ_u) z e) w = -∫_u^t P(u, r) ((Sv r e) w) dr` on `[u₀, t]`, for any propagator `P`
  with `P u r = 1 - ∫_u^r DH_s(Z_s z) ∘ P(s, r) ds` (TwoTime.propagator_eq);
* `norm_Sv_sub_le`: `Sv r` equals `(· ∘ DZ_r z) ∘ D^n(DH_r ∘ Z_r) z` (the term carrying `D^{n+1} H_r`,
  split further by `FdBSplit.norm_iteratedFDeriv_comp_sub_top_le`) up to a remainder with mixed orders
  `1 ≤ i ≤ n - 1` only.

Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Function

namespace KineticRiesz.Impl.LaneD.VarTop

open KineticRiesz.Impl.LaneD.ParamInt KineticRiesz.Impl.LaneD.JointCont
  KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.Duhamel KineticRiesz.Impl.LaneD.FdBSplit

/-- Joint continuity of `(L, M) ↦ L ∘ M` for a linear map after a multilinear map (generic index type,
to avoid the `Fin`-specialised norm instance). -/
theorem continuous_compCMM {X : Type*} [TopologicalSpace X] {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {G G' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {L : X → G →L[ℝ] G'} {M : X → ContinuousMultilinearMap ℝ E G}
    (hL : Continuous L) (hM : Continuous M) :
    Continuous (fun x => (L x).compContinuousMultilinearMap (M x)) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ E G G').continuous₂.comp (hL.prodMk hM)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]

/-- The source of the top-order equation. -/
noncomputable def Sv (H Z : ℝ → B → B) (n : ℕ) (z : B) (r : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => B) (B →L[ℝ] B) :=
  iteratedFDeriv ℝ n (fun y => (fderiv ℝ (H r) (Z r y)).comp (fderiv ℝ (Z r) y)) z -
    (ContinuousLinearMap.compL ℝ B B B (fderiv ℝ (H r) (Z r z))).compContinuousMultilinearMap
      (iteratedFDeriv ℝ n (fderiv ℝ (Z r)) z)

/-- Top-order variation equation in Duhamel form. -/
theorem varTop_duhamel {H Z : ℝ → B → B} (hH : JC H) (hZ : JC Z) {t : ℝ}
    (hvar : ∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z))
    (k : ℕ) (z : B) {P : ℝ → ℝ → B →L[ℝ] B} (hP : Continuous (uncurry P))
    (hPi : ∀ u r, P u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P s r))
    (e : Fin (k + 1) → B) (w : B) {u0 : ℝ} :
    ∀ u ∈ Icc u0 t, (iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z u)) z e) w =
      -∫ r in u..t, P u r ((Sv H Z (k + 1) z r e) w) := by
  set Gi : ℝ → B → (B →L[ℝ] B) :=
    fun r y => (fderiv ℝ (H r) (Z r y)).comp (fderiv ℝ (Z r) y) with hGi
  have hG : JC Gi := jc_varIntegrand hH hZ
  set evL : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => B) (B →L[ℝ] B) →L[ℝ] B :=
    (ContinuousLinearMap.apply ℝ B w).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => B)
      (B →L[ℝ] B) e) with hevL
  have hevL_apply : ∀ M, evL M = (M e) w := fun M => rfl
  -- continuity facts
  have hDn : Continuous (fun r => iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z r)) z) :=
    (hZ.fderiv.2 (k + 1)).comp (continuous_id.prodMk continuous_const)
  have hGn : Continuous (fun r => iteratedFDeriv ℝ (k + 1) (Gi r) z) :=
    (hG.2 (k + 1)).comp (continuous_id.prodMk continuous_const)
  have hA : Continuous (fun s => fderiv ℝ (H s) (Z s z)) :=
    hH.fderiv.continuous.comp (continuous_id.prodMk
      (hZ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hAn : Continuous (fun r => (ContinuousLinearMap.compL ℝ B B B
      (fderiv ℝ (H r) (Z r z))).compContinuousMultilinearMap
        (iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z r)) z)) :=
    continuous_compCMM ((ContinuousLinearMap.compL ℝ B B B).continuous.comp hA) hDn
  have hSv : Continuous (fun r => Sv H Z (k + 1) z r) := hGn.sub hAn
  set W' : ℝ → B := fun u => (iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z u)) z e) w with hW'
  have hW'c : Continuous W' := evL.continuous.comp hDn
  set S : ℝ → B := fun r => (Sv H Z (k + 1) z r e) w with hS
  have hSc : Continuous S := evL.continuous.comp hSv
  -- the integrated top-order equation
  have hW : ∀ u, W' u = -∫ r in u..t, (fderiv ℝ (H r) (Z r z) (W' r) + S r) := by
    intro u
    have hI : (fun y => ∫ r in u..t, Gi r y) = fun y => 1 - fderiv ℝ (Z u) y := by
      funext y; rw [hvar u y]; abel
    have hIc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ∫ r in u..t, Gi r y) := by
      rw [hI]; exact contDiff_const.sub ((hZ.1 u).fderiv_right le_rfl)
    have hfd : fderiv ℝ (Z u) = (fun _ => (1 : B →L[ℝ] B)) - fun y => ∫ r in u..t, Gi r y := by
      funext y; simp only [Pi.sub_apply]; exact hvar u y
    have hDW : iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z u)) z = -∫ r in u..t, iteratedFDeriv ℝ (k + 1) (Gi r) z := by
      rw [hfd, iteratedFDeriv_sub_apply contDiffAt_const (hIc.contDiffAt.of_le (le_top_nat (k + 1))),
        iteratedFDeriv_const_of_ne (by omega), iteratedFDeriv_integral_param u t (k + 1) hG.1 hG.2]
      simp
    have hsplit : ∀ r, iteratedFDeriv ℝ (k + 1) (Gi r) z =
        (ContinuousLinearMap.compL ℝ B B B (fderiv ℝ (H r) (Z r z))).compContinuousMultilinearMap
          (iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z r)) z) + Sv H Z (k + 1) z r := fun r => by
      simp only [Sv, hGi]; abel
    have hev : ∀ r, evL (iteratedFDeriv ℝ (k + 1) (Gi r) z) = fderiv ℝ (H r) (Z r z) (W' r) + S r := by
      intro r
      rw [hsplit r, map_add]
      rfl
    calc W' u = evL (iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z u)) z) := rfl
      _ = -∫ r in u..t, evL (iteratedFDeriv ℝ (k + 1) (Gi r) z) := by
          rw [hDW, map_neg, ← evL.intervalIntegral_comp_comm (hGn.intervalIntegrable _ _)]
      _ = -∫ r in u..t, (fderiv ℝ (H r) (Z r z) (W' r) + S r) := by simp_rw [hev]
  exact duhamel (A := fun s => fderiv ℝ (H s) (Z s z)) hA hP hSc hW'c hPi hW

omit [ProperSpace B] in
/-- `Sv` is the term carrying `D^n(DH_r ∘ Z_r)` up to a remainder with mixed orders only. -/
theorem norm_Sv_sub_le {H Z : ℝ → B → B} (hH : JC H) (hZ : JC Z) (k : ℕ) (z : B) (r : ℝ) :
    ‖Sv H Z (k + 1) z r -
        ((ContinuousLinearMap.compL ℝ B B B).flip (fderiv ℝ (Z r) z)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ (k + 1) (fun y => fderiv ℝ (H r) (Z r y)) z)‖ ≤
      ‖ContinuousLinearMap.compL ℝ B B B‖ * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ := by
  have ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ (H r) (Z r y)) :=
    ((hH.1 r).fderiv_right le_rfl).comp (hZ.1 r)
  have hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (Z r)) := (hZ.1 r).fderiv_right le_rfl
  have h := norm_iteratedFDeriv_bilinear_sub_sub_le (ContinuousLinearMap.compL ℝ B B B) ha hb k z
  exact h

omit [ProperSpace B] in
/-- `r ↦ Sv H Z n z r` is continuous (added for L4 step 2). -/
theorem continuous_Sv {H Z : ℝ → B → B} (hH : JC H) (hZ : JC Z) (n : ℕ) (z : B) :
    Continuous (fun r => Sv H Z n z r) := by
  have hDn : Continuous (fun r => iteratedFDeriv ℝ n (fderiv ℝ (Z r)) z) :=
    (hZ.fderiv.2 n).comp (continuous_id.prodMk continuous_const)
  have hGn : Continuous (fun r => iteratedFDeriv ℝ n
      (fun y => (fderiv ℝ (H r) (Z r y)).comp (fderiv ℝ (Z r) y)) z) :=
    ((jc_varIntegrand hH hZ).2 n).comp (continuous_id.prodMk continuous_const)
  have hA : Continuous (fun s => fderiv ℝ (H s) (Z s z)) :=
    hH.fderiv.continuous.comp (continuous_id.prodMk
      (hZ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hAn : Continuous (fun r => (ContinuousLinearMap.compL ℝ B B B
      (fderiv ℝ (H r) (Z r z))).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n (fderiv ℝ (Z r)) z)) :=
    continuous_compCMM ((ContinuousLinearMap.compL ℝ B B B).continuous.comp hA) hDn
  exact hGn.sub hAn

end KineticRiesz.Impl.LaneD.VarTop
