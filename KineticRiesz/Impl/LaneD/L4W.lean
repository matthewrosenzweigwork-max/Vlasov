module

public import KineticRiesz.Impl.LaneD.L4Rep
public import KineticRiesz.Impl.LaneD.KinFlowQ
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# lem:local, node L4 step 3c (part 2): the phase `w` and the second flow derivative (lane D)

Source: proof of lem:local, l.9700-9745 (the inverse matrix estimate on the whole interval; `Dw ≈ -(t - r)`).
For a kinetic field `H r p = (p.2, G r p.1)` and backward characteristics `Z` with terminal time `t`:
- `norm_propagator_le`: `‖P u r‖ ≤ exp (K (r - u))` from the propagator identity (Gronwall);
- `norm_D2Z_le`: `‖D(DZ_u) z‖ ≤ Pb S1 (t - u)` from `varTop_duhamel` at order one;
- `norm_Sv_one_le`: the order-one source is `D²G[DX, ·]∘DZ`, of norm `≤ c ‖D²G‖ ‖DZ‖²`;
- `norm_fderiv_slice_add_le`: `‖D_v (Z_u (x, v)).1 + (t - u)‖ ≤ M1 (t - u)³` (KinFlowQ + QREstimate);
- `norm_iteratedFDeriv_slice_le`: velocity slices of the position component cost no norm.
These are BIneq's hypotheses on `w r v = (Z r (x, v)).1`. Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4W

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.VarTop
  KineticRiesz.Impl.LaneD.SrcTop KineticRiesz.Impl.LaneD.KinFlowQ KineticRiesz.Impl.LaneD.QREstimate
  KineticRiesz.Impl.LaneD.L4Rep

section General

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem norm_propagator_le [CompleteSpace B] {A : ℝ → B →L[ℝ] B} {P : ℝ → ℝ → B →L[ℝ] B}
    (hP : Continuous (uncurry P)) (hPi : ∀ u r, P u r = 1 - ∫ s in u..r, (A s).comp (P s r))
    {u0 r K : ℝ} (hK : 0 ≤ K) (hAK : ∀ s ∈ Icc u0 r, ‖A s‖ ≤ K) :
    ∀ u ∈ Icc u0 r, ‖P u r‖ ≤ exp (K * (r - u)) := by
  have hPc : Continuous (fun u => P u r) :=
    hP.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => r))
  have hφ : Continuous (fun u => ‖P u r‖) := continuous_norm.comp hPc
  have hg := gronwall_backward hφ hK (A := 1) (u0 := u0) (t := r) fun u hu => by
    rw [hPi u r]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ContinuousLinearMap.norm_id_le
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hu.2 (ae_of_all _ fun s hs => ?_)
        ((hφ.const_mul K).intervalIntegrable _ _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hAK s ⟨hu.1.trans hs.1.le, hs.2⟩) (norm_nonneg _))
  intro u hu
  simpa using hg u hu

variable [ProperSpace B]

theorem norm_D2Z_le {H Z : ℝ → B → B} (hH : JC H) (hZ : JC Z) {t : ℝ}
    (hvar : ∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z))
    (z : B) {P : ℝ → ℝ → B →L[ℝ] B} (hP : Continuous (uncurry P))
    (hPi : ∀ u r, P u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P s r))
    {u Pb S1 : ℝ} (hut : u ≤ t) (hPb : ∀ r ∈ Icc u t, ‖P u r‖ ≤ Pb)
    (hS : ∀ r ∈ Icc u t, ‖Sv H Z 1 z r‖ ≤ S1) :
    ‖iteratedFDeriv ℝ 1 (fderiv ℝ (Z u)) z‖ ≤ Pb * S1 * (t - u) := by
  have hPb0 : 0 ≤ Pb := (norm_nonneg _).trans (hPb t ⟨hut, le_rfl⟩)
  have hS0 : 0 ≤ S1 := (norm_nonneg (Sv H Z 1 z t)).trans (hS t ⟨hut, le_rfl⟩)
  have htu : 0 ≤ t - u := sub_nonneg.2 hut
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun e => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hd : (iteratedFDeriv ℝ 1 (fderiv ℝ (Z u)) z e) w =
      -∫ r in u..t, P u r ((Sv H Z 1 z r e) w) :=
    varTop_duhamel hH hZ hvar 0 z hP hPi e w (u0 := u) u ⟨le_rfl, hut⟩
  rw [hd, norm_neg]
  have hb : ∀ r ∈ uIoc u t, ‖P u r ((Sv H Z 1 z r e) w)‖ ≤ Pb * S1 * (∏ i, ‖e i‖) * ‖w‖ := by
    intro r hr
    rw [uIoc_of_le hut] at hr
    have hr' : r ∈ Icc u t := ⟨hr.1.le, hr.2⟩
    calc ‖P u r ((Sv H Z 1 z r e) w)‖ ≤ ‖P u r‖ * ‖(Sv H Z 1 z r e) w‖ :=
          (P u r).le_opNorm _
      _ ≤ Pb * (S1 * (∏ i, ‖e i‖) * ‖w‖) := by
          refine mul_le_mul (hPb r hr') ?_ (norm_nonneg _) hPb0
          refine ((Sv H Z 1 z r e).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact ((Sv H Z 1 z r).le_opNorm e).trans
            (mul_le_mul_of_nonneg_right (hS r hr') (Finset.prod_nonneg fun i _ => norm_nonneg _))
      _ = Pb * S1 * (∏ i, ‖e i‖) * ‖w‖ := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [abs_of_nonneg htu]
  ring

end General

variable {d : ℕ}

theorem fderiv_kinField_eq {G : Pos d → Pos d} (hG : Differentiable ℝ G) (p : Phase d) :
    fderiv ℝ (fun p : Phase d => (p.2, G p.1)) p = kinD 1 (fderiv ℝ G p.1) := by
  rw [fderiv_kin hG p]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [kinD_apply, add_apply, kinJ_apply, one_smul]
  simp [kinC0]

theorem norm_kinJ_apply_le (N : Pos d →L[ℝ] Pos d) (q : Phase d) : ‖kinJ d N q‖ ≤ ‖N‖ * ‖q‖ := by
  rw [kinJ_apply]
  have h0 : ‖((0 : Pos d), N q.1)‖ = ‖N q.1‖ := by simp [Prod.norm_def]
  rw [h0]
  exact (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))

theorem norm_Sv_one_le {H Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} (hH : JC H) (hZ : JC Z)
    (hHG : ∀ r p, H r p = (p.2, G r p.1)) (z : Phase d) (r : ℝ) :
    ‖Sv H Z 1 z r‖ ≤ ‖iteratedFDeriv ℝ 2 (G r) (Z r z).1‖ * ‖fderiv ℝ (Z r) z‖ ^ 2 := by
  have hG : JC G := jc_of_kin hH hHG
  have h0 := norm_Sv_sub_le hH hZ 0 z r
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero] at h0
  have he : Sv H Z 1 z r = ((ContinuousLinearMap.compL ℝ (Phase d) (Phase d) (Phase d)).flip
      (fderiv ℝ (Z r) z)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ 1 (fun y => fderiv ℝ (H r) (Z r y)) z) :=
    sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  have hHr : H r = fun p : Phase d => (p.2, G r p.1) := funext (hHG r)
  have hGd : Differentiable ℝ (G r) := (hG.1 r).differentiable (by simp)
  have hDH : (fun y => fderiv ℝ (H r) (Z r y)) =
      fun y => kinC0 d + kinJ d ((fun y => fderiv ℝ (G r) (Z r y).1) y) := by
    funext y
    rw [hHr, fderiv_kin hGd]
  have hXs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => (Z r y).1) := contDiff_fst.comp (hZ.1 r)
  have hDG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ (G r) (Z r y).1) :=
    ((JC.fderiv hG).1 r).comp hXs
  have hXd : HasFDerivAt (fun y => (Z r y).1)
      ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (fderiv ℝ (Z r) z)) z :=
    (((hZ.1 r).differentiable (by simp)) z).hasFDerivAt.fst
  have hX1 : ‖fderiv ℝ (fun y => (Z r y).1) z‖ ≤ ‖fderiv ℝ (Z r) z‖ := by
    rw [hXd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ (Pos d) (Pos d))
  have hDGd : DifferentiableAt ℝ (fderiv ℝ (G r)) (Z r z).1 :=
    (((JC.fderiv hG).1 r).differentiable (by simp)) _
  have hchain : fderiv ℝ (fun y => fderiv ℝ (G r) (Z r y).1) z =
      (fderiv ℝ (fderiv ℝ (G r)) (Z r z).1).comp (fderiv ℝ (fun y => (Z r y).1) z) :=
    fderiv_comp (g := fderiv ℝ (G r)) (f := fun y => (Z r y).1) z hDGd hXd.differentiableAt
  have h2G : ‖fderiv ℝ (fderiv ℝ (G r)) (Z r z).1‖ = ‖iteratedFDeriv ℝ 2 (G r) (Z r z).1‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  set Dg := iteratedFDeriv ℝ 1 (fun y => fderiv ℝ (G r) (Z r y).1) z with hDg
  have hDgn : ‖Dg‖ ≤ ‖iteratedFDeriv ℝ 2 (G r) (Z r z).1‖ * ‖fderiv ℝ (Z r) z‖ := by
    rw [hDg, norm_iteratedFDeriv_one, hchain, ← h2G]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hX1 (norm_nonneg _))
  have hM : iteratedFDeriv ℝ 1 (fun y => fderiv ℝ (H r) (Z r y)) z =
      (kinJ d).compContinuousMultilinearMap Dg := by
    rw [hDH, iteratedFDeriv_const_add_clm (kinC0 d) (kinJ d) hDG one_ne_zero z]
  have hev : ∀ (e : Fin 1 → Phase d) (w : Phase d),
      (Sv H Z 1 z r e) w = kinJ d (Dg e) (fderiv ℝ (Z r) z w) := fun e w => by
    rw [he, hM]
    rfl
  have hc : 0 ≤ ‖iteratedFDeriv ℝ 2 (G r) (Z r z).1‖ * ‖fderiv ℝ (Z r) z‖ ^ 2 := by positivity
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun e => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [hev]
  refine (norm_kinJ_apply_le _ _).trans ?_
  have h1 : ‖Dg e‖ ≤ ‖iteratedFDeriv ℝ 2 (G r) (Z r z).1‖ * ‖fderiv ℝ (Z r) z‖ * ∏ i, ‖e i‖ :=
    (Dg.le_opNorm e).trans (mul_le_mul_of_nonneg_right hDgn (Finset.prod_nonneg fun i _ => norm_nonneg _))
  have h2 : ‖fderiv ℝ (Z r) z w‖ ≤ ‖fderiv ℝ (Z r) z‖ * ‖w‖ := (fderiv ℝ (Z r) z).le_opNorm w
  calc ‖Dg e‖ * ‖fderiv ℝ (Z r) z w‖ ≤
        (‖iteratedFDeriv ℝ 2 (G r) (Z r z).1‖ * ‖fderiv ℝ (Z r) z‖ * ∏ i, ‖e i‖) *
          (‖fderiv ℝ (Z r) z‖ * ‖w‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem norm_iteratedFDeriv_slice_le {g : Phase d → Phase d} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (n : ℕ) (x v : Pos d) :
    ‖iteratedFDeriv ℝ n (fun w => (g (x, w)).1) v‖ ≤ ‖iteratedFDeriv ℝ n g (x, v)‖ := by
  set g' : Phase d → Phase d := fun q => g ((x, 0) + q) with hg'
  have hg's : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g' := hg.comp (contDiff_const.add contDiff_id)
  have he : (fun w => (g (x, w)).1) = (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) ∘
      (g' ∘ (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) := by
    funext w
    simp [hg']
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g' ∘ (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) :=
    hg's.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)).contDiff
  rw [he]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hc.contDiffAt (le_top_nat n)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ (Pos d) (Pos d))).trans ?_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hg's v (le_top_nat n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin n, ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ (Pos d) (Pos d)
  refine (mul_le_of_le_one_right (norm_nonneg _) hp).trans (le_of_eq ?_)
  rw [hg', iteratedFDeriv_comp_add_left]
  simp

theorem hasFDerivAt_slice {g : Phase d → Phase d} (hg : Differentiable ℝ g) (x v : Pos d) :
    HasFDerivAt (fun w => (g (x, w)).1) ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      ((fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))) v :=
  ((hg (x, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)).fst

theorem norm_fderiv_slice_add_le {H Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} (hH : JC H)
    (hZ : JC Z) (hHG : ∀ r p, H r p = (p.2, G r p.1)) {t : ℝ}
    (hvar : ∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z))
    {u M1 : ℝ} (hut : u ≤ t) (hM1 : 0 ≤ M1) (hsmall : M1 * (t - u) ^ 2 ≤ 1 / 2) (x v : Pos d)
    (hN : ∀ r ∈ Icc u t, ‖fderiv ℝ (G r) (Z r (x, v)).1‖ ≤ M1) :
    ‖fderiv ℝ (fun w => (Z u (x, w)).1) v + (t - u) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤
      M1 * (t - u) ^ 3 := by
  have hG : JC G := jc_of_kin hH hHG
  set z : Phase d := (x, v) with hz
  set Gm : ℝ → Phase d →L[ℝ] Phase d := fun r => fderiv ℝ (Z r) z with hGm
  set N : ℝ → Pos d →L[ℝ] Pos d := fun r => fderiv ℝ (G r) (Z r z).1 with hNd
  have hZz : Continuous (fun r => Z r z) :=
    hZ.continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => z))
  have hGc : Continuous Gm :=
    (JC.fderiv hZ).continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => z))
  have hNc : Continuous N :=
    (JC.fderiv hG).continuous.comp (continuous_id.prodMk (continuous_fst.comp hZz))
  have hDH : ∀ r p, fderiv ℝ (H r) p = kinD 1 (fderiv ℝ (G r) p.1) := fun r p => by
    rw [show H r = fun p : Phase d => (p.2, G r p.1) from funext (hHG r)]
    exact fderiv_kinField_eq ((hG.1 r).differentiable (by simp)) p
  have hGeq : ∀ u, Gm u = 1 - ∫ r in u..t, (kinD 1 (N r)).comp (Gm r) := fun u => by
    simp only [hGm, hNd]
    rw [hvar u z]
    simp only [hDH]
  set Q : ℝ → Pos d →L[ℝ] Pos d := fun r => (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    ((Gm r).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) with hQ
  have hQc : Continuous Q := by
    simp only [hQ]
    fun_prop
  have hQid : ∀ r ∈ Icc u t, Q r = -((t - r) • (1 : Pos d →L[ℝ] Pos d)) +
      (1 : ℝ) • ∫ s in r..t, (s - r) • ((N s).comp (Q s)) := fun r _ =>
    Q_identity hNc hGc hGeq r
  have hb := (norm_Q_le (lam := 1) hut hM1 (by simpa using hsmall) hQc.continuousOn hN hQid).2
  have hQu : fderiv ℝ (fun w => (Z u (x, w)).1) v = Q u :=
    (hasFDerivAt_slice ((hZ.1 u).differentiable (by simp)) x v).fderiv
  rw [hQu]
  have h1 : (1 : Pos d →L[ℝ] Pos d) = ContinuousLinearMap.id ℝ (Pos d) := rfl
  rw [← h1]
  simpa using hb

end KineticRiesz.Impl.LaneD.L4W
