module

public import KineticRiesz.Impl.LaneC.ShiftsUD

/-!
# S4 (eq:ED, l.1986-2020), E1: per-time bounds of `B` and `|E| ≤ C N^{-δ/4}`

With `H = h` and `G_i(w) = H + (N-1)⁻¹ Σ_k g(z_i(w), z_k(w))` (l.2003-2008), the source bound
`h|B(w)| + Σ_k (h|∂_{x_k}B(w)| + |∂_{v_k}B(w)|) ≤ C G_i(w)` is `Bpt_le`: `h|K♮| ≤ C g` (eq:g) and
`h|m_w| ≤ ∫ f_w h|K♮| ≤ C ∫ g f_w ≤ C h` (eq:J), plus the block bounds of `ShiftsUDDer`.
`∫_u^t G_i ≤ C N^{-δ/4}` on the good event is `maj_int_le`. Finally
`|E(u)| ≤ ∫_u^t |∂_vX_{u,w}| |B(w)| ≤ C_q ∫_u^t h|B(w)| ≤ C N^{-δ/4}` (l.2017) is `Eshift_norm_le`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal

variable {d : ℕ}

section EVal

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- `H|L♮_u(z,z')| ≤ C (g(z,z') + H)`: `H|K♮| ≤ C g` and the centring term through `∫ g f_u ≤ C H`. -/
theorem Lsharp_hnorm_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e)
    (hr₀ : 0 < r₀) (hw : IsAdmissibleWeight w) (hf : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ u ∈ Icc (0 : ℝ) T, ∀ z z' : Phase d,
      H * ‖Lsharp K χ r₀ M N δ H (alpha d e) (f u) z z'‖ ≤
        C * (gMaj N δ H (alpha d e) M r₀ z z' + H) := by
  obtain ⟨C1, hC1, hp⟩ := KD1_blk_le (α := alpha d e) hd hs hKreg hK hχ hαs hr₀
  obtain ⟨C2, hC2, hcl⟩ := gMaj_clauses hd hw e hf
  refine ⟨C1 * (1 + C2), by positivity, fun κ K₀ δ N H M hR u hu z z' => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  obtain ⟨-, -, hgi, -, -, hle⟩ := hcl κ K₀ r₀ δ N H M hR u
  have hK1 : ∀ y y' : Phase d, H * ‖Ksharp K χ r₀ M N δ H (alpha d e) y y'‖ ≤
      C1 * gMaj N δ H (alpha d e) M r₀ y y' := fun y y' => by
    have h := hp N δ H M hN hH hM y y'
    have := blkN_nonneg hH.le (KD1 K χ r₀ M N δ H (alpha d e) y y')
    linarith
  have hmean : H * ‖∫ y, f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y‖ ≤ C1 * (C2 * H) := by
    have h1 : H * ‖∫ y, f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y‖ ≤
        ∫ y, H * ‖f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y‖ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hH.le
    refine h1.trans ?_
    have h2 : ∫ y, H * ‖f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y‖ ≤
        ∫ y, C1 * (gMaj N δ H (alpha d e) M r₀ z y * f u y) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
        ((hgi u hu z).const_mul C1) (ae_of_all _ fun y => ?_)
      simp only
      rw [norm_smul, Real.norm_of_nonneg (hf.nonneg u hu y)]
      calc H * (f u y * ‖Ksharp K χ r₀ M N δ H (alpha d e) z y‖)
          = f u y * (H * ‖Ksharp K χ r₀ M N δ H (alpha d e) z y‖) := by ring
        _ ≤ f u y * (C1 * gMaj N δ H (alpha d e) M r₀ z y) :=
          mul_le_mul_of_nonneg_left (hK1 z y) (hf.nonneg u hu y)
        _ = C1 * (gMaj N δ H (alpha d e) M r₀ z y * f u y) := by ring
    refine h2.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hle u hu z) hC1.le
  have hg0 := gMaj_nonneg hN hH.le hM (d := d) (δ := δ) (α := alpha d e) (r₀ := r₀) z z'
  unfold Lsharp
  have h3 := norm_sub_le (Ksharp K χ r₀ M N δ H (alpha d e) z z')
    (∫ y, f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y)
  have h4 := hK1 z z'
  calc H * ‖Ksharp K χ r₀ M N δ H (alpha d e) z z' -
        ∫ y, f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y‖
      ≤ H * ‖Ksharp K χ r₀ M N δ H (alpha d e) z z'‖ +
        H * ‖∫ y, f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h3 hH.le
    _ ≤ C1 * gMaj N δ H (alpha d e) M r₀ z z' + C1 * (C2 * H) := add_le_add h4 hmean
    _ ≤ C1 * (1 + C2) * (gMaj N δ H (alpha d e) M r₀ z z' + H) := by
        nlinarith [mul_nonneg hC1.le hH.le, mul_nonneg (mul_nonneg hC1.le hC2.le) hg0]

/-- `H|B(r)| ≤ (N-1)⁻¹ Σ_{m∈src} C (g(z_i(r), z_m(r)) + H)` from the per-pair bound. -/
theorem Bfield_hnorm_le_of {r₀ M δ H α C : ℝ} (hH : 0 ≤ H) {N : ℕ} (hN1 : 1 < (N : ℝ))
    (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t r : ℝ) (hC : 0 ≤ C)
    (hg0 : ∀ z z' : Phase d, 0 ≤ gMaj N δ H α M r₀ z z')
    (hL : ∀ z z' : Phase d, H * ‖Lsharp K χ r₀ M N δ H α (f r) z z'‖ ≤
      C * (gMaj N δ H α M r₀ z z' + H)) :
    H * ‖Bfield K χ r₀ M δ H α f Zf src Z i j t r‖ ≤ ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
      C * (gMaj N δ H α M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)) + H) := by
  have hN : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  unfold Bfield
  rw [norm_smul, Real.norm_of_nonneg hN, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hN
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hH).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun m _ => hL _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => ?_
  exact mul_nonneg hC (add_nonneg (hg0 _ _) hH)

/-- **Per-time bound (l.2005-2008).** `H|B(r)| + Σ_k (H‖∂_{x_k}B(r)‖ + ‖∂_{v_k}B(r)‖)` is at most
`(N-1)⁻¹ Σ_{m∈src} (2 C g(z_i(r), z_m(r)) + C H)`, for every configuration and `|r - t| ≤ H`. -/
theorem Bpt_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ H M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T, |r - t| ≤ H →
      ∀ (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N),
      H * ‖Bfield K χ r₀ M δ H (alpha d e) f Zf src Z i j t r‖ +
        ∑ k, blkN H (fderiv ℝ (fun p : Phase d =>
          Bfield K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z k p) i j t r) (Z k)) ≤
      ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * C *
        gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)) + C * H) := by
  obtain ⟨Cb, hCb, hblk⟩ := flow_blk_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨C1, hC1, hK1⟩ := KD1_blk_le (α := alpha d e) hd hs hK2 hKb hχ hαs hr₀
  obtain ⟨Cm, hCm, hmean⟩ := mean_blk_le hd hs hK2 hKb hχ hαs hr₀ hw hf₀ hsol
  obtain ⟨CL, hCL, hL⟩ := Lsharp_hnorm_le hd hs hK2 hKb hχ hαs hr₀ hw hsol
  obtain ⟨hDf, -, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cb * C1 + CL + Cb * Cm + 1, by positivity,
    fun κ K₀ δ H M N hκ hR t ht r hrT hrt src Z i j => ?_⟩
  obtain ⟨hN2, hM, hH, -, hH1, -, -, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) < N := by linarith
  have hg0 : ∀ z z' : Phase d, 0 ≤ gMaj N δ H (alpha d e) M r₀ z z' := fun z z' =>
    gMaj_nonneg hN0 hH.le hM z z'
  have hK1' : ∀ z z' : Phase d, blkN H (KD1 K χ r₀ M N δ H (alpha d e) z z') ≤
      C1 * gMaj N δ H (alpha d e) M r₀ z z' := fun z z' => by
    have := hK1 N δ H M hN0 hH hM z z'
    have := norm_nonneg (Ksharp K χ r₀ M N δ H (alpha d e) z z')
    nlinarith
  obtain ⟨hmd, hmb⟩ := hmean κ K₀ δ N H M hR r hrT (flowAt Zf r t (Z i))
  have hsum := sum_blk_le i src (fun k => blkN H (fderiv ℝ (fun p : Phase d =>
      Bfield K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z k p) i j t r) (Z k)))
    (fun m => gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)))
    (inv_nonneg.2 (by linarith))
    (Bupd_blk_self hχ hK2 hr₀ hM hH.le hDf hN1 src Z i j t r hCb hC1.le hCm.le
      (fun D => hblk H hH.le hH1 r hrT t ht hrt (Z i) D) hK1' hg0 hmd hmb)
    (fun k hki => Bupd_blk_ne hχ hK2 hr₀ hM hH.le hDf hN1 src Z i j k hki t r hCb hC1.le
      (fun D => hblk H hH.le hH1 r hrT t ht hrt (Z k) D) hK1' hg0)
    (fun m => mul_nonneg hCb (mul_nonneg hC1.le (hg0 _ _)))
  have hB := Bfield_hnorm_le_of (Zf := Zf) hH.le hN1 src Z i j t r hCL.le hg0
    (hL κ K₀ δ N H M hR r hrT)
  have hc : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  refine (add_le_add hB hsum).trans ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) hc
  have hg := hg0 (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m))
  nlinarith [mul_nonneg (mul_nonneg hCb hC1.le) hg, mul_nonneg hCL.le hg,
    mul_nonneg (mul_nonneg hCb hCm.le) hg, mul_nonneg (mul_nonneg hCb hC1.le) hH.le,
    mul_nonneg (mul_nonneg hCb hCm.le) hH.le, mul_nonneg hCL.le hH.le]

/-- `∫_u^t G_i ≤ C N^{-δ/4}` on the good event, for `u ∈ [t₀, t]` (l.2008). -/
theorem maj_int_le {e r₀ δ H M a C : ℝ} {N : ℕ} (src : Finset (Fin N)) (Z : Config d N)
    (i : Fin N) {t u : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hH : 0 ≤ H) (hN2 : 2 ≤ (N : ℝ))
    (ha : a ≤ 2) (hHx : H ^ 2 ≤ (N : ℝ) ^ (-(δ / 4)))
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    (hu : u ∈ Icc (max (t - H) 0) t) (hG : GoodEvent a e r₀ δ H M Zf t src Z) :
    ∫ w in u..t, ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * C *
        gMaj N δ H (alpha d e) M r₀ (flowAt Zf w t (Z i)) (flowAt Zf w t (Z m)) + C * H) ≤
      1 * (4 * C + 2 * C) * (N : ℝ) ^ (-(δ / 4)) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hzc : ∀ y : Phase d, Continuous fun r : ℝ => flowAt Zf r t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hGk : ∀ k, Continuous fun r =>
      gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)) := fun k =>
    continuous_gMaj_comp hM (hzc (Z i)) (hzc (Z k))
  have hut : u ≤ t := hu.2
  have htu : t - u ≤ H := by linarith [hu.1, le_max_left (t - H) 0]
  have e1 : ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, (∫ r in u..t,
      gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k))) ≤
      a * (N : ℝ) ^ (-(δ / 4)) := by
    refine le_trans ?_ (hG.1 (Z i))
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
      (inv_nonneg.2 (by linarith))
    exact intervalIntegral.integral_mono_interval hu.1 hut le_rfl
      (ae_of_all _ fun r => gMaj_nonneg hN0 hH hM _ _) ((hGk k).intervalIntegrable _ _)
  exact integral_total_le src _ hGk zero_le_one hC hC hut htu hH hN2 ha
    (Real.rpow_nonneg hN0.le _) hHx e1

/-- `‖∂_vX_{u,w}(z)‖ ≤ C_q |u - w|` in terms of `velJacAt`. -/
theorem velJacAt_norm_le {Cq u w' : ℝ} (z : Phase d)
    (hq : ‖LemFieldderAux.blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))
      (fderiv ℝ (flowAt Zf u w') z)‖ ≤ Cq * |u - w'|) :
    ‖LemFieldderAux.velJacAt Zf u w' z‖ ≤ Cq * |u - w'| := by
  rw [LemFieldderAux.blkL_apply] at hq
  exact hq

/-- **E1 (l.2017).** On the good event (with `H = h`), `|E_i^{ij}(u)| ≤ C N^{-δ/4}` for
`u ∈ [t₀, t]`. -/
theorem Eshift_norm_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ a ≤ (2 : ℝ), ∀ Z : Config d N,
      GoodEvent a e r₀ δ h M Zf t src Z → ∀ i j : Fin N, ∀ u ∈ Icc (max (t - h) 0) t,
      ‖Eshift K χ r₀ M δ h (alpha d e) f Zf src Z i j t u‖ ≤ C * (N : ℝ) ^ (-(δ / 4)) := by
  obtain ⟨CB, hCB, hpt⟩ := Bpt_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨Cq, hCq, hq⟩ := LemFieldderAux.flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cq * (1 * (4 * CB + 2 * CB)) + 1, by positivity,
    fun κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu => ?_⟩
  obtain ⟨hN2, hM, hh, -, hh1, -, hh2, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hut : u ≤ t := hu.2
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have htu : t - u ≤ h := by linarith [hu.1, le_max_left (t - h) 0]
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  rw [LemFieldderAux.Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ h (alpha d e) src Z i j t u,
    norm_neg]
  have hzc : ∀ y : Phase d, Continuous fun r : ℝ => flowAt Zf r t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  set Gm : ℝ → ℝ := fun w' => ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * CB *
      gMaj N δ h (alpha d e) M r₀ (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z m)) + CB * h)
    with hGm
  have hGc : Continuous Gm := by
    refine continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)
    have := continuous_gMaj_comp (N := N) (δ := δ) (H := h) (α := alpha d e) (r₀ := r₀) hM
      (hzc (Z i)) (hzc (Z m))
    fun_prop
  have hptw : ∀ w' ∈ Ioc u t, ‖LemFieldderAux.velJacAt Zf u w' (flowAt Zf w' t (Z i))
      (Bfield K χ r₀ M δ h (alpha d e) f Zf src Z i j t w')‖ ≤ Cq * Gm w' := by
    intro w' hw'
    have hwT : w' ∈ Icc (0 : ℝ) T := ⟨hu0.trans hw'.1.le, hw'.2.trans ht.2⟩
    have hwt : |w' - t| ≤ h := by
      rw [abs_le]; constructor <;> linarith [hw'.1, hw'.2]
    have huw : |u - w'| ≤ h := by
      rw [abs_le]; constructor <;> linarith [hw'.1, hw'.2]
    have hP := velJacAt_norm_le (Zf := Zf) (flowAt Zf w' t (Z i))
      (hq u huT w' hwT (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z i))).1
    have hb := hpt κ K₀ δ h M N hκ hR t ht w' hwT hwt src Z i j
    have hs0 : 0 ≤ ∑ k, blkN h (fderiv ℝ (fun p : Phase d =>
        Bfield K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z k p) i j t w') (Z k)) :=
      Finset.sum_nonneg fun k _ => blkN_nonneg hh.le _
    have hBn := norm_nonneg (Bfield K χ r₀ M δ h (alpha d e) f Zf src Z i j t w')
    refine ((LemFieldderAux.velJacAt Zf u w' (flowAt Zf w' t (Z i))).le_opNorm _).trans ?_
    calc ‖LemFieldderAux.velJacAt Zf u w' (flowAt Zf w' t (Z i))‖ *
          ‖Bfield K χ r₀ M δ h (alpha d e) f Zf src Z i j t w'‖
        ≤ (Cq * h) * ‖Bfield K χ r₀ M δ h (alpha d e) f Zf src Z i j t w'‖ :=
          mul_le_mul_of_nonneg_right (hP.trans (mul_le_mul_of_nonneg_left huw hCq)) hBn
      _ ≤ Cq * Gm w' := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simp only [hGm]; linarith) hCq
  calc ‖∫ w' in u..t, LemFieldderAux.velJacAt Zf u w' (flowAt Zf w' t (Z i))
        (Bfield K χ r₀ M δ h (alpha d e) f Zf src Z i j t w')‖
      ≤ ∫ w' in u..t, Cq * Gm w' :=
        intervalIntegral.norm_integral_le_of_norm_le hut (ae_of_all _ hptw)
          ((hGc.const_smul Cq).intervalIntegrable _ _)
    _ = Cq * ∫ w' in u..t, Gm w' := intervalIntegral.integral_const_mul _ _
    _ ≤ Cq * (1 * (4 * CB + 2 * CB) * (N : ℝ) ^ (-(δ / 4))) :=
        mul_le_mul_of_nonneg_left (maj_int_le src Z i hCB.le hM hh.le hN2 ha hh2 hfc hu hG) hCq
    _ ≤ (Cq * (1 * (4 * CB + 2 * CB)) + 1) * (N : ℝ) ^ (-(δ / 4)) := by
        have := Real.rpow_nonneg hN0.le (-(δ / 4)); nlinarith

end EVal

end KineticRiesz.Impl.LaneC.ShiftsAux
