module

public import KineticRiesz.Impl.LaneC.ShiftsUDDer

/-!
# S3 (eq:UD, l.1959-1984): `shift_UD`

`U_i^{ij} = ∫_{t₀}^t (1-(t-r)/H) B_i^{ij}(r) dr` is differentiable in each `z_k`. Its derivative is
the time integral of the derivatives of `B` (`IsParamC1On.hasFDerivAt_integral`). The per-time bounds
of `ShiftsUDDer` integrate to `Σ_k (H‖∂_{x_k}U‖ + ‖∂_{v_k}U‖) ≤ Cb(2C₁ (N-1)⁻¹ Σ J^H + 2 Cm H²)`,
which is `≤ C N^{-δ/4}` on the good event (`H² ≤ N^{-δ/4}` from the regime). The calm constants are
`‖∂U‖ + ε` with `Σ_k (H+1) ε = N^{-δ/4}` (U5). `|U| ≤ C` is `Ushift_norm_le` (U3).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem continuous_blkN {H : ℝ} : Continuous (blkN (d := d) (V := Pos d) H) := by
  set Lx : (Phase d →L[ℝ] Pos d) →L[ℝ] (Pos d →L[ℝ] Pos d) :=
    (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip
      (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
  set Lv : (Phase d →L[ℝ] Pos d) →L[ℝ] (Pos d →L[ℝ] Pos d) :=
    (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have e : blkN (d := d) (V := Pos d) H = fun D => H * ‖Lx D‖ + ‖Lv D‖ := rfl
  rw [e]
  exact (continuous_const.mul Lx.continuous.norm).add Lv.continuous.norm

/-- The phase update of a single label, as a constant-in-time `C¹` family. -/
theorem upd_param {N : ℕ} (S : Set ℝ) (Z : Config d N) (k m : Fin N) :
    LemFieldderAux.IsParamC1On S fun (_ : ℝ) (p : Phase d) => Function.update Z k p m := by
  by_cases hm : m = k
  · subst hm
    simp only [Function.update_self]
    exact LemFieldderAux.IsParamC1On.of_contDiff contDiff_id
  · simp only [Function.update_of_ne hm]
    exact LemFieldderAux.IsParamC1On.const continuousOn_const

section Assembly

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- **U4/U5, one label.** `p ↦ U(Z with z_k := p)` has a derivative at `z_k` whose block norm is at
most the time integral of the block norms of the derivatives of `B`. -/
theorem Ushift_upd_blk (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (Z : Config d N) (i j k : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ D : Phase d →L[ℝ] Pos d,
      HasFDerivAt (fun p : Phase d => Ushift K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t)
        D (Z k) ∧
      blkN H D ≤ ∫ r in Ioc (max (t - H) 0) t, blkN H (fderiv ℝ (fun p : Phase d =>
        Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r) (Z k)) ∧
      ContinuousOn (fun r => fderiv ℝ (fun p : Phase d =>
        Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r) (Z k)) (Icc 0 (T : ℝ)) := by
  have hB := LemFieldderAux.Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    (fun _ p => Function.update Z k p) (fun m => upd_param _ Z k m) i j t
  have hc : ContinuousOn (fun r : ℝ => 1 - (t - r) / H) (Icc 0 (T : ℝ)) := by fun_prop
  have hB' := hB.smul_time hc
  have ht0t : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have hsub : uIcc (max (t - H) 0) t ⊆ Icc 0 (T : ℝ) :=
    uIcc_subset_Icc ⟨le_max_right _ _, max_le (by linarith [ht.2]) T.2⟩ ht
  have hIcc : Icc (max (t - H) 0) t ⊆ Icc 0 (T : ℝ) := by
    rw [← uIcc_of_le ht0t]; exact hsub
  have hder := hB'.hasFDerivAt_integral hsub (Z k)
  have hslice : ∀ {Ψ : ℝ → Phase d → Pos d}, LemFieldderAux.IsParamC1On (Icc 0 (T : ℝ)) Ψ →
      ContinuousOn (fun r => fderiv ℝ (Ψ r) (Z k)) (Icc 0 (T : ℝ)) := fun h =>
    h.2.2.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, mem_univ _⟩
  refine ⟨_, hder, ?_, hslice hB⟩
  rw [intervalIntegral.integral_of_le ht0t]
  have hint : Integrable (fun r => fderiv ℝ (fun p : Phase d => (1 - (t - r) / H) •
      Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r) (Z k))
      (volume.restrict (Ioc (max (t - H) 0) t)) :=
    (((hslice hB').mono hIcc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (blkN_integral_le hH.le hint).trans ?_
  have hup : IntegrableOn (fun r => blkN H (fderiv ℝ (fun p : Phase d =>
      Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r) (Z k)))
      (Ioc (max (t - H) 0) t) :=
    ((continuous_blkN.comp_continuousOn ((hslice hB).mono hIcc)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  refine setIntegral_mono_on (((continuous_blkN.comp_continuousOn
    ((hslice hB').mono hIcc)).integrableOn_Icc).mono_set Ioc_subset_Icc_self) hup
    measurableSet_Ioc fun r hr => ?_
  have hrT : r ∈ Icc 0 (T : ℝ) := hIcc (Ioc_subset_Icc_self hr)
  have hdf : DifferentiableAt ℝ (fun p : Phase d =>
      Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r) (Z k) := hB.2.1 r hrT (Z k)
  have h2 : HasFDerivAt (fun p : Phase d => (1 - (t - r) / H) •
      Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r)
      ((1 - (t - r) / H) • fderiv ℝ (fun p : Phase d =>
        Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r) (Z k)) (Z k) :=
    hdf.hasFDerivAt.const_smul (1 - (t - r) / H)
  rw [h2.fderiv, blkN_smul hH.le]
  have hc1 : |1 - (t - r) / H| ≤ 1 := by
    have h1 : 0 ≤ (t - r) / H := div_nonneg (by linarith [hr.2]) hH.le
    have h2 : (t - r) / H ≤ 1 := by
      rw [div_le_one hH]; linarith [hr.1, le_max_left (t - H) 0]
    rw [abs_le]; constructor <;> linarith
  exact mul_le_of_le_one_left (blkN_nonneg hH.le _) hc1

/-- Per time: summing the label bounds of `ShiftsUDDer` (`k = i` once, `k ≠ i` through `src`). -/
theorem sum_blk_le {N : ℕ} (i : Fin N) (src : Finset (Fin N)) (b g : Fin N → ℝ)
    {Cb C1 Cm H c : ℝ} (hc : 0 ≤ c)
    (hi : b i ≤ c * ∑ m ∈ src, Cb * (C1 * g m + Cm * H))
    (hk : ∀ k, k ≠ i → b k ≤ c * (if k ∈ src then Cb * (C1 * g k) else 0))
    (hg : ∀ m, 0 ≤ Cb * (C1 * g m)) :
    ∑ k, b k ≤ c * ∑ m ∈ src, Cb * (2 * C1 * g m + Cm * H) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : ∑ k ∈ Finset.univ.erase i, b k ≤
      ∑ k ∈ Finset.univ.erase i, c * (if k ∈ src then Cb * (C1 * g k) else 0) :=
    Finset.sum_le_sum fun k hk' => hk k (Finset.ne_of_mem_erase hk')
  have h2 : ∑ k ∈ Finset.univ.erase i, c * (if k ∈ src then Cb * (C1 * g k) else 0) ≤
      ∑ k, c * (if k ∈ src then Cb * (C1 * g k) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ =>
      mul_nonneg hc (by split_ifs; exacts [hg k, le_rfl])
  have h3 : ∑ k, c * (if k ∈ src then Cb * (C1 * g k) else 0) =
      c * ∑ m ∈ src, Cb * (C1 * g m) := by
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  have h4 : c * ∑ m ∈ src, Cb * (2 * C1 * g m + Cm * H) =
      c * ∑ m ∈ src, Cb * (C1 * g m + Cm * H) + c * ∑ m ∈ src, Cb * (C1 * g m) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  linarith

/-- The time integral of the per-time bound, on the good event. -/
theorem integral_total_le {N : ℕ} (src : Finset (Fin N)) (G : Fin N → ℝ → ℝ)
    (hGc : ∀ k, Continuous (G k)) {Cb C1 Cm t0 t H a x : ℝ} (hCb : 0 ≤ Cb) (hC1 : 0 ≤ C1)
    (hCm : 0 ≤ Cm) (ht0t : t0 ≤ t) (htt0 : t - t0 ≤ H) (hH : 0 ≤ H) (hN2 : 2 ≤ (N : ℝ))
    (ha : a ≤ 2) (hx0 : 0 ≤ x) (hHx : H ^ 2 ≤ x)
    (e1 : ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, (∫ r in t0..t, G k r) ≤ a * x) :
    ∫ r in t0..t, ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, Cb * (2 * C1 * G m r + Cm * H) ≤
      Cb * (4 * C1 + 2 * Cm) * x := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hc : ∀ k, Continuous fun r => Cb * (2 * C1 * G k r + Cm * H) := fun k => by
    have := hGc k; fun_prop
  have hint : ∫ r in t0..t, ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, Cb * (2 * C1 * G m r + Cm * H) =
      ((N : ℝ) - 1)⁻¹ * (Cb * (2 * C1) * ∑ k ∈ src, (∫ r in t0..t, G k r) +
        Cb * (Cm * H) * (src.card * (t - t0))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum fun k _ =>
      (hc k).intervalIntegrable _ _]
    congr 1
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have i1 : IntervalIntegrable (fun r => 2 * C1 * G k r) volume t0 t :=
      ((hGc k).const_smul (2 * C1)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun _ : ℝ => Cm * H) volume t0 t := intervalIntegrable_const
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    push_cast; ring
  rw [hint, mul_add]
  have hcard : ((src.card : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ src).trans (by simp)
  have hq : ((N : ℝ) - 1)⁻¹ * ↑src.card ≤ 2 := by
    rw [inv_mul_le_iff₀ hN1]; linarith
  have hk1 : ((N : ℝ) - 1)⁻¹ * (Cb * (Cm * H) * (↑src.card * (t - t0))) ≤ 2 * Cb * Cm * x := by
    have h0 : 0 ≤ t - t0 := by linarith
    have hHt : H * (t - t0) ≤ x := by nlinarith
    have h00 : 0 ≤ ((N : ℝ) - 1)⁻¹ * ↑src.card := by positivity
    have : ((N : ℝ) - 1)⁻¹ * ↑src.card * (H * (t - t0)) ≤ 2 * x := by nlinarith
    calc ((N : ℝ) - 1)⁻¹ * (Cb * (Cm * H) * (↑src.card * (t - t0)))
        = Cb * Cm * (((N : ℝ) - 1)⁻¹ * ↑src.card * (H * (t - t0))) := by ring
      _ ≤ Cb * Cm * (2 * x) := mul_le_mul_of_nonneg_left this (mul_nonneg hCb hCm)
      _ = 2 * Cb * Cm * x := by ring
  have hk2 : a * x ≤ 2 * x := by rcases le_or_gt 0 a with h | h <;> nlinarith
  have hk3 : ((N : ℝ) - 1)⁻¹ * (Cb * (2 * C1) * ∑ k ∈ src, (∫ r in t0..t, G k r)) ≤
      Cb * (2 * C1) * (2 * x) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (e1.trans hk2) (by positivity)
  nlinarith

/-- **U4 assembled.** On the good event, `Σ_k (H‖∂_{x_k}U‖ + ‖∂_{v_k}U‖) ≤ C N^{-δ/4}`. -/
theorem Ushift_blk_sum (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ H M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ a ≤ (2 : ℝ), ∀ Z : Config d N,
      GoodEvent a e r₀ δ H M Zf t src Z → ∀ i j : Fin N,
      ∃ D : Fin N → (Phase d →L[ℝ] Pos d),
        (∀ k, HasFDerivAt (fun p : Phase d =>
          Ushift K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z k p) i j t) (D k) (Z k)) ∧
        ∑ k, blkN H (D k) ≤ C * (N : ℝ) ^ (-(δ / 4)) := by
  obtain ⟨Cb, hCb, hblk⟩ := flow_blk_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨C1, hC1, hK1⟩ := KD1_blk_le (α := alpha d e) hd hs hK2 hKb hχ hαs hr₀
  obtain ⟨Cm, hCm, hmean⟩ := mean_blk_le hd hs hK2 hKb hχ hαs hr₀ hw hf₀ hsol
  obtain ⟨hDf, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cb * (4 * C1 + 2 * Cm) + 1, by positivity,
    fun κ K₀ δ H M N hκ hR t ht src a ha Z hG i j => ?_⟩
  obtain ⟨hN2, hM, hH, hMH, hH1, hδ, hH2, hNδ1⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) < N := by linarith
  have ht0t : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have htt0 : t - max (t - H) 0 ≤ H := by linarith [le_max_left (t - H) 0]
  have hIcc : Icc (max (t - H) 0) t ⊆ Icc 0 (T : ℝ) := fun r hr =>
    ⟨(le_max_right _ _).trans hr.1, hr.2.trans ht.2⟩
  choose D hD1 hD2 hD3 using fun k => Ushift_upd_blk hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ
    hH (alpha d e) src Z i j k ht
  refine ⟨D, hD1, ?_⟩
  have hzc : ∀ y : Phase d, Continuous fun r : ℝ => flowAt Zf r t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hGk : ∀ k, Continuous fun r =>
      gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)) := fun k =>
    continuous_gMaj_comp hM (hzc (Z i)) (hzc (Z k))
  set b : Fin N → ℝ → ℝ := fun k r => blkN H (fderiv ℝ (fun p : Phase d =>
    Bfield K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z k p) i j t r) (Z k)) with hb
  have hbi : ∀ k, IntegrableOn (b k) (Ioc (max (t - H) 0) t) := fun k =>
    ((continuous_blkN.comp_continuousOn ((hD3 k).mono hIcc)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have htc : Continuous fun r => ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, Cb * (2 * C1 *
      gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)) + Cm * H) := by
    refine continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)
    have := hGk m; fun_prop
  have hpt : ∀ r ∈ Ioc (max (t - H) 0) t, ∑ k, b k r ≤ ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, Cb * (2 * C1 *
      gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)) + Cm * H) := by
    intro r hr'
    have hrT : r ∈ Icc 0 (T : ℝ) := hIcc (Ioc_subset_Icc_self hr')
    have hrt : |r - t| ≤ H := by
      rw [abs_le]; constructor <;> linarith [hr'.1, hr'.2, le_max_left (t - H) 0]
    have hg0 : ∀ z z' : Phase d, 0 ≤ gMaj N δ H (alpha d e) M r₀ z z' := fun z z' =>
      gMaj_nonneg hN0 hH.le hM z z'
    have hK1' : ∀ z z' : Phase d, blkN H (KD1 K χ r₀ M N δ H (alpha d e) z z') ≤
        C1 * gMaj N δ H (alpha d e) M r₀ z z' := fun z z' => by
      have := hK1 N δ H M hN0 hH hM z z'
      have := norm_nonneg (Ksharp K χ r₀ M N δ H (alpha d e) z z')
      nlinarith
    obtain ⟨hmd, hmb⟩ := hmean κ K₀ δ N H M hR r hrT (flowAt Zf r t (Z i))
    refine sum_blk_le i src (fun k => b k r) (fun m =>
      gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)))
      (inv_nonneg.2 (by linarith)) ?_ ?_ fun m => mul_nonneg hCb (mul_nonneg hC1.le (hg0 _ _))
    · exact Bupd_blk_self hχ hK2 hr₀ hM hH.le hDf hN1 src Z i j t r hCb hC1.le hCm.le
        (fun D => hblk H hH.le hH1 r hrT t ht hrt (Z i) D) hK1' hg0 hmd hmb
    · intro k hki
      exact Bupd_blk_ne hχ hK2 hr₀ hM hH.le hDf hN1 src Z i j k hki t r hCb hC1.le
        (fun D => hblk H hH.le hH1 r hrT t ht hrt (Z k) D) hK1' hg0
  calc ∑ k, blkN H (D k) ≤ ∑ k, ∫ r in Ioc (max (t - H) 0) t, b k r :=
        Finset.sum_le_sum fun k _ => hD2 k
    _ = ∫ r in Ioc (max (t - H) 0) t, ∑ k, b k r := (integral_finset_sum _ fun k _ => hbi k).symm
    _ ≤ ∫ r in Ioc (max (t - H) 0) t, ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, Cb * (2 * C1 *
          gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)) + Cm * H) :=
        setIntegral_mono_on (integrable_finset_sum _ fun k _ => hbi k)
          (htc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hpt
    _ = ∫ r in (max (t - H) 0)..t, ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, Cb * (2 * C1 *
          gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)) + Cm * H) :=
        (intervalIntegral.integral_of_le ht0t).symm
    _ ≤ Cb * (4 * C1 + 2 * Cm) * (N : ℝ) ^ (-(δ / 4)) :=
        integral_total_le src _ hGk hCb hC1.le hCm.le ht0t htt0 hH.le hN2 ha
          (Real.rpow_nonneg hN0.le _) hH2 (hG.1 (Z i))
    _ ≤ (Cb * (4 * C1 + 2 * Cm) + 1) * (N : ℝ) ^ (-(δ / 4)) := by
        have := Real.rpow_nonneg hN0.le (-(δ / 4)); nlinarith

end Assembly

/-- **S3 (eq:UD, l.1959-1984).** On the good event: `|U| ≤ C` and
`Σ_k (H |∂_{x_k} U| + |∂_{v_k} U|) ≤ C N^{-δ/4}`, for every pair `i, j`. -/
theorem shift_UD (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N),
      ∀ a ≤ (2 : ℝ), ∀ Z : Config d N, GoodEvent a e r₀ δ H M Zf t src Z → ∀ i j : Fin N,
      ‖Ushift K χ r₀ M δ H (alpha d e) f Zf src Z i j t‖ ≤ C ∧
      ∃ Lx Lv : Fin N → ℝ,
        (∀ k, CalmX (fun Y => Ushift K χ r₀ M δ H (alpha d e) f Zf src Y i j t) Z k (Lx k)) ∧
        (∀ k, CalmV (fun Y => Ushift K χ r₀ M δ H (alpha d e) f Zf src Y i j t) Z k (Lv k)) ∧
        ∑ k, (H * Lx k + Lv k) ≤ C * (N : ℝ) ^ (-(δ / 4)) := by
  have hd : 2 ≤ d := by omega
  intro δ _ _
  obtain ⟨CU, hCU, hU⟩ := Ushift_norm_le hd hs0 hKreg hK hrange hχ hαs hr₀ hw hf hZ
  obtain ⟨CD, hCD, hDs⟩ := Ushift_blk_sum hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hαs hr₀
  refine ⟨max CU (CD + 1), lt_max_of_lt_left hCU, 0,
    fun N _ H M hR t ht src a ha Z hG i j => ⟨(hU κ K₀ δ H M N hκ hR t ht src a ha Z hG i j).trans
      (le_max_left _ _), ?_⟩⟩
  obtain ⟨D, hD, hsum⟩ := hDs κ K₀ δ H M N hκ hR t ht src a ha Z hG i j
  obtain ⟨hN2, -, hH, -, -, -, -, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hx : (0 : ℝ) < (N : ℝ) ^ (-(δ / 4)) := Real.rpow_pos_of_pos hN0 _
  set ε := (N : ℝ) ^ (-(δ / 4)) / (N * (H + 1)) with hε
  have hε0 : 0 < ε := div_pos hx (mul_pos hN0 (by linarith))
  refine ⟨fun k => ‖(D k).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ + ε,
    fun k => ‖(D k).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ + ε,
    fun k => calmX_of_hasFDerivAt
      (F := fun Y => Ushift K χ r₀ M δ H (alpha d e) f Zf src Y i j t) (hD k) hε0,
    fun k => calmV_of_hasFDerivAt
      (F := fun Y => Ushift K χ r₀ M δ H (alpha d e) f Zf src Y i j t) (hD k) hε0, ?_⟩
  have hsplit : ∑ k, (H * (‖(D k).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ + ε) +
      (‖(D k).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ + ε)) =
      ∑ k, blkN H (D k) + N * ((H + 1) * ε) := by
    rw [show (N : ℝ) * ((H + 1) * ε) = ∑ _k : Fin N, (H + 1) * ε by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold blkN; ring
  have hNε : (N : ℝ) * ((H + 1) * ε) = (N : ℝ) ^ (-(δ / 4)) := by
    rw [hε]; field_simp
  rw [hsplit, hNε]
  have := le_max_right CU (CD + 1)
  nlinarith

end KineticRiesz.Impl.LaneC.ShiftsAux
