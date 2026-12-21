module

public import KineticRiesz.Impl.LaneC.ShiftsUDGen
public import KineticRiesz.Impl.LaneC.ShiftsUDVal
public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import KineticRiesz.Impl.LaneC.LemFieldderVelJac

/-!
# S3 (eq:UD, l.1959-1968): derivatives of `B_i^{ij}(r)` in one label (U4)

For a label `k`, `p ↦ B_i^{ij}(r)` of the configuration with `z_k := p`:
* `k ≠ i`: only the source term `k` moves, and its derivative is `-∂K♮(z_i(r), z_k(r)) ∘ DZ_{r,t}`;
* `k = i`: every term moves through the target, and its derivative is `(∂K♮ - ∂m_r)(z_i(r), ·) ∘ DZ_{r,t}`.
With the block bound `blk_le` (`‖DZ‖ ≤ Λ`, `‖∂ᵥX_{r,t}‖ ≤ Cq|r-t| ≤ Cq H`) and the pointwise majorant
`H‖∂ₓK♮‖ + ‖∂ᵥK♮‖ ≤ C g` this gives the per-time bound
`Σ_k (H‖∂_{x_k}B‖ + ‖∂_{v_k}B‖) ≤ (N-1)⁻¹ Cb (2 C₁ Σ_{m∈src} g(z_i(r), z_m(r)) + #src · Cm H)` (l.1966-1972).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal

variable {d : ℕ}

section Der

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- The flow Jacobian block bound, uniform over `r, t ∈ [0,T]` with `|r - t| ≤ H ≤ 1`. -/
theorem flow_blk_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ H : ℝ, 0 ≤ H → H ≤ 1 → ∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      |r - t| ≤ H → ∀ (z : Phase d) (D : Phase d →L[ℝ] Pos d),
      blkN H (D.comp (fderiv ℝ (flowAt Zf r t) z)) ≤ Cb * blkN H D := by
  obtain ⟨-, -, -, ⟨L, hL⟩⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cq, hCq, hq⟩ := LemFieldderAux.flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 0 0)
  refine ⟨2 * L + Cq, by positivity, fun H hH0 hH1 r hr t ht hrt z D => ?_⟩
  refine blk_le D _ hL0 hCq (hL r t z) ?_ hH0 hH1
  have h1 := (hq r hr t ht z z).1
  rw [LemFieldderAux.blkL_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hrt hCq)

/-- The mean `m_u(z) = ∫ f_u(q) K♮(z,q) dq`: its derivative and the block bound `≤ C H`. -/
theorem mean_blk_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e)
    (hr₀ : 0 < r₀) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hf : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ u ∈ Icc (0 : ℝ) T, ∀ z : Phase d,
      HasFDerivAt (fun y => ∫ q, f u q • Ksharp K χ r₀ M N δ H (alpha d e) y q)
        (∫ q, f u q • KD1 K χ r₀ M N δ H (alpha d e) z q) z ∧
      blkN H (∫ q, f u q • KD1 K χ r₀ M N δ H (alpha d e) z q) ≤ C * H := by
  obtain ⟨C1, hC1, hp⟩ := KD1_blk_le hd hs hKreg hK hχ hαs hr₀
  obtain ⟨C2, hC2, hcl⟩ := gMaj_clauses hd hw e hf
  refine ⟨C1 * C2, by positivity, fun κ K₀ δ N H M hR u hu z => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  have hfi := LemFieldderAux.f_integrable hf₀ hf hu
  have hder := LemFieldderAux.mean_hasFDerivAt hd hs hKreg hK hχ hr₀ hM N δ H (alpha d e) hfi z
  have hEq : (fun q => f u q • (fderiv ℝ (fun q : Phase d × Phase d =>
      Ksharp K χ r₀ M N δ H (alpha d e) q.1 q.2) (z, q)).comp
        (ContinuousLinearMap.inl ℝ (Phase d) (Phase d))) =
      fun q => f u q • KD1 K χ r₀ M N δ H (alpha d e) z q := funext fun q => by
    rw [KD1_eq hχ hKreg hr₀ hM]
  rw [hEq] at hder
  refine ⟨hder, ?_⟩
  obtain ⟨B, hB0, hB⟩ := LemFieldderAux.Ksharp_fderiv_bound hd hs hKreg hK hχ hr₀ hM N δ H (alpha d e)
  have hKD : ∀ q, ‖KD1 K χ r₀ M N δ H (alpha d e) z q‖ ≤ B := fun q => by
    rw [KD1_eq hχ hKreg hr₀ hM]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := ContinuousLinearMap.norm_inl_le_one ℝ (Phase d) (Phase d)
    have := (hB (z, q)).2
    nlinarith [norm_nonneg (fderiv ℝ (fun q : Phase d × Phase d =>
      Ksharp K χ r₀ M N δ H (alpha d e) q.1 q.2) (z, q))]
  have hfc : Continuous (f u) := (hf.regular u hu).1.continuous
  have hKc : Continuous fun q => KD1 K χ r₀ M N δ H (alpha d e) z q := by
    have h := (continuous_KD1 hχ hKreg hr₀ hM N δ H (alpha d e)).comp
      (continuous_const.prodMk continuous_id : Continuous fun q : Phase d => (z, q))
    exact h.congr fun q => by simp only [Function.comp_apply]
  have hint : Integrable fun q => f u q • KD1 K χ r₀ M N δ H (alpha d e) z q := by
    refine (hfi.const_mul B).mono' (hfc.smul hKc).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hf.nonneg u hu q), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hKD q) (hf.nonneg u hu q)
  obtain ⟨-, -, hgi, -, -, hle⟩ := hcl κ K₀ r₀ δ N H M hR u
  refine (blkN_integral_le hH.le hint).trans ?_
  have hpt : ∀ q, blkN H (f u q • KD1 K χ r₀ M N δ H (alpha d e) z q) ≤
      C1 * (gMaj N δ H (alpha d e) M r₀ z q * f u q) := fun q => by
    rw [blkN_smul hH.le, abs_of_nonneg (hf.nonneg u hu q)]
    have h := hp N δ H M hN hH hM z q
    have h0 := norm_nonneg (Ksharp K χ r₀ M N δ H (alpha d e) z q)
    have hb : blkN H (KD1 K χ r₀ M N δ H (alpha d e) z q) ≤
        C1 * gMaj N δ H (alpha d e) M r₀ z q := by nlinarith
    calc f u q * blkN H (KD1 K χ r₀ M N δ H (alpha d e) z q)
        ≤ f u q * (C1 * gMaj N δ H (alpha d e) M r₀ z q) :=
          mul_le_mul_of_nonneg_left hb (hf.nonneg u hu q)
      _ = C1 * (gMaj N δ H (alpha d e) M r₀ z q * f u q) := by ring
  refine (integral_mono_of_nonneg (ae_of_all _ fun q => blkN_nonneg hH.le _)
    ((hgi u hu z).const_mul C1) (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul]
  calc C1 * ∫ q, gMaj N δ H (alpha d e) M r₀ z q * f u q ≤ C1 * (C2 * H) :=
        mul_le_mul_of_nonneg_left (hle u hu z) hC1.le
    _ = C1 * C2 * H := by ring

/-- **U4, `k ≠ i`.** -/
theorem Bupd_blk_ne (hχ : IsRadialCutoff χ) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ M δ H α : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hH : 0 ≤ H)
    (hD : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    {N : ℕ} (hN1 : 1 < (N : ℝ)) (src : Finset (Fin N)) (Z : Config d N) (i j k : Fin N)
    (hki : k ≠ i) (t r : ℝ) {Cb C1 : ℝ} (hCb : 0 ≤ Cb) (hC1 : 0 ≤ C1)
    (hblk : ∀ D : Phase d →L[ℝ] Pos d,
      blkN H (D.comp (fderiv ℝ (flowAt Zf r t) (Z k))) ≤ Cb * blkN H D)
    (hK1 : ∀ z z' : Phase d, blkN H (KD1 K χ r₀ M N δ H α z z') ≤ C1 * gMaj N δ H α M r₀ z z')
    (hg0 : ∀ z z' : Phase d, 0 ≤ gMaj N δ H α M r₀ z z') :
    blkN H (fderiv ℝ (fun p : Phase d =>
        Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r) (Z k)) ≤
      ((N : ℝ) - 1)⁻¹ * (if k ∈ src then
        Cb * (C1 * gMaj N δ H α M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k))) else 0) := by
  set zi := flowAt Zf r t (Z i)
  set Dk : Phase d →L[ℝ] Pos d :=
    (-KD1 K χ r₀ M N δ H α zi (flowAt Zf r t (Z k))).comp (fderiv ℝ (flowAt Zf r t) (Z k))
  have hik : i ≠ k := Ne.symm hki
  have hder : HasFDerivAt (fun p : Phase d =>
      Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t r)
      (((N : ℝ) - 1)⁻¹ • ∑ m ∈ src.filter (fun m => m ≠ i ∧ m ≠ j),
        if m = k then Dk else 0) (Z k) := by
    unfold Bfield
    refine (HasFDerivAt.fun_sum (u := src.filter (fun m => m ≠ i ∧ m ≠ j))
      (A := fun m (p : Phase d) => Lsharp K χ r₀ M N δ H α (f r)
        (flowAt Zf r t (Function.update Z k p i)) (flowAt Zf r t (Function.update Z k p m)))
      (A' := fun m => if m = k then Dk else 0) (fun m _ => ?_)).const_smul (((N : ℝ) - 1)⁻¹)
    by_cases hmk : m = k
    · rw [if_pos hmk]
      subst hmk
      have h1 := (Ksharp_hasFDerivAt_snd hχ hK2 hr₀ hM N δ H α zi (flowAt Zf r t (Z m))).comp
        (Z m) (hD r t (Z m))
      have h2 := h1.sub_const (∫ y, f r y • Ksharp K χ r₀ M N δ H α zi y)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      simp [Lsharp, zi, Function.update_of_ne hik]
    · rw [if_neg hmk]
      refine (hasFDerivAt_const (Lsharp K χ r₀ M N δ H α (f r) zi (flowAt Zf r t (Z m)))
        (Z k)).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      simp [zi, Function.update_of_ne hik, Function.update_of_ne hmk]
  rw [hder.fderiv, blkN_smul hH, abs_of_nonneg (inv_nonneg.2 (by linarith)),
    Finset.sum_ite_eq']
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
  by_cases hkF : k ∈ src.filter (fun m => m ≠ i ∧ m ≠ j)
  · rw [if_pos hkF, if_pos (Finset.mem_filter.1 hkF).1]
    refine (hblk _).trans (mul_le_mul_of_nonneg_left ?_ hCb)
    rw [blkN_neg hH]
    exact hK1 _ _
  · rw [if_neg hkF]
    simp only [blkN, ContinuousLinearMap.zero_comp, norm_zero, mul_zero, add_zero]
    split_ifs
    · exact mul_nonneg hCb (mul_nonneg hC1 (hg0 _ _))
    · exact le_rfl

/-- **U4, `k = i`.** -/
theorem Bupd_blk_self (hχ : IsRadialCutoff χ) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ M δ H α : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hH : 0 ≤ H)
    (hD : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    {N : ℕ} (hN1 : 1 < (N : ℝ)) (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N)
    (t r : ℝ) {Cb C1 Cm : ℝ} (hCb : 0 ≤ Cb) (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm)
    (hblk : ∀ D : Phase d →L[ℝ] Pos d,
      blkN H (D.comp (fderiv ℝ (flowAt Zf r t) (Z i))) ≤ Cb * blkN H D)
    (hK1 : ∀ z z' : Phase d, blkN H (KD1 K χ r₀ M N δ H α z z') ≤ C1 * gMaj N δ H α M r₀ z z')
    (hg0 : ∀ z z' : Phase d, 0 ≤ gMaj N δ H α M r₀ z z') {Dm : Phase d →L[ℝ] Pos d}
    (hmean : HasFDerivAt (fun y => ∫ q, f r q • Ksharp K χ r₀ M N δ H α y q) Dm
      (flowAt Zf r t (Z i)))
    (hDm : blkN H Dm ≤ Cm * H) :
    blkN H (fderiv ℝ (fun p : Phase d =>
        Bfield K χ r₀ M δ H α f Zf src (Function.update Z i p) i j t r) (Z i)) ≤
      ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
        Cb * (C1 * gMaj N δ H α M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z m)) + Cm * H) := by
  set zi := flowAt Zf r t (Z i)
  set A := fderiv ℝ (flowAt Zf r t) (Z i)
  have hder : HasFDerivAt (fun p : Phase d =>
      Bfield K χ r₀ M δ H α f Zf src (Function.update Z i p) i j t r)
      (((N : ℝ) - 1)⁻¹ • ∑ m ∈ src.filter (fun m => m ≠ i ∧ m ≠ j),
        (KD1 K χ r₀ M N δ H α zi (flowAt Zf r t (Z m)) - Dm).comp A) (Z i) := by
    unfold Bfield
    refine (HasFDerivAt.fun_sum (u := src.filter (fun m => m ≠ i ∧ m ≠ j))
      (A := fun m (p : Phase d) => Lsharp K χ r₀ M N δ H α (f r)
        (flowAt Zf r t (Function.update Z i p i)) (flowAt Zf r t (Function.update Z i p m)))
      (A' := fun m => (KD1 K χ r₀ M N δ H α zi (flowAt Zf r t (Z m)) - Dm).comp A)
      (fun m hm => ?_)).const_smul (((N : ℝ) - 1)⁻¹)
    have hmi : m ≠ i := (Finset.mem_filter.1 hm).2.1
    have h1 := (Ksharp_hasFDerivAt_fst hχ hK2 hr₀ hM N δ H α zi (flowAt Zf r t (Z m))).comp
      (Z i) (hD r t (Z i))
    have h2 := hmean.comp (Z i) (hD r t (Z i))
    have h3 := h1.sub h2
    rw [ContinuousLinearMap.sub_comp]
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    simp [Lsharp, Function.update_of_ne hmi, flowAt]
  rw [hder.fderiv, blkN_smul hH, abs_of_nonneg (inv_nonneg.2 (by linarith))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
  refine (blkN_sum_le hH _ _).trans ?_
  have hterm : ∀ m, blkN H ((KD1 K χ r₀ M N δ H α zi (flowAt Zf r t (Z m)) - Dm).comp A) ≤
      Cb * (C1 * gMaj N δ H α M r₀ zi (flowAt Zf r t (Z m)) + Cm * H) := fun m => by
    refine (hblk _).trans (mul_le_mul_of_nonneg_left ?_ hCb)
    exact (blkN_sub_le hH _ _).trans (add_le_add (hK1 _ _) hDm)
  refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ =>
    mul_nonneg hCb (add_nonneg (mul_nonneg hC1 (hg0 _ _)) (mul_nonneg hCm hH))

end Der

end KineticRiesz.Impl.LaneC.ShiftsAux
