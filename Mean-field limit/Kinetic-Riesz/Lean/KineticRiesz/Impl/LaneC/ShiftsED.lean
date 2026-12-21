module

public import KineticRiesz.Impl.LaneC.ShiftsEDu

/-!
# S4 (eq:ED, l.1986-2020): `shift_ED`

Third range, `H = h`. For `u ∈ [t₀, t]`, `τ = t - u`, on the good event:
`|E| ≤ C N^{-δ/4}` (`Eshift_norm_le`); the calm constants of `E` in `x_k`, `v_k` and of `∂_u E` in
`x_k`, `v_k` come from `tmpl_calm` with `A = ∂_vX_{u,w}` (`|A| ≤ C_q(w-u)`, Lipschitz `C_q(w-u)²`) and
`A = ∂_vV_{u,w}` (`|A| ≤ L`, Lipschitz `C_q(w-u)`). Their sums are bounded by integrating the
per-time majorant `G_i` (`Bpt_le`, `maj_int_le`) against the weights of l.2010-2015:
`x`: `(w-u)² L|B| + (w-u)|∂ₓB| ≤ C(h|B| + Σ blk)`; `v`: same with a factor `τ`;
`∂_u`, `x`: `(w-u) L|B| + L|∂ₓB| ≤ C h⁻¹(h|B| + Σ blk)`; `∂_u`, `v`: `≤ C (h|B| + Σ blk)`.
When `u = t` every quantity vanishes.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal Interval

/-! ### Scalar inequalities for the four weights (l.2010-2015) -/

theorem ineq_Ex {Cq L h b SX SV G δw : ℝ} (hCq : 0 ≤ Cq) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hSX : 0 ≤ SX) (hSV : 0 ≤ SV) (hδ0 : 0 ≤ δw) (hδh : δw ≤ h) (hh1 : h ≤ 1)
    (hG : h * b + (h * SX + SV) ≤ G) :
    Cq * δw ^ 2 * L * b + Cq * δw * SX ≤ Cq * (L + 1) * G := by
  have hh0 : 0 ≤ h := hδ0.trans hδh
  have h1 : δw ^ 2 ≤ h := by nlinarith
  have t1 : Cq * δw ^ 2 * L * b ≤ Cq * L * (h * b) := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hCq hL) hb); nlinarith
  have t2 : Cq * δw * SX ≤ Cq * (h * SX + SV) := by
    have := mul_le_mul_of_nonneg_right hδh hSX
    have := mul_le_mul_of_nonneg_left this hCq; nlinarith [mul_nonneg hCq hSV]
  have hbG : h * b ≤ G := by nlinarith [mul_nonneg hh0 hSX]
  have hSG : h * SX + SV ≤ G := by nlinarith [mul_nonneg hh0 hb]
  nlinarith [mul_le_mul_of_nonneg_left hbG (mul_nonneg hCq hL), mul_le_mul_of_nonneg_left hSG hCq]

theorem ineq_Ev {Cq L h b SX SV G δw τ : ℝ} (hCq : 0 ≤ Cq) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hSX : 0 ≤ SX) (hSV : 0 ≤ SV) (hδ0 : 0 ≤ δw) (hδh : δw ≤ h) (hδτ : δw ≤ τ)
    (hG : h * b + (h * SX + SV) ≤ G) :
    Cq * δw ^ 2 * L * b + Cq * δw * SV ≤ Cq * (L + 1) * τ * G := by
  have hh0 : 0 ≤ h := hδ0.trans hδh
  have hτ0 : 0 ≤ τ := hδ0.trans hδτ
  have h1 : δw ^ 2 ≤ τ * h := by nlinarith
  have t1 : Cq * δw ^ 2 * L * b ≤ Cq * L * τ * (h * b) := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hCq hL) hb); nlinarith
  have t2 : Cq * δw * SV ≤ Cq * τ * (h * SX + SV) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδτ hSV) hCq
    nlinarith [mul_nonneg (mul_nonneg hCq hτ0) (mul_nonneg hh0 hSX)]
  have hbG : h * b ≤ G := by nlinarith [mul_nonneg hh0 hSX]
  have hSG : h * SX + SV ≤ G := by nlinarith [mul_nonneg hh0 hb]
  nlinarith [mul_le_mul_of_nonneg_left hbG (mul_nonneg (mul_nonneg hCq hL) hτ0),
    mul_le_mul_of_nonneg_left hSG (mul_nonneg hCq hτ0)]

theorem ineq_Eux {Cq L h b SX SV G δw : ℝ} (hCq : 0 ≤ Cq) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hSX : 0 ≤ SX) (hSV : 0 ≤ SV) (hδ0 : 0 ≤ δw) (hδh : δw ≤ h) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hG : h * b + (h * SX + SV) ≤ G) :
    Cq * δw * L * b + L * SX ≤ (Cq * L + L) * h⁻¹ * G := by
  have hi1 : 1 ≤ h⁻¹ := one_le_inv_iff₀.2 ⟨hh0, hh1⟩
  have hhi : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0.ne'
  have hbG : h * b ≤ G := by nlinarith [mul_nonneg hh0.le hSX]
  have hSG : h * SX ≤ G := by nlinarith [mul_nonneg hh0.le hb]
  have hG0 : 0 ≤ G := le_trans (by positivity) hbG
  have t1 : Cq * δw * L * b ≤ Cq * L * (h * b) := by
    have := mul_le_mul_of_nonneg_left hδh (mul_nonneg (mul_nonneg hCq hL) hb); nlinarith
  have t1' : Cq * L * (h * b) ≤ Cq * L * h⁻¹ * G := by
    have : h * b ≤ h⁻¹ * G := le_trans hbG (le_mul_of_one_le_left hG0 hi1)
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hCq hL); nlinarith
  have t2 : L * SX ≤ L * h⁻¹ * G := by
    have e : L * SX = L * h⁻¹ * (h * SX) := by rw [mul_assoc L, ← mul_assoc h⁻¹, hhi, one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left hSG (mul_nonneg hL (inv_nonneg.2 hh0.le))
  nlinarith

theorem ineq_Euv {Cq L h b SX SV G δw : ℝ} (hCq : 0 ≤ Cq) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hSX : 0 ≤ SX) (hSV : 0 ≤ SV) (hδ0 : 0 ≤ δw) (hδh : δw ≤ h)
    (hG : h * b + (h * SX + SV) ≤ G) :
    Cq * δw * L * b + L * SV ≤ (Cq * L + L) * G := by
  have hh0 : 0 ≤ h := hδ0.trans hδh
  have hbG : h * b ≤ G := by nlinarith [mul_nonneg hh0 hSX]
  have hSG : SV ≤ G := by nlinarith [mul_nonneg hh0 hb, mul_nonneg hh0 hSX]
  have t1 : Cq * δw * L * b ≤ Cq * L * (h * b) := by
    have := mul_le_mul_of_nonneg_left hδh (mul_nonneg (mul_nonneg hCq hL) hb); nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hbG (mul_nonneg hCq hL), mul_le_mul_of_nonneg_left hSG hL]

variable {d : ℕ}

section Assembly

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- One direction (positions or velocities) of the calm constants of the template, summed. -/
theorem dir_calm (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {A : ℝ → Phase d → (Pos d →L[ℝ] Pos d)} (hA : Continuous fun q : ℝ × Phase d => A q.1 q.2)
    {La Λ : ℝ → ℝ} {u t : ℝ} (hut : u ≤ t) (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (hLa : ContinuousOn La (uIcc u t)) (hΛ : ContinuousOn Λ (uIcc u t))
    (hΛ0 : ∀ w' ∈ uIcc u t, 0 ≤ Λ w') (hAb : ∀ w' ∈ uIcc u t, ∀ z, ‖A w' z‖ ≤ La w')
    (hAl : ∀ w' ∈ uIcc u t, ∀ z z', ‖A w' z - A w' z'‖ ≤ Λ w' * ‖z - z'‖)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hDf : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    (hL : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ L)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (Z : Config d N) (i j : Fin N) {emb : Fin N → Pos d → Phase d} {Lemb : Pos d →L[ℝ] Phase d}
    (hembC : ∀ k, ContDiff ℝ 1 (emb k)) (hemb : ∀ k x, HasFDerivAt (emb k) Lemb x)
    (hLemb : ‖Lemb‖ ≤ 1) {x₀ : Fin N → Pos d} (hx₀ : ∀ k, emb k (x₀ k) = Z k)
    {Gm : ℝ → ℝ} (hGi : IntervalIntegrable Gm volume u t) {c X ε : ℝ} (hc0 : 0 ≤ c)
    (hX : ∫ w' in u..t, Gm w' ≤ X) (hε : 0 < ε)
    (hc : ∀ w' ∈ Icc u t, Λ w' * L * ‖Bfield K χ r₀ M δ H α f Zf src Z i j t w'‖ +
      La w' * ∑ k, ‖(fderiv ℝ (fun p : Phase d =>
        Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t w') (Z k)).comp Lemb‖ ≤
      c * Gm w') :
    ∃ Lk : Fin N → ℝ, (∀ k, ∀ᶠ x in 𝓝 (x₀ k),
      ‖(-∫ w' in u..t, A w' (flowAt Zf w' t (Function.update Z k (emb k x) i))
          (Bfield K χ r₀ M δ H α f Zf src (Function.update Z k (emb k x)) i j t w')) -
        (-∫ w' in u..t, A w' (flowAt Zf w' t (Z i)) (Bfield K χ r₀ M δ H α f Zf src Z i j t w'))‖ ≤
        Lk k * ‖x - x₀ k‖) ∧ ∑ k, Lk k ≤ c * X + N * ε := by
  have htm := fun k => tmpl_calm hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hA hut hu ht hLa hΛ hΛ0 hAb hAl
    hr₀ hM δ H α src Z i j k (hembC k) (hx₀ k)
  refine ⟨fun k => (∫ w' in u..t, (Λ w' *
      ‖fderiv ℝ (fun x => flowAt Zf w' t (Function.update Z k (emb k x) i)) (x₀ k)‖ *
      ‖Bfield K χ r₀ M δ H α f Zf src Z i j t w'‖ + La w' *
      ‖fderiv ℝ (fun x => Bfield K χ r₀ M δ H α f Zf src (Function.update Z k (emb k x)) i j t w')
        (x₀ k)‖)) + ε, fun k => (htm k).2 ε hε, ?_⟩
  refine calm_sum_finish (fun k w' => Λ w' *
      ‖fderiv ℝ (fun x => flowAt Zf w' t (Function.update Z k (emb k x) i)) (x₀ k)‖ *
      ‖Bfield K χ r₀ M δ H α f Zf src Z i j t w'‖ + La w' *
      ‖fderiv ℝ (fun x => Bfield K χ r₀ M δ H α f Zf src (Function.update Z k (emb k x)) i j t w')
        (x₀ k)‖) Gm hut (fun k => (htm k).1) hGi (fun w' hw' => ?_) hX hc0
  have hw'u : w' ∈ uIcc u t := Icc_subset_uIcc hw'
  have hw'T : w' ∈ Icc 0 (T : ℝ) := uIcc_subset_Icc hu ht hw'u
  have hΨ : ∀ k, DifferentiableAt ℝ (fun p : Phase d =>
      Bfield K χ r₀ M δ H α f Zf src (Function.update Z k p) i j t w') (Z k) := fun k =>
    (LemFieldderAux.Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
      (fun _ (p : Phase d) => Function.update Z k p) (fun m => upd_param _ Z k m) i j t).2.1
      w' hw'T (Z k)
  exact (sum_mF_le hL0 hDf hL Z i w' t (fun Y => Bfield K χ r₀ M δ H α f Zf src Y i j t w') hΨ
    hemb hLemb hx₀ (hΛ0 w' hw'u) ((norm_nonneg _).trans (hAb w' hw'u 0))).trans (hc w' hw')

/-- Common majorant of the four calm sums: `G` with `∫_u^t G ≤ C N^{-δ/4}` and
`h|B| + h Σ|∂ₓB| + Σ|∂ᵥB| ≤ G` on `[u, t]`. -/
theorem ED_prep (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ a ≤ (2 : ℝ), ∀ Z : Config d N,
      GoodEvent a e r₀ δ h M Zf t src Z → ∀ i j : Fin N, ∀ u ∈ Icc (max (t - h) 0) t,
      ∃ Gm : ℝ → ℝ, IntervalIntegrable Gm volume u t ∧
        ∫ w' in u..t, Gm w' ≤ C * (N : ℝ) ^ (-(δ / 4)) ∧ ∀ w' ∈ Icc u t,
        h * ‖Bfield K χ r₀ M δ h (alpha d e) f Zf src Z i j t w'‖ +
          (h * ∑ k, ‖(fderiv ℝ (fun p : Phase d => Bfield K χ r₀ M δ h (alpha d e) f Zf src
          (Function.update Z k p) i j t w') (Z k)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ +
          ∑ k, ‖(fderiv ℝ (fun p : Phase d => Bfield K χ r₀ M δ h (alpha d e) f Zf src
          (Function.update Z k p) i j t w') (Z k)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖) ≤ Gm w' := by
  obtain ⟨CB, hCB, hpt⟩ := Bpt_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨1 * (4 * CB + 2 * CB), by positivity,
    fun κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu => ?_⟩
  obtain ⟨hN2, hM, hh, -, -, -, hh2, -⟩ := regime_basic hκ hR
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have hfcz : ∀ y : Phase d, Continuous fun r : ℝ => flowAt Zf r t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  refine ⟨fun w' => ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, 1 * (2 * CB *
      gMaj N δ h (alpha d e) M r₀ (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z m)) + CB * h),
    ?_, maj_int_le src Z i hCB.le hM hh.le hN2 ha hh2 hfc hu hG, fun w' hw' => ?_⟩
  · refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)
    have := continuous_gMaj_comp (N := N) (δ := δ) (H := h) (α := alpha d e) (r₀ := r₀) hM
      (hfcz (Z i)) (hfcz (Z m))
    fun_prop
  · have hw'T : w' ∈ Icc (0 : ℝ) T := ⟨hu0.trans hw'.1, hw'.2.trans ht.2⟩
    have hwt : |w' - t| ≤ h := by
      rw [abs_le]; constructor <;> linarith [hw'.1, hw'.2, hu.1, le_max_left (t - h) 0]
    have hb := hpt κ K₀ δ h M N hκ hR t ht w' hw'T hwt src Z i j
    have e : ∑ k, blkN h (fderiv ℝ (fun p : Phase d => Bfield K χ r₀ M δ h (alpha d e) f Zf src
          (Function.update Z k p) i j t w') (Z k)) =
        h * ∑ k, ‖(fderiv ℝ (fun p : Phase d => Bfield K χ r₀ M δ h (alpha d e) f Zf src
          (Function.update Z k p) i j t w') (Z k)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ +
        ∑ k, ‖(fderiv ℝ (fun p : Phase d => Bfield K χ r₀ M δ h (alpha d e) f Zf src
          (Function.update Z k p) i j t w') (Z k)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ := by
      simp only [blkN, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e] at hb
    exact hb

/-- E2: calm constants of `E` (positions, velocities) for `u < t`. -/
theorem ED_E_calm (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ a ≤ (2 : ℝ), ∀ Z : Config d N,
      GoodEvent a e r₀ δ h M Zf t src Z → ∀ i j : Fin N, ∀ u ∈ Icc (max (t - h) 0) t, u < t →
      ∃ Lx Lv : Fin N → ℝ,
        (∀ k, CalmX (fun Y => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u) Z k (Lx k)) ∧
        (∀ k, CalmV (fun Y => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u) Z k (Lv k)) ∧
        ∑ k, Lx k ≤ C * (N : ℝ) ^ (-(δ / 4)) ∧ ∑ k, Lv k ≤ C * (t - u) * (N : ℝ) ^ (-(δ / 4)) := by
  obtain ⟨CP, hCP, hprep⟩ := ED_prep hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨Cq, hCq, hq⟩ := LemFieldderAux.flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hDf, -, -, ⟨L0, hL0⟩⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hL : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ max L0 0 := fun a b z =>
    (hL0 a b z).trans (le_max_left _ _)
  have hLn : 0 ≤ max L0 0 := le_max_right _ _
  set L := max L0 0 with hLdef
  refine ⟨Cq * (L + 1) * CP + 1, by positivity,
    fun κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu hut' => ?_⟩
  obtain ⟨Gm, hGi, hX, hG3⟩ := hprep κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu
  obtain ⟨hN2, hM, hh, -, hh1, -, -, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  set x := (N : ℝ) ^ (-(δ / 4)) with hxdef
  have hx0 : 0 < x := Real.rpow_pos_of_pos hN0 _
  have hut : u ≤ t := hu.2
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  have htu : t - u ≤ h := by linarith [hu.1, le_max_left (t - h) 0]
  have hτ : 0 < t - u := by linarith
  have eF : (fun Y => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u) = fun Y =>
      -∫ w' in u..t, LemFieldderAux.velJacAt Zf u w' (flowAt Zf w' t (Y i))
        (Bfield K χ r₀ M δ h (alpha d e) f Zf src Y i j t w') :=
    funext fun Y => LemFieldderAux.Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ h
      (alpha d e) src Y i j t u
  rw [eF]
  have hAE : Continuous fun q : ℝ × Phase d => LemFieldderAux.velJacAt Zf u q.1 q.2 :=
    (LemFieldderAux.velJacAt_props hd hK2 hs hKb hr hw hsol hZ u).1
  have hδw : ∀ w' ∈ Icc u t, 0 ≤ |u - w'| ∧ |u - w'| ≤ h ∧ |u - w'| ≤ t - u := fun w' hw' => by
    refine ⟨abs_nonneg _, ?_, ?_⟩ <;> rw [abs_sub_comm, abs_of_nonneg (by linarith [hw'.1])] <;>
      linarith [hw'.2]
  have hsq : ∀ w' : ℝ, (u - w') ^ 2 = |u - w'| ^ 2 := fun w' => (sq_abs _).symm
  have hwT : ∀ w' ∈ uIcc u t, w' ∈ Icc (0 : ℝ) T := fun w' hw' => uIcc_subset_Icc huT ht hw'
  -- the two matrices
  have hAE : Continuous fun q : ℝ × Phase d => LemFieldderAux.velJacAt Zf u q.1 q.2 :=
    (LemFieldderAux.velJacAt_props hd hK2 hs hKb hr hw hsol hZ u).1
  have hAEb : ∀ w' ∈ uIcc u t, ∀ z, ‖LemFieldderAux.velJacAt Zf u w' z‖ ≤ Cq * |u - w'| :=
    fun w' hw' z => velJacAt_norm_le z (hq u huT w' (hwT w' hw') z z).1
  have hAEl : ∀ w' ∈ uIcc u t, ∀ z z', ‖LemFieldderAux.velJacAt Zf u w' z -
      LemFieldderAux.velJacAt Zf u w' z'‖ ≤ Cq * (u - w') ^ 2 * ‖z - z'‖ := fun w' hw' z z' => by
    have := (hq u huT w' (hwT w' hw') z z').2.1
    rw [LemFieldderAux.blkL_apply, LemFieldderAux.blkL_apply] at this
    exact this
  have hAVb : ∀ w' ∈ uIcc u t, ∀ z, ‖velJacV Zf u w' z‖ ≤ L := fun w' _ z =>
    (LemFieldderAux.norm_blkL_le LemFieldderAux.norm_snd_le_one _).trans (hL _ _ _)
  have hAVl : ∀ w' ∈ uIcc u t, ∀ z z', ‖velJacV Zf u w' z - velJacV Zf u w' z'‖ ≤
      Cq * |u - w'| * ‖z - z'‖ := fun w' hw' z z' => by
    simp only [velJacV]
    rw [← map_sub]
    exact (LemFieldderAux.norm_blkL_le LemFieldderAux.norm_snd_le_one _).trans
      (hq u huT w' (hwT w' hw') z z').2.2
  have hcont1 : ContinuousOn (fun w' : ℝ => Cq * |u - w'|) (uIcc u t) := by fun_prop
  have hcont2 : ContinuousOn (fun w' : ℝ => Cq * (u - w') ^ 2) (uIcc u t) := by fun_prop
  have hcont3 : ContinuousOn (fun _ : ℝ => L) (uIcc u t) := continuousOn_const
  have hnn1 : ∀ w' ∈ uIcc u t, 0 ≤ Cq * |u - w'| := fun _ _ => by positivity
  have hnn2 : ∀ w' ∈ uIcc u t, 0 ≤ Cq * (u - w') ^ 2 := fun _ _ => by positivity
  -- embeddings
  have hXC : ∀ k, ContDiff ℝ 1 (fun x : Pos d => (x, (Z k).2)) := fun k =>
    contDiff_id.prodMk contDiff_const
  have hXD : ∀ k (x : Pos d), HasFDerivAt (fun x : Pos d => (x, (Z k).2))
      (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) x := fun k x => hasFDerivAt_prodMk_left x _
  have hVC : ∀ k, ContDiff ℝ 1 (fun v : Pos d => ((Z k).1, v)) := fun k =>
    contDiff_const.prodMk contDiff_id
  have hVD : ∀ k (v : Pos d), HasFDerivAt (fun v : Pos d => ((Z k).1, v))
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) v := fun k v => hasFDerivAt_prodMk_right _ v
  have hinl := ContinuousLinearMap.norm_inl_le_one ℝ (Pos d) (Pos d)
  have hinr := ContinuousLinearMap.norm_inr_le_one ℝ (Pos d) (Pos d)
  have hNε : ∀ y : ℝ, (N : ℝ) * (y / N) = y := fun y => by field_simp
  have hεx : 0 < x / N := div_pos hx0 hN0
  have hεv : 0 < (t - u) * x / N := div_pos (mul_pos hτ hx0) hN0
  have hBn : ∀ w', 0 ≤ ‖Bfield K χ r₀ M δ h (alpha d e) f Zf src Z i j t w'‖ := fun _ => norm_nonneg _
  have hSn : ∀ w' (P : Pos d →L[ℝ] Phase d), 0 ≤ ∑ k, ‖(fderiv ℝ (fun p : Phase d =>
      Bfield K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z k p) i j t w') (Z k)).comp P‖ :=
    fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- E, positions
  obtain ⟨Lx, hLx, hsx⟩ := dir_calm hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hAE hut huT ht hcont1
    hcont2 hnn2 hAEb hAEl hLn hDf hL hr₀ hM δ h (alpha d e) src Z i j hXC hXD hinl
    (x₀ := fun k => (Z k).1) (fun k => rfl) hGi (c := Cq * (L + 1)) (by positivity) hX hεx
    (fun w' hw' => by
      obtain ⟨h1, h2, -⟩ := hδw w' hw'
      rw [hsq]
      exact ineq_Ex hCq hLn (hBn w') (hSn w' _) (hSn w' _) h1 h2 hh1 (hG3 w' hw'))
  -- E, velocities
  obtain ⟨Lv, hLv, hsv⟩ := dir_calm hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hAE hut huT ht hcont1
    hcont2 hnn2 hAEb hAEl hLn hDf hL hr₀ hM δ h (alpha d e) src Z i j hVC hVD hinr
    (x₀ := fun k => (Z k).2) (fun k => rfl) hGi (c := Cq * (L + 1) * (t - u)) (by positivity) hX hεv
    (fun w' hw' => by
      obtain ⟨h1, h2, h3⟩ := hδw w' hw'
      rw [hsq]
      exact ineq_Ev hCq hLn (hBn w') (hSn w' _) (hSn w' _) h1 h2 h3 (hG3 w' hw'))
  refine ⟨Lx, Lv, hLx, hLv, ?_, ?_⟩
  · rw [hNε] at hsx
    refine hsx.trans (le_of_eq ?_)
    ring
  · rw [hNε] at hsv
    refine hsv.trans (le_of_eq ?_)
    ring

/-- E4: calm constants of `∂_u E` (positions, velocities) for `u < t`. -/
theorem ED_Eu_calm (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ a ≤ (2 : ℝ), ∀ Z : Config d N,
      GoodEvent a e r₀ δ h M Zf t src Z → ∀ i j : Fin N, ∀ u ∈ Icc (max (t - h) 0) t, u < t →
      ∃ Lx' Lv' : Fin N → ℝ,
        (∀ k, CalmX (fun Y => derivWithin (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u')
          (Icc (max (t - h) 0) t) u) Z k (Lx' k)) ∧
        (∀ k, CalmV (fun Y => derivWithin (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u')
          (Icc (max (t - h) 0) t) u) Z k (Lv' k)) ∧
        ∑ k, Lx' k ≤ C * h⁻¹ * (N : ℝ) ^ (-(δ / 4)) ∧ ∑ k, Lv' k ≤ C * (N : ℝ) ^ (-(δ / 4)) := by
  obtain ⟨CP, hCP, hprep⟩ := ED_prep hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨Cq, hCq, hq⟩ := LemFieldderAux.flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hDf, -, hJ, ⟨L0, hL0⟩⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hL : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ max L0 0 := fun a b z =>
    (hL0 a b z).trans (le_max_left _ _)
  have hLn : 0 ≤ max L0 0 := le_max_right _ _
  set L := max L0 0 with hLdef
  refine ⟨(Cq * L + L) * CP + 1, by positivity,
    fun κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu hut' => ?_⟩
  obtain ⟨Gm, hGi, hX, hG3⟩ := hprep κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu
  obtain ⟨hN2, hM, hh, -, hh1, -, -, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  set x := (N : ℝ) ^ (-(δ / 4)) with hxdef
  have hx0 : 0 < x := Real.rpow_pos_of_pos hN0 _
  have hut : u ≤ t := hu.2
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  have htu : t - u ≤ h := by linarith [hu.1, le_max_left (t - h) 0]
  have eF' : (fun Y => derivWithin (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u')
      (Icc (max (t - h) 0) t) u) = fun Y =>
      -∫ w' in u..t, velJacV Zf u w' (flowAt Zf w' t (Y i))
        (Bfield K χ r₀ M δ h (alpha d e) f Zf src Y i j t w') :=
    funext fun Y => derivWithin_Eshift hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ h
      (alpha d e) src i j ht hu Y
  rw [eF']
  have hτ : 0 < t - u := by linarith
  have hAV : Continuous fun q : ℝ × Phase d => velJacV Zf u q.1 q.2 :=
    (LemFieldderAux.blkL (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))).continuous.comp
      (hJ.comp (continuous_const.prodMk continuous_id))
  have hδw : ∀ w' ∈ Icc u t, 0 ≤ |u - w'| ∧ |u - w'| ≤ h ∧ |u - w'| ≤ t - u := fun w' hw' => by
    refine ⟨abs_nonneg _, ?_, ?_⟩ <;> rw [abs_sub_comm, abs_of_nonneg (by linarith [hw'.1])] <;>
      linarith [hw'.2]
  have hsq : ∀ w' : ℝ, (u - w') ^ 2 = |u - w'| ^ 2 := fun w' => (sq_abs _).symm
  have hwT : ∀ w' ∈ uIcc u t, w' ∈ Icc (0 : ℝ) T := fun w' hw' => uIcc_subset_Icc huT ht hw'
  -- the two matrices
  have hAEb : ∀ w' ∈ uIcc u t, ∀ z, ‖LemFieldderAux.velJacAt Zf u w' z‖ ≤ Cq * |u - w'| :=
    fun w' hw' z => velJacAt_norm_le z (hq u huT w' (hwT w' hw') z z).1
  have hAEl : ∀ w' ∈ uIcc u t, ∀ z z', ‖LemFieldderAux.velJacAt Zf u w' z -
      LemFieldderAux.velJacAt Zf u w' z'‖ ≤ Cq * (u - w') ^ 2 * ‖z - z'‖ := fun w' hw' z z' => by
    have := (hq u huT w' (hwT w' hw') z z').2.1
    rw [LemFieldderAux.blkL_apply, LemFieldderAux.blkL_apply] at this
    exact this
  have hAV : Continuous fun q : ℝ × Phase d => velJacV Zf u q.1 q.2 :=
    (LemFieldderAux.blkL (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))).continuous.comp
      (hJ.comp (continuous_const.prodMk continuous_id))
  have hAVb : ∀ w' ∈ uIcc u t, ∀ z, ‖velJacV Zf u w' z‖ ≤ L := fun w' _ z =>
    (LemFieldderAux.norm_blkL_le LemFieldderAux.norm_snd_le_one _).trans (hL _ _ _)
  have hAVl : ∀ w' ∈ uIcc u t, ∀ z z', ‖velJacV Zf u w' z - velJacV Zf u w' z'‖ ≤
      Cq * |u - w'| * ‖z - z'‖ := fun w' hw' z z' => by
    simp only [velJacV]
    rw [← map_sub]
    exact (LemFieldderAux.norm_blkL_le LemFieldderAux.norm_snd_le_one _).trans
      (hq u huT w' (hwT w' hw') z z').2.2
  have hcont1 : ContinuousOn (fun w' : ℝ => Cq * |u - w'|) (uIcc u t) := by fun_prop
  have hcont2 : ContinuousOn (fun w' : ℝ => Cq * (u - w') ^ 2) (uIcc u t) := by fun_prop
  have hcont3 : ContinuousOn (fun _ : ℝ => L) (uIcc u t) := continuousOn_const
  have hnn1 : ∀ w' ∈ uIcc u t, 0 ≤ Cq * |u - w'| := fun _ _ => by positivity
  have hnn2 : ∀ w' ∈ uIcc u t, 0 ≤ Cq * (u - w') ^ 2 := fun _ _ => by positivity
  -- embeddings
  have hXC : ∀ k, ContDiff ℝ 1 (fun x : Pos d => (x, (Z k).2)) := fun k =>
    contDiff_id.prodMk contDiff_const
  have hXD : ∀ k (x : Pos d), HasFDerivAt (fun x : Pos d => (x, (Z k).2))
      (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) x := fun k x => hasFDerivAt_prodMk_left x _
  have hVC : ∀ k, ContDiff ℝ 1 (fun v : Pos d => ((Z k).1, v)) := fun k =>
    contDiff_const.prodMk contDiff_id
  have hVD : ∀ k (v : Pos d), HasFDerivAt (fun v : Pos d => ((Z k).1, v))
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) v := fun k v => hasFDerivAt_prodMk_right _ v
  have hinl := ContinuousLinearMap.norm_inl_le_one ℝ (Pos d) (Pos d)
  have hinr := ContinuousLinearMap.norm_inr_le_one ℝ (Pos d) (Pos d)
  have hNε : ∀ y : ℝ, (N : ℝ) * (y / N) = y := fun y => by field_simp
  have hεx : 0 < x / N := div_pos hx0 hN0
  have hεv : 0 < (t - u) * x / N := div_pos (mul_pos hτ hx0) hN0
  have hBn : ∀ w', 0 ≤ ‖Bfield K χ r₀ M δ h (alpha d e) f Zf src Z i j t w'‖ := fun _ => norm_nonneg _
  have hSn : ∀ w' (P : Pos d →L[ℝ] Phase d), 0 ≤ ∑ k, ‖(fderiv ℝ (fun p : Phase d =>
      Bfield K χ r₀ M δ h (alpha d e) f Zf src (Function.update Z k p) i j t w') (Z k)).comp P‖ :=
    fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- ∂_u E, positions
  obtain ⟨Lx', hLx', hsx'⟩ := dir_calm hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hAV hut huT ht hcont3
    hcont1 hnn1 hAVb hAVl hLn hDf hL hr₀ hM δ h (alpha d e) src Z i j hXC hXD hinl
    (x₀ := fun k => (Z k).1) (fun k => rfl) hGi (c := (Cq * L + L) * h⁻¹) (by positivity) hX hεx
    (fun w' hw' => by
      obtain ⟨h1, h2, -⟩ := hδw w' hw'
      exact ineq_Eux hCq hLn (hBn w') (hSn w' _) (hSn w' _) h1 h2 hh hh1 (hG3 w' hw'))
  -- ∂_u E, velocities
  obtain ⟨Lv', hLv', hsv'⟩ := dir_calm hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hAV hut huT ht hcont3
    hcont1 hnn1 hAVb hAVl hLn hDf hL hr₀ hM δ h (alpha d e) src Z i j hVC hVD hinr
    (x₀ := fun k => (Z k).2) (fun k => rfl) hGi (c := Cq * L + L) (by positivity) hX hεx
    (fun w' hw' => by
      obtain ⟨h1, h2, -⟩ := hδw w' hw'
      exact ineq_Euv hCq hLn (hBn w') (hSn w' _) (hSn w' _) h1 h2 (hG3 w' hw'))
  have hhi : 1 ≤ h⁻¹ := one_le_inv_iff₀.2 ⟨hh, hh1⟩
  refine ⟨Lx', Lv', hLx', hLv', ?_, ?_⟩
  · rw [hNε] at hsx'
    refine hsx'.trans ?_
    have : x ≤ h⁻¹ * x := le_mul_of_one_le_left hx0.le hhi
    have e : (Cq * L + L) * h⁻¹ * (CP * x) + x = (Cq * L + L) * CP * (h⁻¹ * x) + x := by ring
    have e2 : ((Cq * L + L) * CP + 1) * h⁻¹ * x = (Cq * L + L) * CP * (h⁻¹ * x) + h⁻¹ * x := by ring
    rw [e, e2]; linarith
  · rw [hNε] at hsv'
    refine hsv'.trans (le_of_eq ?_)
    ring

/-- **S4 (eq:ED, l.1986-2020), third range `H = h`.** -/
theorem shift_ED (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ h M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N h M → ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N),
      ∀ a ≤ (2 : ℝ), ∀ Z : Config d N, GoodEvent a e r₀ δ h M Zf t src Z → ∀ i j : Fin N,
      ∀ u ∈ Icc (max (t - h) 0) t,
      ‖Eshift K χ r₀ M δ h (alpha d e) f Zf src Z i j t u‖ ≤ C * (N : ℝ) ^ (-(δ / 4)) ∧
      ∃ (Lx Lv Lx' Lv' : Fin N → ℝ) (E' : Pos d),
        (∀ k, CalmX (fun Y => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u) Z k (Lx k)) ∧
        (∀ k, CalmV (fun Y => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u) Z k (Lv k)) ∧
        HasDerivWithinAt (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Z i j t u') E'
          (Icc (max (t - h) 0) t) u ∧
        (∀ k, CalmX (fun Y => derivWithin (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u')
          (Icc (max (t - h) 0) t) u) Z k (Lx' k)) ∧
        (∀ k, CalmV (fun Y => derivWithin (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u')
          (Icc (max (t - h) 0) t) u) Z k (Lv' k)) ∧
        ∑ k, Lx k ≤ C * (N : ℝ) ^ (-(δ / 4)) ∧
        ∑ k, Lv k ≤ C * (t - u) * (N : ℝ) ^ (-(δ / 4)) ∧
        ∑ k, Lx' k ≤ C * h⁻¹ * (N : ℝ) ^ (-(δ / 4)) ∧
        ∑ k, Lv' k ≤ C * (N : ℝ) ^ (-(δ / 4)) := by
  have hd : 2 ≤ d := by omega
  intro δ _ _
  obtain ⟨CE1, hCE1, hE1⟩ := Eshift_norm_le hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hαs hr₀
  obtain ⟨CE, hCE, hEc⟩ := ED_E_calm hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hαs hr₀
  obtain ⟨CU, hCU, hUc⟩ := ED_Eu_calm hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hαs hr₀
  refine ⟨CE1 + CE + CU, by positivity, 0, fun N _ h M hR t ht src a ha Z hG i j u hu => ?_⟩
  obtain ⟨hN2, hM, hh, -, -, -, -, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < (N : ℝ) ^ (-(δ / 4)) := Real.rpow_pos_of_pos hN0 _
  have hut : u ≤ t := hu.2
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  have hsubI : Icc (max (t - h) 0) t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc (le_max_right _ _) ht.2
  refine ⟨(hE1 κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu).trans
    (mul_le_mul_of_nonneg_right (by linarith) hx0.le), ?_⟩
  have hEder := (Eshift_hasDerivWithinAt hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM δ h
    (alpha d e) src Z i j ht huT).mono hsubI
  rcases eq_or_lt_of_le hut with hut' | hut'
  · -- `u = t`: every quantity vanishes
    subst hut'
    have hz : ∀ k, ∀ {V : Config d N → Pos d} (L' : ℝ), 0 ≤ L' →
        (∀ Y, V Y = 0) → CalmX V Z k L' ∧ CalmV V Z k L' := by
      intro k V L' hL' hV
      refine ⟨Eventually.of_forall fun x => ?_, Eventually.of_forall fun x => ?_⟩ <;>
      · rw [hV, hV, sub_self, norm_zero]; exact mul_nonneg hL' (norm_nonneg _)
    have h0 : ∀ Y : Config d N, Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j u u = 0 := fun Y => by
      simp only [Eshift, intervalIntegral.integral_same, neg_zero]
    have h0' : ∀ Y : Config d N, derivWithin (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j u u')
        (Icc (max (u - h) 0) u) u = 0 := fun Y => by
      rw [derivWithin_Eshift hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM δ h (alpha d e) src i j ht hu Y,
        intervalIntegral.integral_same, neg_zero]
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, _,
      fun k => (hz k 0 le_rfl h0).1, fun k => (hz k 0 le_rfl h0).2, hEder,
      fun k => (hz k 0 le_rfl h0').1, fun k => (hz k 0 le_rfl h0').2, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Finset.sum_const_zero, sub_self, mul_zero, zero_mul]
      have hC0 : 0 < CE1 + CE + CU := by linarith
      nlinarith [mul_pos hC0 hx0, mul_pos (mul_pos hC0 (inv_pos.2 hh)) hx0]
  obtain ⟨Lx, Lv, hLx, hLv, hsx, hsv⟩ := hEc κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu hut'
  obtain ⟨Lx', Lv', hLx', hLv', hsx', hsv'⟩ := hUc κ K₀ δ h M N hκ hR t ht src a ha Z hG i j u hu hut'
  have hτ : 0 ≤ t - u := by linarith
  have hC1 : CE ≤ CE1 + CE + CU := by linarith
  have hC2 : CU ≤ CE1 + CE + CU := by linarith
  refine ⟨Lx, Lv, Lx', Lv', _, hLx, hLv, hEder, hLx', hLv', ?_, ?_, ?_, ?_⟩
  · exact hsx.trans (mul_le_mul_of_nonneg_right hC1 hx0.le)
  · refine hsv.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC1 (mul_nonneg hτ hx0.le)
  · refine hsx'.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC2 (mul_nonneg (inv_nonneg.2 hh.le) hx0.le)
  · exact hsv'.trans (mul_le_mul_of_nonneg_right hC2 hx0.le)

end Assembly

end KineticRiesz.Impl.LaneC.ShiftsAux
