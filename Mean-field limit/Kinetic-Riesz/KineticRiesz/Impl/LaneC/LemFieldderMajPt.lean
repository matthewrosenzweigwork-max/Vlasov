module

public import KineticRiesz.Impl.LaneC.ShiftsPointwise

/-!
# lem:fieldder majorant, pointwise part (l.2205-2212)

The integrand of `J'_{ik}`: `g` of eq:g (l.1876-1880) with `H` changed to `σ = t - w` in the term
`H L^{-α-1}` only, plus the extra integrand `H L^{-α}` (with the speed restriction of `g`) for the
derivative of the matrix. We prove the pointwise bound
`σ|∇ₓK♮| + |∇ᵥK♮| + H|K♮| ≤ C g'_σ` for `0 ≤ σ ≤ H`, uniformly in `N, δ, H, M, σ`.
The proof is lane B's `Ksharp_pointwise_le` (l.1880) with the prefactor of the position
derivative decoupled from the `H` inside `δ_L`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- The integrand `g'_σ` of `J'` (l.2205-2210), constant one, dyadic `M ≤ L ≤ r₀` as in `Ksharp`. -/
@[expose] def gPrime (N δ H α M r₀ σ : ℝ) (z z' : Phase d) : ℝ :=
  H + ∑' m : ℕ, if M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ then
    posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
      ((σ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) + H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) *
          fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2) +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)) else 0

/-- `gPrime` as a finite sum. -/
theorem gPrime_eq_sum (N δ H α r₀ σ : ℝ) {M : ℝ} {n : ℕ}
    (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (z z' : Phase d) :
    gPrime N δ H α M r₀ σ z z' = H + ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
      ((σ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) + H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) *
          fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2) +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)) := by
  unfold gPrime
  rw [Finset.sum_filter]
  congr 1
  refine tsum_eq_sum fun m hm => ?_
  have hmn : n ≤ m := by simpa using hm
  rw [if_neg]
  exact fun h => absurd h.1 (not_le.2 (hn m hmn))

/-- One dyadic term of `gPrime` is nonnegative. -/
theorem gPrime_term_nonneg {N δ H α σ L : ℝ} (hN : 0 < N) (hH : 0 ≤ H) (hσ : 0 ≤ σ) (hL : 0 < L)
    (y p : Pos d) (hδ : 0 < deltaL N δ H α L) :
    0 ≤ posMaj L y * ((σ * L ^ (-α - 1) + H * L ^ (-α)) * fastMaj (deltaL N δ H α L) p +
        L ^ (-α) * (deltaL N δ H α L)⁻¹ * bandMaj (deltaL N δ H α L) p) := by
  have := posMaj_nonneg L y; have := fastMaj_nonneg (deltaL N δ H α L) p
  have := bandMaj_nonneg (deltaL N δ H α L) p; have := inv_pos.2 hδ
  have := Real.rpow_nonneg hL.le (-α - 1); have := Real.rpow_nonneg hL.le (-α)
  positivity

/-- `gPrime ≥ 0` (for `δ_L > 0`). -/
theorem gPrime_nonneg {N δ H α M r₀ σ : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M) (hσ : 0 ≤ σ)
    (z z' : Phase d) : 0 ≤ gPrime N δ H α M r₀ σ z z' := by
  obtain ⟨n, hn⟩ := exists_dyadic_bound hM
  rw [gPrime_eq_sum N δ H α r₀ σ hn]
  refine add_nonneg hH.le (Finset.sum_nonneg fun m _ => ?_)
  have hL : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
  exact gPrime_term_nonneg hN hH.le hσ hL _ _ (by unfold deltaL; positivity)

/-- The matrix-derivative term: `H|1-χ(p/δ_L)||K_L| ≤ A posMaj (H L^{-α} fastMaj)`. -/
theorem hterm_le {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {A α : ℝ} (hA : 0 ≤ A) {L δL H : ℝ}
    (hL : 0 < L) (hδ : 0 < δL) (hH : 0 ≤ H) (y p : Pos d) {kr : ℝ} (hkr0 : 0 ≤ kr)
    (hkr : kr ≤ A * L ^ (-α)) (hvan : (‖y‖ < L / 2 ∨ 2 * L < ‖y‖) → kr = 0) :
    H * (|1 - χ (δL⁻¹ • p)| * kr) ≤ A * (posMaj L y * (H * L ^ (-α) * fastMaj δL p)) := by
  have hR0 : 0 ≤ A * (posMaj L y * (H * L ^ (-α) * fastMaj δL p)) := by
    have := posMaj_nonneg L y; have := fastMaj_nonneg δL p
    have := Real.rpow_nonneg hL.le (-α); positivity
  by_cases hy : ‖y‖ < L / 2 ∨ 2 * L < ‖y‖
  · rw [hvan hy]; simpa using hR0
  push Not at hy
  have hpos : posMaj L y = 1 := posMaj_eq_one hL hy.2
  have hδi : |δL⁻¹| = δL⁻¹ := abs_of_pos (inv_pos.2 hδ)
  have hnp : ‖δL⁻¹ • p‖ = δL⁻¹ * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, hδi]
  by_cases hp : ‖p‖ < δL
  · have hlt : ‖δL⁻¹ • p‖ < 1 := by
      rw [hnp, inv_mul_lt_iff₀ hδ]; linarith
    rw [hχ.2.2.2.1 _ hlt]; simpa using hR0
  push Not at hp
  rw [hpos, fastMaj_eq_one hδ hp]
  have ha := PairFlow.radialCutoff_mem_Icc hχ (δL⁻¹ • p)
  have ha1 : |1 - χ (δL⁻¹ • p)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
  calc H * (|1 - χ (δL⁻¹ • p)| * kr) ≤ H * (1 * (A * L ^ (-α))) := by gcongr
    _ = A * (1 * (H * L ^ (-α) * 1)) := by ring

/-- **Pointwise majorant of `J'`** (l.2205-2210): for `0 ≤ σ ≤ H`,
`σ|∇ₓK♮| + |∇ᵥK♮| + H|K♮| ≤ C g'_σ`, derivatives in the first point, `C` depending only on the data. -/
theorem Ksharp_pointwise_sigma (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) {α r₀ : ℝ} (hαs : 1 + s ≤ α) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N δ H M σ : ℝ, 0 < N → 0 < H → 0 < M → 0 ≤ σ → σ ≤ H →
      ∀ z z' : Phase d,
      σ * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, z.2) z') z.1‖ +
          ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (z.1, v) z') z.2‖ +
          H * ‖Ksharp K χ r₀ M N δ H α z z'‖ ≤
        C * gPrime N δ H α M r₀ σ z z' := by
  obtain ⟨B, hB0, hB⟩ := Kfar_bdd_lip hd hs hKreg hK hχ hr₀
  obtain ⟨A, hA0, hA⟩ := Kr_quant hd hs hKreg hK hχ hαs hr₀
  obtain ⟨Mχ, hMχ0, -, hMχ, -⟩ := LemPairAux.chi_data hχ
  set C' := A * (r₀ + 1) + Mχ * A with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨2 * B + (C' + A) + 1, by positivity, fun N δ H M σ hN hH hM hσ hσH z z' => ?_⟩
  obtain ⟨n, hn⟩ := exists_dyadic_bound hM
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  set y := z.1 - z'.1 with hy
  set p := z.2 - z'.2 with hp
  have hLm : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => by positivity
  have hδm : ∀ m : ℕ, 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := fun m => by
    unfold deltaL; have := hLm m; positivity
  have hrep : ∀ x v, Ksharp K χ r₀ M N δ H α (x, v) z' = Kfar K χ r₀ (x - z'.1) +
      ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (v - z'.2))) •
        Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (x - z'.1) := by
    intro x v
    rw [Ksharp_eq_sum K χ r₀ N δ H α hn, hS, Finset.sum_filter]
  have hKrd : ∀ m : ℕ, HasFDerivAt (Kr K χ ((2 : ℝ) ^ (-(m : ℝ))))
      (fderiv ℝ (Kr K χ ((2 : ℝ) ^ (-(m : ℝ)))) y) y := fun m =>
    (((Kr_contDiff hχ hKreg (hLm m)).differentiable (by norm_num)) y).hasFDerivAt
  have hKfd : HasFDerivAt (Kfar K χ r₀) (fderiv ℝ (Kfar K χ r₀) y) y :=
    (((Kfar_contDiff hχ hKreg hr₀).differentiable (by norm_num)) y).hasFDerivAt
  have hKfn : ‖fderiv ℝ (Kfar K χ r₀) y‖ ≤ B :=
    hKfd.le_of_lip' hB0 (Filter.Eventually.of_forall fun x => (hB x y).2)
  -- value
  have h1 : ‖Ksharp K χ r₀ M N δ H α z z'‖ ≤ B + ∑ m ∈ S,
      |1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)| *
        ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ := by
    have := hrep z.1 z.2
    simp only [Prod.mk.eta] at this
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add (hB y y).1 ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
  -- position derivative
  have h2 : ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, z.2) z') z.1‖ ≤ B + ∑ m ∈ S,
      |1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)| *
        ‖fderiv ℝ (Kr K χ ((2 : ℝ) ^ (-(m : ℝ)))) y‖ := by
    have hfun : (fun x => Ksharp K χ r₀ M N δ H α (x, z.2) z') = fun x =>
        Kfar K χ r₀ (x - z'.1) +
        ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)) •
          Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (x - z'.1) := funext fun x => hrep x z.2
    have hsub : HasFDerivAt (fun x : Pos d => x - z'.1) (ContinuousLinearMap.id ℝ (Pos d)) z.1 :=
      hasFDerivAt_sub_const _
    have hd1 := hKfd.comp z.1 hsub
    have hd2 := HasFDerivAt.fun_sum (u := S) fun m _ =>
      ((hKrd m).comp z.1 hsub).const_smul
        (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p))
    have hd : HasFDerivAt (fun x => Kfar K χ r₀ (x - z'.1) +
        ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)) •
          Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (x - z'.1))
        ((fderiv ℝ (Kfar K χ r₀) y).comp (ContinuousLinearMap.id ℝ (Pos d)) +
          ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)) •
            (fderiv ℝ (Kr K χ ((2 : ℝ) ^ (-(m : ℝ)))) y).comp
              (ContinuousLinearMap.id ℝ (Pos d))) z.1 := hd1.add hd2
    rw [hfun, hd.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [ContinuousLinearMap.comp_id]; exact hKfn
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [ContinuousLinearMap.comp_id, norm_smul, Real.norm_eq_abs]
  -- velocity derivative
  have h3 : ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (z.1, v) z') z.2‖ ≤ ∑ m ∈ S,
      ‖fderiv ℝ χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)‖ *
        |(deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹| * ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ := by
    choose Dv hDv hDvn using fun m : ℕ => velFactor_hasFDerivAt hχ
      (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ z'.2 (Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y) z.2
    have hfun : (fun v => Ksharp K χ r₀ M N δ H α (z.1, v) z') = fun v =>
        Kfar K χ r₀ y + ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ •
          (v - z'.2))) • Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y := funext fun v => hrep z.1 v
    have hd : HasFDerivAt (fun v => Kfar K χ r₀ y + ∑ m ∈ S, (1 - χ ((deltaL N δ H α
        ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (v - z'.2))) • Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y)
        (0 + ∑ m ∈ S, Dv m) z.2 :=
      (hasFDerivAt_const (Kfar K χ r₀ y) z.2).add
        (HasFDerivAt.fun_sum (u := S) fun m _ => hDv m)
    rw [hfun, hd.fderiv, zero_add]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hDvn m)
  -- termwise comparison
  set G : ℕ → ℝ := fun m => posMaj ((2 : ℝ) ^ (-(m : ℝ))) y *
      ((σ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) + H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) *
          fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p) with hG
  have hterm : ∀ m ∈ S,
      σ * (|1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)| *
          ‖fderiv ℝ (Kr K χ ((2 : ℝ) ^ (-(m : ℝ)))) y‖) +
        ‖fderiv ℝ χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)‖ *
          |(deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹| * ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ +
        H * (|1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)| *
          ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖) ≤ (C' + A) * G m := by
    intro m hm
    have hmr : (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ := (Finset.mem_filter.1 hm).2.2
    obtain ⟨q1, q2, q3⟩ := hA _ (hLm m) hmr y
    have t1 := term_le_gterm hχ hMχ0 hMχ hA0 (hLm m) hmr (hδm m) hσ y p (norm_nonneg _)
      (norm_nonneg _) q1 q2 fun hv => by
        obtain ⟨e1, e2⟩ := q3 hv
        rw [e1, e2, norm_zero, norm_zero]; exact ⟨rfl, rfl⟩
    have t2 := hterm_le hχ hA0 (hLm m) (hδm m) hH.le y p (norm_nonneg _) q1 fun hv => by
      rw [(q3 hv).1, norm_zero]
    set L := (2 : ℝ) ^ (-(m : ℝ))
    set δL := deltaL N δ H α L
    have hpm := posMaj_nonneg L y; have hfm := fastMaj_nonneg δL p
    have hbm := bandMaj_nonneg δL p; have hδi := inv_pos.2 (hδm m)
    have hL1 := Real.rpow_nonneg (hLm m).le (-α - 1); have hL0 := Real.rpow_nonneg (hLm m).le (-α)
    have hk0 : 0 ≤ σ * |1 - χ (δL⁻¹ • p)| * ‖Kr K χ L y‖ := by positivity
    have hGm : G m = posMaj L y * (σ * L ^ (-α - 1) * fastMaj δL p +
        L ^ (-α) * δL⁻¹ * bandMaj δL p) + posMaj L y * (H * L ^ (-α) * fastMaj δL p) := by
      simp only [hG]; ring
    have e1 : 0 ≤ posMaj L y * (σ * L ^ (-α - 1) * fastMaj δL p +
        L ^ (-α) * δL⁻¹ * bandMaj δL p) := by positivity
    have e2 : 0 ≤ posMaj L y * (H * L ^ (-α) * fastMaj δL p) := by positivity
    rw [hGm]
    have : σ * (|1 - χ (δL⁻¹ • p)| * ‖fderiv ℝ (Kr K χ L) y‖) =
        σ * |1 - χ (δL⁻¹ • p)| * ‖fderiv ℝ (Kr K χ L) y‖ := by ring
    rw [this]
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hG0 : 0 ≤ ∑ m ∈ S, G m := Finset.sum_nonneg fun m _ =>
    gPrime_term_nonneg hN hH.le hσ (hLm m) y p (hδm m)
  have hgrep : gPrime N δ H α M r₀ σ z z' = H + ∑ m ∈ S, G m := by
    rw [gPrime_eq_sum N δ H α r₀ σ hn]
  rw [hgrep]
  have e1 := mul_le_mul_of_nonneg_left h1 hH.le
  have e2 := mul_le_mul_of_nonneg_left h2 hσ
  rw [mul_add, Finset.mul_sum] at e1 e2
  have hσB : σ * B ≤ H * B := mul_le_mul_of_nonneg_right hσH hB0
  have hfin : 2 * H * B + (C' + A) * ∑ m ∈ S, G m ≤
      (2 * B + (C' + A) + 1) * (H + ∑ m ∈ S, G m) := by
    have := mul_nonneg hB0 hG0; have := mul_nonneg hH.le hC'0; nlinarith
  linarith

end KineticRiesz.Impl.LaneC.LemFieldderAux
