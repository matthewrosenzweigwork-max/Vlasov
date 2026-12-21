module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertDer

/-!
# prop:gradient G2 (e): eq:hilbert, assembly (source l.2408-2462)

`hilbert_bounds` is the G2 interface (Workers/B/shared/G2_hilbert_interface.lean.txt, 1157afec), statement verbatim.
Clauses 1-2 come from `hilbert_app`, clause 3 from `hilbert_der`. Their internal hypotheses `H ≤ τ₀` and `H ≤ 1`
are discharged here from `H ≤ N^{-κ}` (ShiftRegime) for `N ≥ N₀` (P52-1). The helper hypotheses `0 < e < 1/2`
(LANES 41) are discharged at the prop_gradient provider from IsTableRow.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **G2 (eq:hilbert)**, source l.2413-2422: the three Hilbert-space bounds for `A_I`. -/
theorem hilbert_bounds :
  ∀ (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2),
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
    ∀ (I : Finset (Fin N)) (ξ : ℝ → ℝ), Measurable ξ → (∀ u, |ξ u| ≤ 1) →
    let A : Phase d → Config d N → Pos d := fun z Z =>
      ((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, H⁻¹ • ∫ u in (max (t - H) 0)..t,
        ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t z) (flowAt Zf u t (Z k))
    let Zb : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)
    let Bb : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e))
    -- sup_z ‖A_I(z)‖_{L²_I} ≤ C Z
    (∀ z : Phase d, ∫⁻ Z, ‖A z Z‖ₑ ^ 2 ∂(densAtN f t N) ≤ ENNReal.ofReal ((C * Zb) ^ 2)) ∧
    -- ‖‖A_I‖_ℋ‖_{L⁴_I} ≤ C Z, ℋ = L²(ω_t² dz)
    (∫⁻ Z, (∫⁻ z, ‖A z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤
      ENNReal.ofReal ((C * Zb) ^ 4)) ∧
    -- ‖‖H ∇_v A_I‖_ℋ‖_{L⁴_I} ≤ C B
    (∫⁻ Z, (∫⁻ z, ‖H • fderiv ℝ (fun v : Pos d => A (z.1, v) Z) z.2‖ₑ ^ 2 *
        ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤
      ENNReal.ofReal ((C * Bb) ^ 4)) := by
  intro hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T _hT f Φ hf Zf hZ χ hχ r₀ hr₀ _hr₀d e κ K₀ hκ hαs he he2
    δ _hδ0 _hδ1
  have hd : 2 ≤ d := by omega
  obtain ⟨C1, hC1, τ1, hτ1, happ⟩ := hilbert_app hd hs0 hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hαs he he2
  obtain ⟨C2, hC2, τ2, hτ2, hder⟩ := hilbert_der hd hs0 hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hαs he he2
  have hτ0 : 0 < min (min τ1 τ2) 1 := lt_min (lt_min hτ1 hτ2) one_pos
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-κ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 _ hτ0)
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), N₀,
    fun N hN H M hreg t ht I ξ hξm hξ => ?_⟩
  obtain ⟨hN2, -, -, -, -, hNM, hMH, hHN, -⟩ := id hreg
  have hN0 : (0 : ℝ) < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hNM
  have hH : 0 < H := hM.trans_le hMH
  have hHτ : H ≤ min (min τ1 τ2) 1 := hHN.trans (hN₀ N hN).le
  have hH1 : H ≤ 1 := hHτ.trans (min_le_right _ _)
  have hHτ1 : H ≤ τ1 := hHτ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hHτ2 : H ≤ τ2 := hHτ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hA := happ κ K₀ δ H M N hreg hHτ1 hH1 t ht I ξ hξm hξ
  have hB := hder κ K₀ δ H M N hκ hreg hHτ2 hH1 t ht I ξ hξm hξ
  intro A Zb Bb
  have hZb : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e) :=
    mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hH.le _)
  have hBb : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hH.le _))
      (Real.rpow_nonneg hM.le _)
  have mono : ∀ {c x : ℝ} (k : ℕ), 0 ≤ c → c ≤ max C1 C2 → 0 ≤ x →
      ENNReal.ofReal ((c * x) ^ k) ≤ ENNReal.ofReal ((max C1 C2 * x) ^ k) := fun k hc hcC hx =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hc hx) (mul_le_mul_of_nonneg_right hcC hx) k)
  exact ⟨fun z => (hA.1 z).trans (mono 2 hC1.le (le_max_left _ _) hZb),
    hA.2.trans (mono 4 hC1.le (le_max_left _ _) hZb),
    hB.trans (mono 4 hC2.le (le_max_right _ _) hBb)⟩

end KineticRiesz.Impl.LaneC.PropGradientAux
