module


public import KineticRiesz.Impl.LaneC.LemPairG
public import KineticRiesz.Impl.LaneC.LemPairB2

/-!
# lem:pair: the pointwise bound on `G_u` along the pair path (l.1392-1395)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- `|G_u(z₁(u), z₂(u))| ≤ C r^{-(1+s)} Σ₁ 1_{|Y(u)| ≤ 2r}` with `Σ₁ = σ_t[b](z₁)`: the kernel bound,
the score bound `|ℓ_u[b]| ≤ C σ_u[b]` and the comparability `σ_u[b](z₁(u)) ≤ (1+K) σ_t[b](z₁)`. -/
theorem pairG_path_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {s CK r b lam CS Kc u₀ t : ℝ} {cutoff : Bool} {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hs : 0 ≤ s) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hb : 0 < b) (hCS : 0 ≤ CS) (hKc : 0 ≤ Kc)
    (ha01 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z)
    (hS : ∀ u ∈ Icc u₀ t, ∀ z, ‖ψ (a u z / b) • velScore (f u) z‖ ≤ CS * (a u z + b)⁻¹)
    (hcomp : ∀ zz, ∀ u ∈ Icc u₀ t, |a u (P zz u).1 - a t zz.1| ≤ Kc * b) (ht : t ∈ Icc u₀ t)
    (zz : Phase d × Phase d) {u : ℝ} (hu : u ∈ Icc u₀ t) :
    ‖pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2‖ₑ ≤
      ENNReal.ofReal (CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * CS * (1 + Kc)) *
        ENNReal.ofReal ((a t zz.1 + b)⁻¹) *
        (closedBall (0 : Pos d) (2 * r)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) := by
  have hK0 := hK 0 (Nat.zero_le _)
  have hCK : 0 ≤ CK := by
    let e : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    exact (norm_nonneg _).trans (by simpa using hK0.2 e he.ge)
  have hG := pairG_abs_le (K := K) hχ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2
  have hKr := Kr_norm_le hd hs hK hχ hr hr1 ((P zz u).1.1 - (P zz u).2.1)
  have hSc := hS u hu (P zz u).1
  have hσ := sigma_comparable (ha01 t ht zz.1) (ha01 u hu (P zz u).1) hb hKc
    (by rw [abs_sub_comm]; exact hcomp zz u hu)
  set I : ℝ := (closedBall (0 : Pos d) (2 * r)).indicator 1 ((P zz u).1.1 - (P zz u).2.1)
  have hI : (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      ((P zz u).1.1 - (P zz u).2.1) = ENNReal.ofReal I := by
    simp only [I]
    by_cases h : (P zz u).1.1 - (P zz u).2.1 ∈ closedBall (0 : Pos d) (2 * r)
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  have hI0 : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
  have hpos1 : 0 ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) := by positivity
  have hσ0 : 0 ≤ (a t zz.1 + b)⁻¹ := inv_nonneg.2 (by linarith [ha01 t ht zz.1])
  have hσu0 : 0 ≤ (a u (P zz u).1 + b)⁻¹ := inv_nonneg.2 (by linarith [ha01 u hu (P zz u).1])
  rw [hI, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs]
  calc |pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2|
      ≤ ‖Kr K χ r ((P zz u).1.1 - (P zz u).2.1)‖ *
          ‖ψ (a u (P zz u).1 / b) • velScore (f u) (P zz u).1‖ := hG
    _ ≤ (CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * I) * (CS * (a u (P zz u).1 + b)⁻¹) :=
        mul_le_mul hKr hSc (norm_nonneg _) (by positivity)
    _ ≤ (CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * I) * (CS * ((1 + Kc) * (a t zz.1 + b)⁻¹)) := by
        gcongr
    _ = _ := by ring

/-- The occupation set `E = {u ∈ [u₀,t] : |Y(u)| ≤ 2r}` has `|E| ≤ 12 r / |W(u)|` for `u ∈ E`. -/
theorem pair_E_volume {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t r : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8)
    (zz : Phase d × Phase d) {u : ℝ} (hu : u ∈ Icc u₀ t)
    (hYu : ‖(P zz u).1.1 - (P zz u).2.1‖ ≤ 2 * r) (hWu : 0 < ‖(P zz u).1.2 - (P zz u).2.2‖) :
    volume {s | s ∈ Icc u₀ t ∧ ‖(P zz s).1.1 - (P zz s).2.1‖ ≤ 2 * r} ≤
      ENNReal.ofReal (12 * r / ‖(P zz u).1.2 - (P zz u).2.2‖) := by
  obtain ⟨hY, hW⟩ := pairPath_relative hP zz
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hΛ : 0 ≤ (L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR) := by positivity
  have hG : ∀ y, ‖KR K χ R y‖ ≤ (LR : ℝ) * ‖y‖ := fun y => by
    have := hKR.dist_le_mul y 0
    rwa [KR_zero hχ, dist_zero_right, dist_zero_right] at this
  exact (geo_occupation hΛ hY hW (fun s hs => rel_accel_le (hF s hs) hG hN _ _) hsmall hu hYu
    hWu).2

/-- The supremum bound with the velocity cutoff (l.1356-1359):
`|B_t| ≤ 12 r M₀ (1+K)² / λ` when `|G_u| ≤ M₀ σ_u[b](z₁(u))` and `σ` is `(1+K)`-comparable. -/
theorem pairB_sup_le {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {f : ℝ → Phase d → ℝ}
    {a : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h r b lam M₀ Kc : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8)
    (hh : 0 < h) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h) (hr : 0 < r) (hb : 0 < b) (hlam : 0 < lam)
    (hM₀ : 0 ≤ M₀) (hKc : 0 ≤ Kc) (ha01 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z)
    (hGb : ∀ zz, ∀ u ∈ Icc u₀ t,
      |pairG K χ ψ r b lam true (f u) (a u) (P zz u).1 (P zz u).2| ≤
        M₀ * (a u (P zz u).1 + b)⁻¹ *
          (closedBall (0 : Pos d) (2 * r)).indicator 1 ((P zz u).1.1 - (P zz u).2.1))
    (hcomp : ∀ zz, ∀ u ∈ Icc u₀ t, |a u (P zz u).1 - a t zz.1| ≤ Kc * b)
    (zz : Phase d × Phase d) :
    |pairB K χ ψ f a r b lam h u₀ t true P zz| ≤ 12 * r * M₀ * (1 + Kc) ^ 2 / lam := by
  have ht : t ∈ Icc u₀ t := ⟨hut, le_rfl⟩
  set G : ℝ → ℝ := fun u => pairG K χ ψ r b lam true (f u) (a u) (P zz u).1 (P zz u).2 with hGdef
  set E : Set ℝ := {s | s ∈ Icc u₀ t ∧ ‖(P zz s).1.1 - (P zz s).2.1‖ ≤ 2 * r} with hEdef
  have hB := (pairB_pairA_enorm_le (K := K) (χ := χ) ψ f a r b lam h u₀ t true P zz hh hut hth).1
  have hbound0 : 0 ≤ 12 * r * M₀ * (1 + Kc) ^ 2 / lam := by positivity
  have hGE : ∀ u ∈ Icc u₀ t, u ∉ E → G u = 0 := by
    intro u hu hE
    have hY : ¬‖(P zz u).1.1 - (P zz u).2.1‖ ≤ 2 * r := fun h' => hE ⟨hu, h'⟩
    have := hGb zz u hu
    rw [indicator_of_notMem (by simpa [mem_closedBall, dist_zero_right] using hY), mul_zero] at this
    exact abs_nonpos_iff.1 this
  by_cases hex : ∃ u ∈ E, G u ≠ 0
  · obtain ⟨us, hus, hGus⟩ := hex
    set Sg : ℝ := (a us (P zz us).1 + b)⁻¹ with hSg
    have hSg0 : 0 < Sg := inv_pos.2 (by linarith [ha01 us hus.1 (P zz us).1])
    -- the cutoff is active at `us`
    have hWs : lam * Sg ≤ ‖(P zz us).1.2 - (P zz us).2.2‖ := by
      have hfac : (1 - χ ((lam * Sg)⁻¹ • ((P zz us).1.2 - (P zz us).2.2))) ≠ 0 := by
        intro h0; apply hGus; simp only [hGdef, pairG, if_true]; rw [← hSg, h0, mul_zero]
      by_contra hlt
      push_neg at hlt
      apply hfac
      rw [hχ.2.2.2.1 _ ?_, sub_self]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), inv_mul_lt_iff₀
        (by positivity), mul_one]
      exact hlt
    have hWpos : 0 < ‖(P zz us).1.2 - (P zz us).2.2‖ := lt_of_lt_of_le (by positivity) hWs
    have hvol := pair_E_volume hχ hP hF hKR hN hsmall zz hus.1 hus.2 hWpos
    have hvol' : volume E ≤ ENNReal.ofReal (12 * r / (lam * Sg)) :=
      hvol.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by linarith)
        (by positivity) hWs))
    -- pointwise bound on `E`
    have hpt : ∀ u ∈ Icc u₀ t, ‖G u‖ₑ ≤ E.indicator (fun _ => ENNReal.ofReal
        (M₀ * ((1 + Kc) ^ 2 * Sg))) u := by
      intro u hu
      by_cases huE : u ∈ E
      · rw [indicator_of_mem huE, ← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hGb zz u hu
        rw [indicator_of_mem (by simpa [mem_closedBall, dist_zero_right] using huE.2),
          Pi.one_apply, mul_one] at h1
        have hc1 := sigma_comparable (ha01 t ht zz.1) (ha01 u hu (P zz u).1) hb hKc
          (by rw [abs_sub_comm]; exact hcomp zz u hu)
        have hc2 := sigma_comparable (ha01 us hus.1 (P zz us).1) (ha01 t ht zz.1) hb hKc
          (hcomp zz us hus.1)
        rw [Real.norm_eq_abs]
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM₀)
        calc (a u (P zz u).1 + b)⁻¹ ≤ (1 + Kc) * (a t zz.1 + b)⁻¹ := hc1
          _ ≤ (1 + Kc) * ((1 + Kc) * Sg) := by gcongr
          _ = (1 + Kc) ^ 2 * Sg := by ring
      · rw [indicator_of_notMem huE, hGE u hu huE, enorm_zero]
    have hint : ∫⁻ u in Icc u₀ t, ‖G u‖ₑ ≤
        ENNReal.ofReal (M₀ * ((1 + Kc) ^ 2 * Sg)) * volume E := by
      have hEsub : E ⊆ Icc u₀ t := fun s hs => hs.1
      calc ∫⁻ u in Icc u₀ t, ‖G u‖ₑ ≤ ∫⁻ u in Icc u₀ t, E.indicator (fun _ => ENNReal.ofReal
            (M₀ * ((1 + Kc) ^ 2 * Sg))) u := setLIntegral_mono' measurableSet_Icc hpt
        _ ≤ ∫⁻ u, E.indicator (fun _ => ENNReal.ofReal (M₀ * ((1 + Kc) ^ 2 * Sg))) u :=
            setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal (M₀ * ((1 + Kc) ^ 2 * Sg)) * volume E :=
            lintegral_indicator_const_le _ _
    have hfin : ‖pairB K χ ψ f a r b lam h u₀ t true P zz‖ₑ ≤
        ENNReal.ofReal (12 * r * M₀ * (1 + Kc) ^ 2 / lam) := by
      refine hB.trans (hint.trans ?_)
      calc ENNReal.ofReal (M₀ * ((1 + Kc) ^ 2 * Sg)) * volume E
          ≤ ENNReal.ofReal (M₀ * ((1 + Kc) ^ 2 * Sg)) * ENNReal.ofReal (12 * r / (lam * Sg)) :=
            by gcongr
        _ = ENNReal.ofReal (12 * r * M₀ * (1 + Kc) ^ 2 / lam) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs] at hfin
    exact (ENNReal.ofReal_le_ofReal_iff hbound0).1 hfin
  · push_neg at hex
    have h0 : ∫⁻ u in Icc u₀ t, ‖G u‖ₑ = 0 := by
      rw [← lintegral_zero (μ := volume.restrict (Icc u₀ t))]
      refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      by_cases huE : u ∈ E
      · rw [hex u huE, enorm_zero]
      · rw [hGE u hu huE, enorm_zero]
    have := hB.trans (le_of_eq h0)
    rw [nonpos_iff_eq_zero, enorm_eq_zero] at this
    rw [this, abs_zero]; exact hbound0

end KineticRiesz.Impl.LaneC.LemPairAux
