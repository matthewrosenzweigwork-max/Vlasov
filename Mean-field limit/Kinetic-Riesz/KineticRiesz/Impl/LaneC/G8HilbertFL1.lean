module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertField
public import KineticRiesz.Impl.LaneC.PropGradientHilbertHit

/-!
# prop:gradient G8 leaf B9 (author E): the single-source field in `L¹(ω_t²)` (source l.2722-2726)

`g8_hilbert_F_L1` (statement: `Workers/M/notes/G8_SPLIT.txt`, sha 4cdfe1cd): the `L¹` twin of the staged `hilbert_F_L2`,
identical binders, exponent `1`, bound `C` (no `H^{-e}`): `∫ ω_t² |F(q,·)| ≤ C`, `∫ ω_t² |F(·,q)| ≤ C`.
Route: the pointwise scale majorant of `hilbert_F_L2` (`Lsharp_norm_scales`, `lsharp_orient_pt`, `enorm_window_le`), Tonelli in
`(p, u)`, one hit per time (`single_hit`: `∫ ω_t² 1{|X_u p - c| ≤ ρ} ≤ C ρ^d`), and `Σ_m (2^{-m})^{ρ_{d,e}} ≤ 2` from `1 < ρ_{d,e}`
(`ShiftRegime`). The Cauchy–Schwarz step and the occupation bound of `hilbert_F_L2` are not needed.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `Σ_{m ∈ S} (2^{-m})^ρ ≤ 2` for `ρ ≥ 1`, `S ⊆ range n`. -/
theorem g8_sum_dyadic_le {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n) :
    ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ ρ ≤ 2 := by
  have h1 : ∀ m : ℕ, ((2 : ℝ) ^ (-(m : ℝ))) ^ ρ ≤ (1 / 2 : ℝ) ^ m := fun m => by
    have hL : (2 : ℝ) ^ (-(m : ℝ)) = (1 / 2 : ℝ) ^ m := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [hL]
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    have h1' : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ((1 / 2 : ℝ) ^ m) ^ ρ ≤ ((1 / 2 : ℝ) ^ m) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' h0 h1' (by norm_num) hρ
      _ = _ := Real.rpow_one _
  calc ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ ρ ≤ ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m :=
        (Finset.sum_le_sum fun m _ => h1 m).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hS fun m _ _ => by positivity)
    _ ≤ 2 := by
        have := sum_geometric_two_le n
        simpa [one_div] using this

/-- One orientation, abstractly (`L¹` form): a pointwise scale majorant and the per-time single-hit bound give
`∫ W |F| ≤ B |W| + A₁ C₁ 2^d Σ_m L_m^{d-α}`. -/
theorem g8_orient_L1 {W : Phase d → ℝ≥0∞} (hW : Measurable W) {Iw : ℝ}
    (hIw : ∫⁻ p, W p = ENNReal.ofReal Iw) {t₀ t H e B A₁ C₁ : ℝ} (hH : 0 < H)
    (ht : t₀ ≤ t) (htH : t - t₀ ≤ H) (hB : 0 ≤ B) (hA₁ : 0 ≤ A₁) (hC₁ : 0 ≤ C₁) {S : Finset ℕ}
    {I : ℕ → Phase d → ℝ → ℝ≥0∞} (hIm : ∀ m, Measurable (Function.uncurry (I m)))
    (hhit : ∀ m ∈ S, ∀ u ∈ Ioc t₀ t, ∫⁻ p, W p * I m p u ≤
      ENNReal.ofReal (C₁ * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d))
    {ξ : ℝ → ℝ} (hξ : ∀ u, |ξ u| ≤ 1) {G : Phase d → ℝ → Pos d}
    (hG : ∀ p, ∀ u ∈ Ioc t₀ t, ‖G p u‖ₑ ≤ ENNReal.ofReal B +
      ∑ m ∈ S, ENNReal.ofReal (A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e))) * I m p u) :
    ∫⁻ p, W p * ‖H⁻¹ • ∫ u in t₀..t, ξ u • G p u‖ₑ ≤
      ENNReal.ofReal (B * Iw) + ∑ m ∈ S,
        ENNReal.ofReal (A₁ * C₁ * 2 ^ d * ((2 : ℝ) ^ (-(m : ℝ))) ^ ((d : ℝ) - alpha d e)) := by
  have hLpos : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => by positivity
  have ha : ∀ m : ℕ, 0 ≤ A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) := fun m =>
    mul_nonneg hA₁ (Real.rpow_nonneg (hLpos m).le _)
  have hIu : ∀ p m, Measurable (I m p) := fun p m => (hIm m).comp measurable_prodMk_left
  set J : ℕ → Phase d → ℝ≥0∞ := fun m p => ∫⁻ u in Ioc t₀ t, I m p u with hJ
  have hJm : ∀ m, Measurable (J m) := fun m =>
    (hIm m).lintegral_prod_right' (ν := volume.restrict (Ioc t₀ t))
  have hpt : ∀ p, W p * ‖H⁻¹ • ∫ u in t₀..t, ξ u • G p u‖ₑ ≤
      W p * ENNReal.ofReal B + ∑ m ∈ S, ENNReal.ofReal (A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) * H⁻¹) *
        (W p * J m p) := fun p => by
    have h := enorm_window_le hH ht htH hξ ha (hIu p) (hG p)
    calc W p * ‖H⁻¹ • ∫ u in t₀..t, ξ u • G p u‖ₑ ≤ W p * (ENNReal.ofReal B + ∑ m ∈ S,
          ENNReal.ofReal (A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) * H⁻¹) * J m p) := mul_le_mul' le_rfl h
      _ = _ := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun m _ => by ring
  have hvol : volume (Ioc t₀ t) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal htH
  have hWJ : ∀ m ∈ S, ∫⁻ p, W p * J m p ≤ ENNReal.ofReal (C₁ * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d) * ENNReal.ofReal H := by
    intro m hm
    have e1 : ∫⁻ p, W p * J m p = ∫⁻ u in Ioc t₀ t, ∫⁻ p, W p * I m p u := by
      have : ∀ p, W p * J m p = ∫⁻ u in Ioc t₀ t, W p * I m p u := fun p =>
        (lintegral_const_mul _ (hIu p m)).symm
      simp_rw [this]
      exact lintegral_lintegral_swap ((hW.comp measurable_fst).mul (hIm m)).aemeasurable
    rw [e1]
    calc ∫⁻ u in Ioc t₀ t, ∫⁻ p, W p * I m p u ≤
          ∫⁻ u in Ioc t₀ t, ENNReal.ofReal (C₁ * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d) :=
          setLIntegral_mono' measurableSet_Ioc fun u hu => hhit m hm u hu
      _ = ENNReal.ofReal (C₁ * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d) * volume (Ioc t₀ t) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := mul_le_mul' le_rfl hvol
  have hm1 : Measurable fun p => W p * ENNReal.ofReal B := hW.mul_const _
  have hm2 : ∀ m : ℕ, Measurable fun p =>
      ENNReal.ofReal (A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) * H⁻¹) * (W p * J m p) := fun m =>
    (hW.mul (hJm m)).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hm1, lintegral_finsetSum _ fun m _ => hm2 m, lintegral_mul_const _ hW, hIw,
    mul_comm, ← ENNReal.ofReal_mul hB]
  refine add_le_add le_rfl (Finset.sum_le_sum fun m hm => ?_)
  rw [lintegral_const_mul (f := fun p => W p * J m p) _ (hW.mul (hJm m))]
  have hL := hLpos m
  have hx0 : 0 ≤ C₁ * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d := mul_nonneg hC₁ (by positivity)
  have hc0 : 0 ≤ A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) * H⁻¹ :=
    mul_nonneg (ha m) (inv_nonneg.2 hH.le)
  calc ENNReal.ofReal (A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) * H⁻¹) * ∫⁻ p, W p * J m p
      ≤ ENNReal.ofReal (A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) * H⁻¹) *
          (ENNReal.ofReal (C₁ * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d) * ENNReal.ofReal H) :=
        mul_le_mul' le_rfl (hWJ m hm)
    _ = ENNReal.ofReal (A₁ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) * H⁻¹ *
          (C₁ * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d * H)) := by
        rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hx0]
    _ = _ := by
        congr 1
        rw [mul_pow, show (d : ℝ) - alpha d e = -(alpha d e) + d by ring, Real.rpow_add hL,
          Real.rpow_natCast]
        field_simp

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- The sum of the per-scale `L¹` contributions. -/
theorem g8_sum_scales_le {e A₁ C₁ : ℝ} (hA₁ : 0 ≤ A₁) (hC₁ : 0 ≤ C₁) (hρ : 1 ≤ rho d e) (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range n) :
    ∑ m ∈ S, ENNReal.ofReal (A₁ * C₁ * 2 ^ d * ((2 : ℝ) ^ (-(m : ℝ))) ^ ((d : ℝ) - alpha d e)) ≤
      ENNReal.ofReal (A₁ * C₁ * 2 ^ d * 2) := by
  have hK : 0 ≤ A₁ * C₁ * 2 ^ d := by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg hK (Real.rpow_nonneg (by positivity) _),
    ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (g8_sum_dyadic_le hρ n S hS) hK)

/-- **G8 B9.** The single-source field in `L¹(ω_t²)`, both orientations, uniform in the fixed point `q`
(the `L¹` twin of `hilbert_F_L2`). -/
theorem g8_hilbert_F_L1 (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ : ℝ} (hr₀ : 0 < r₀) {e : ℝ}
    (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (κ K₀ δ N H M : ℝ),
      ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ → H ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) → ∀ q : Phase d,
      (∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          ‖H⁻¹ • ∫ u in (max (t - H) 0)..t,
            ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t q) (flowAt Zf u t p)‖ₑ ≤
        ENNReal.ofReal C) ∧
      (∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          ‖H⁻¹ • ∫ u in (max (t - H) 0)..t,
            ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t p) (flowAt Zf u t q)‖ₑ ≤
        ENNReal.ofReal C) := by
  obtain ⟨B, A, hB0, hA0, hL⟩ := Lsharp_norm_scales hd hs hKreg hK hχ hαs hr₀ hw hf
  obtain ⟨C₁, hC₁, hhit⟩ := single_hit hd hKreg hs hK hrange hw hf hZ
  have hfc := (LemFieldderAux.flowAt_regular hd hKreg hs hK hrange hw hf hZ).2.1
  have hwint : Integrable w := hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
      nlinarith [hw.1 z, sq_nonneg ‖z.2‖])
  have hIw0 : 0 ≤ ∫ z, w z := integral_nonneg fun z => (hw.1 z).le
  have hIw : ∀ t, ∫⁻ p, ENNReal.ofReal (shearWeight w t p) = ENNReal.ofReal (∫ z, w z) := fun t => by
    rw [lintegral_shearWeight_eq hw t,
      ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ fun z => (hw.1 z).le)]
  have hA₁ : 0 ≤ A + 1 := by linarith
  set C : ℝ := B * (∫ z, w z) + (A + 1) * C₁ * 2 ^ d * 2 + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ B * (∫ z, w z) + (A + 1) * C₁ * 2 ^ d * 2 := by positivity
    linarith
  refine ⟨C, hC0, 1, one_pos, fun κ K₀ δ N H M hreg _ _ t ht ξ hξ q => ?_⟩
  obtain ⟨hN2, hρ1, -, -, -, hNM, hMH, -⟩ := id hreg
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hNM
  have hH : 0 < H := hM.trans_le hMH
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  have ht₀t : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have htH : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have hmemT : ∀ u ∈ Ioc (max (t - H) 0) t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨le_trans (le_max_right _ _) hu.1.le, hu.2.trans ht.2⟩
  have hcm : Measurable fun u : ℝ => (flowAt Zf u t q).1 :=
    (hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).fst.measurable
  have hIm : ∀ m : ℕ, Measurable (Function.uncurry fun (p : Phase d) (u : ℝ) =>
      (closedBall (flowAt Zf u t q).1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞)
        ((flowAt Zf u t p).1)) := fun m => measurable_hitInd hfc t hcm _
  set S := (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  have hSsub : S ⊆ Finset.range n := Finset.filter_subset _ _
  have hhit' : ∀ m ∈ S, ∀ u ∈ Ioc (max (t - H) 0) t,
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
        (closedBall (flowAt Zf u t q).1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ≥0∞)
          ((flowAt Zf u t p).1) ≤ ENNReal.ofReal (C₁ * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ d) := fun m _ u hu =>
    hhit u (hmemT u hu) t ht _ _ (by positivity)
  have hpt := fun (p : Phase d) (u : ℝ) (hu : u ∈ Ioc (max (t - H) 0) t) =>
    lsharp_orient_pt hA0 (hL κ K₀ δ N H M hreg n hn u (hmemT u hu) (flowAt Zf u t q) (flowAt Zf u t p))
      (hL κ K₀ δ N H M hreg n hn u (hmemT u hu) (flowAt Zf u t p) (flowAt Zf u t q))
  have hfin : ENNReal.ofReal (B * ∫ z, w z) + ∑ m ∈ S,
        ENNReal.ofReal ((A + 1) * C₁ * 2 ^ d * ((2 : ℝ) ^ (-(m : ℝ))) ^ ((d : ℝ) - alpha d e)) ≤
      ENNReal.ofReal C := by
    refine (add_le_add le_rfl (g8_sum_scales_le hA₁ hC₁.le hρ1.le n S hSsub)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by rw [hC]; linarith)
  exact ⟨(g8_orient_L1 (measurable_shearWeight hw t) (hIw t) hH ht₀t htH hB0 hA₁ hC₁.le hIm hhit' hξ
      fun p u hu => (hpt p u hu).1).trans hfin,
    (g8_orient_L1 (measurable_shearWeight hw t) (hIw t) hH ht₀t htH hB0 hA₁ hC₁.le hIm hhit' hξ
      fun p u hu => (hpt p u hu).2).trans hfin⟩

end Flow

end KineticRiesz.Impl.LaneC.PropGradientAux
