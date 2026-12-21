module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertField
public import KineticRiesz.Impl.LaneC.PropGradientHilbertMom
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff
public import KineticRiesz.Impl.LaneC.LemFieldderShiftDiff
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZero
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatPos
public import KineticRiesz.Frozen.LaneC.Sec2.DensAtN

/-!
# prop:gradient G2 (c), application: clauses 1-2 of eq:hilbert for fixed regime data (source l.2454-2462)

For the window field `F(z,y) = H⁻¹ ∫_{t₀}^t ξ(u) L♮_u(Z_{u,t} z, Z_{u,t} y) du` (`t₀ = (t−H)∨0`, `ξ` measurable,
`|ξ| ≤ 1`) and `A_I(z) = (N−1)⁻¹ Σ_{k∈I} F(z, Z_k)`:
* `winF_sm`: joint strong measurability (time clamped to `[0,T]`, which changes nothing on the window);
* `winF_norm_le`: `|F| ≤ 2B`;
* `winF_centered`: `∫ F(z,y) f_t(y) dy = 0` (Fubini, transport `integral_flowAt_eq`, `Lsharp_mean_zero`);
* `hilbert_app`: `sup_z E_I|A_I(z)|² ≤ (C Z)²` (orthogonality `sum_centered_sq`, `f_t ≤ C' ω_t`, `hilbert_F_L2` clause 1)
  and `E_I ‖A_I‖_ℋ⁴ ≤ (C Z)⁴` (`weighted_sum_sq_sq`, `hilbert_F_L2` clause 2).
The internal hypotheses `H ≤ τ₀`, `H ≤ 1` are discharged by the G2 assembly (P52-1).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal Interval

variable {d : ℕ}

section Num

theorem rpow_neg_half_sq {N : ℝ} (hN : 0 < N) : (N ^ (-(1 / 2 : ℝ))) ^ 2 = N⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  norm_num
  exact Real.rpow_neg_one N

theorem inv_sub_one_le {N : ℝ} (hN : 2 ≤ N) : (N - 1)⁻¹ ≤ 2 * N⁻¹ := by
  have h1 : 0 < N - 1 := by linarith
  have h2 : 0 < N := by linarith
  rw [← sub_nonneg]
  have e : 2 * N⁻¹ - (N - 1)⁻¹ = (N - 2) / (N * (N - 1)) := by
    field_simp
    ring
  rw [e]
  exact div_nonneg (by linarith) (mul_nonneg h2.le h1.le)

theorem inv_sub_one_mul_le {N c : ℝ} (hN : 2 ≤ N) (hc : c ≤ N) : (N - 1)⁻¹ * c ≤ 2 := by
  have h1 : 0 < N - 1 := by linarith
  rw [inv_mul_le_iff₀ h1]
  linarith

theorem clause1_num {N card X C' CF h2 : ℝ} (hN : 2 ≤ N) (hcard0 : 0 ≤ card) (hcard : card ≤ N)
    (hX : X ≤ C' * (CF ^ 2 * h2)) (hC' : 0 ≤ C') (hh2 : 0 ≤ h2) :
    ((N - 1)⁻¹) ^ 2 * (card * X) ≤ (4 * (C' + 1) * CF) ^ 2 * (N⁻¹ * h2) := by
  have hN0 : 0 < N := by linarith
  have hx0 : 0 ≤ (N - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hx := inv_sub_one_le hN
  have hxc := inv_sub_one_mul_le hN hcard
  have hQ : 0 ≤ CF ^ 2 * h2 := mul_nonneg (sq_nonneg _) hh2
  -- (N-1)⁻² card X ≤ (N-1)⁻¹ · 2 · C' CF² h2 ≤ 4 N⁻¹ C' CF² h2
  have hX' : card * X ≤ card * (C' * (CF ^ 2 * h2)) := mul_le_mul_of_nonneg_left hX hcard0
  have step1 : ((N - 1)⁻¹) ^ 2 * (card * X) ≤ (N - 1)⁻¹ * (2 * (C' * (CF ^ 2 * h2))) := by
    calc ((N - 1)⁻¹) ^ 2 * (card * X) ≤ ((N - 1)⁻¹) ^ 2 * (card * (C' * (CF ^ 2 * h2))) :=
          mul_le_mul_of_nonneg_left hX' (sq_nonneg _)
      _ = (N - 1)⁻¹ * (((N - 1)⁻¹ * card) * (C' * (CF ^ 2 * h2))) := by ring
      _ ≤ (N - 1)⁻¹ * (2 * (C' * (CF ^ 2 * h2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxc (mul_nonneg hC' hQ)) hx0
  have step2 : (N - 1)⁻¹ * (2 * (C' * (CF ^ 2 * h2))) ≤ 2 * N⁻¹ * (2 * (C' * (CF ^ 2 * h2))) :=
    mul_le_mul_of_nonneg_right hx (by positivity)
  have hNi : 0 ≤ N⁻¹ * h2 := mul_nonneg (inv_nonneg.2 hN0.le) hh2
  have step3 : 2 * N⁻¹ * (2 * (C' * (CF ^ 2 * h2))) = 4 * C' * CF ^ 2 * (N⁻¹ * h2) := by ring
  have step4 : 4 * C' * CF ^ 2 * (N⁻¹ * h2) ≤ (4 * (C' + 1) * CF) ^ 2 * (N⁻¹ * h2) := by
    refine mul_le_mul_of_nonneg_right ?_ hNi
    have : 4 * C' ≤ 16 * (C' + 1) ^ 2 := by nlinarith
    calc 4 * C' * CF ^ 2 ≤ 16 * (C' + 1) ^ 2 * CF ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = (4 * (C' + 1) * CF) ^ 2 := by ring
  linarith

theorem clause2_num {N card C' CF h2 : ℝ} (hN : 2 ≤ N) (hcard0 : 0 ≤ card) (hcard : card ≤ N)
    (hC' : 0 ≤ C') :
    ((N - 1)⁻¹) ^ 4 * (6 * card ^ 2 * (CF ^ 2 * h2) ^ 2) ≤
      (4 * (C' + 1) * CF) ^ 4 * (N⁻¹ ^ 2 * h2 ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hx0 : 0 ≤ (N - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hx := inv_sub_one_le hN
  have hxc := inv_sub_one_mul_le hN hcard
  have hxc0 : 0 ≤ (N - 1)⁻¹ * card := mul_nonneg hx0 hcard0
  have hQ : 0 ≤ CF ^ 4 * h2 ^ 2 := by positivity
  have e1 : ((N - 1)⁻¹) ^ 4 * (6 * card ^ 2 * (CF ^ 2 * h2) ^ 2) =
      6 * ((N - 1)⁻¹ * card) ^ 2 * ((N - 1)⁻¹) ^ 2 * (CF ^ 4 * h2 ^ 2) := by ring
  have h1 : ((N - 1)⁻¹ * card) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hxc0 hxc 2
  have h2' : ((N - 1)⁻¹) ^ 2 ≤ (2 * N⁻¹) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have h3 : 6 * ((N - 1)⁻¹ * card) ^ 2 * ((N - 1)⁻¹) ^ 2 ≤ 6 * 2 ^ 2 * (2 * N⁻¹) ^ 2 := by
    have := mul_le_mul h1 h2' (sq_nonneg _) (by norm_num)
    nlinarith
  have h4 : 6 * 2 ^ 2 * (2 * N⁻¹) ^ 2 * (CF ^ 4 * h2 ^ 2) ≤
      (4 * (C' + 1) * CF) ^ 4 * (N⁻¹ ^ 2 * h2 ^ 2) := by
    have hc : (96 : ℝ) ≤ 256 * (C' + 1) ^ 4 := by
      have : (1 : ℝ) ≤ (C' + 1) ^ 4 := one_le_pow₀ (by linarith)
      linarith
    have e2 : 6 * 2 ^ 2 * (2 * N⁻¹) ^ 2 * (CF ^ 4 * h2 ^ 2) = 96 * (CF ^ 4 * (N⁻¹ ^ 2 * h2 ^ 2)) := by ring
    have e3 : (4 * (C' + 1) * CF) ^ 4 * (N⁻¹ ^ 2 * h2 ^ 2) =
        256 * (C' + 1) ^ 4 * (CF ^ 4 * (N⁻¹ ^ 2 * h2 ^ 2)) := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  rw [e1]
  calc 6 * ((N - 1)⁻¹ * card) ^ 2 * ((N - 1)⁻¹) ^ 2 * (CF ^ 4 * h2 ^ 2)
      ≤ 6 * 2 ^ 2 * (2 * N⁻¹) ^ 2 * (CF ^ 4 * h2 ^ 2) := mul_le_mul_of_nonneg_right h3 hQ
    _ ≤ _ := h4

end Num

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem clamp_mem (T : ℝ≥0) (u : ℝ) : max 0 (min (T : ℝ) u) ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le T.2 (min_le_left _ _)⟩

theorem clamp_eq {T : ℝ≥0} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) : max 0 (min (T : ℝ) u) = u := by
  rw [min_eq_right hu.2, max_eq_right hu.1]

/-- `L♮` along the two characteristics with the time clamped to `[0,T]` is jointly continuous. -/
theorem Lsharp_clamp_continuous (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α t : ℝ) :
    Continuous fun q : ℝ × (Phase d × Phase d) =>
      Lsharp K χ r₀ M N δ H α (f (max 0 (min (T : ℝ) q.1)))
        (flowAt Zf (max 0 (min (T : ℝ) q.1)) t q.2.1) (flowAt Zf (max 0 (min (T : ℝ) q.1)) t q.2.2) := by
  have hfl := flow_param hd hKreg hs hK hrange hw hf hZ (Icc 0 (T : ℝ)) t
  have h₁ : IsParamC1On (Icc 0 (T : ℝ)) fun u (q : Phase d × Phase d) => flowAt Zf u t q.1 :=
    IsParamC1On.comp (Γ := fun u z => flowAt Zf u t z) (Ψ := fun _ (q : Phase d × Phase d) => q.1) hfl
      (IsParamC1On.of_contDiff (g := fun q : Phase d × Phase d => q.1) contDiff_fst)
  have h₂ : IsParamC1On (Icc 0 (T : ℝ)) fun u (q : Phase d × Phase d) => flowAt Zf u t q.2 :=
    IsParamC1On.comp (Γ := fun u z => flowAt Zf u t z) (Ψ := fun _ (q : Phase d × Phase d) => q.2) hfl
      (IsParamC1On.of_contDiff (g := fun q : Phase d × Phase d => q.2) contDiff_snd)
  have hc := (Lsharp_param hd hs hKreg hK hχ hf₀ hf hr₀ hM N δ H α h₁ h₂).1
  have hm : Continuous fun q : ℝ × (Phase d × Phase d) => (max 0 (min (T : ℝ) q.1), q.2) :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  exact (hc.comp_continuous hm fun q => ⟨clamp_mem T q.1, mem_univ _⟩).congr fun q => rfl

/-- The window field is bounded by `2B`. -/
theorem winF_norm_le (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    {χ : Pos d → ℝ} {r₀ M N δ H α B : ℝ} (hB : ∀ p q : Phase d, ‖Ksharp K χ r₀ M N δ H α p q‖ ≤ B)
    {ξ : ℝ → ℝ} (hξ : ∀ u, |ξ u| ≤ 1) {a t : ℝ} (hH : 0 < H) (ha : 0 ≤ a) (hat : a ≤ t)
    (htT : t ≤ T) (htH : t - a ≤ H) (z y : Phase d) :
    ‖H⁻¹ • ∫ u in a..t, ξ u • Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t y)‖ ≤
      2 * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z z)
  have hpt : ∀ u ∈ Ι a t, ‖ξ u • Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t y)‖ ≤
      2 * B := fun u hu => by
    rw [uIoc_of_le hat] at hu
    rw [norm_smul, Real.norm_eq_abs]
    have hL := Lsharp_norm_le_two hf₀ hf hB ⟨ha.trans hu.1.le, hu.2.trans htT⟩
      (flowAt Zf u t z) (flowAt Zf u t y)
    calc |ξ u| * _ ≤ 1 * (2 * B) := mul_le_mul (hξ u) hL (norm_nonneg _) zero_le_one
      _ = 2 * B := one_mul _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hH.le), abs_of_nonneg (by linarith)] at *
  calc H⁻¹ * ‖∫ u in a..t, _‖ ≤ H⁻¹ * (2 * B * (t - a)) := mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hH.le)
    _ ≤ H⁻¹ * (2 * B * H) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htH (by positivity)) (inv_nonneg.2 hH.le)
    _ = 2 * B := by field_simp

/-- On the window, the interval integral equals the clamped `Ioc` integral. -/
theorem win_eq_clamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → E}
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T) :
    ∫ u in a..t, G u = ∫ u in Ioc a t, G (max 0 (min (T : ℝ) u)) := by
  rw [intervalIntegral.integral_of_le hat]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [clamp_eq ⟨ha.trans hu.1.le, hu.2.trans htT⟩]

/-- Joint strong measurability of the window field. -/
theorem winF_sm (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) {ξ : ℝ → ℝ} (hξm : Measurable ξ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (htT : t ≤ T) :
    StronglyMeasurable (Function.uncurry fun z y : Phase d =>
      H⁻¹ • ∫ u in a..t, ξ u • Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t y)) := by
  have hc := Lsharp_clamp_continuous hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α t
  set Lc : ℝ × (Phase d × Phase d) → Pos d := fun q =>
    Lsharp K χ r₀ M N δ H α (f (max 0 (min (T : ℝ) q.1)))
      (flowAt Zf (max 0 (min (T : ℝ) q.1)) t q.2.1) (flowAt Zf (max 0 (min (T : ℝ) q.1)) t q.2.2)
    with hLc
  have hG : StronglyMeasurable (Function.uncurry fun (q : Phase d × Phase d) (u : ℝ) =>
      ξ (max 0 (min (T : ℝ) u)) • Lc (u, q)) := by
    have h1 : Measurable fun p : (Phase d × Phase d) × ℝ => ξ (max 0 (min (T : ℝ) p.2)) :=
      hξm.comp (measurable_const.max (measurable_const.min measurable_snd))
    have h2 : Continuous fun p : (Phase d × Phase d) × ℝ => Lc (p.2, p.1) :=
      hc.comp (continuous_snd.prodMk continuous_fst)
    exact h1.stronglyMeasurable.smul h2.stronglyMeasurable
  have hI := (hG.integral_prod_right (ν := volume.restrict (Ioc a t))).const_smul H⁻¹
  have e : (Function.uncurry fun z y : Phase d =>
      H⁻¹ • ∫ u in a..t, ξ u • Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t y)) =
      fun q : Phase d × Phase d => H⁻¹ • ∫ u in Ioc a t, ξ (max 0 (min (T : ℝ) u)) • Lc (u, q) := by
    funext q
    obtain ⟨z, y⟩ := q
    simp only [Function.uncurry_apply_pair]
    rw [win_eq_clamp ha hat htT]
  rw [e]
  exact hI

/-- Centering in the source: `∫ F(z,y) f_t(y) dy = 0`. -/
theorem winF_centered (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) {ξ : ℝ → ℝ} (hξm : Measurable ξ) (hξ : ∀ u, |ξ u| ≤ 1) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (htT : t ≤ T) (z : Phase d) :
    ∫ y, (H⁻¹ • ∫ u in a..t, ξ u • Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t y))
      ∂(densAt f t) = 0 := by
  have ht : t ∈ Icc (0 : ℝ) T := ⟨ha.trans hat, htT⟩
  obtain ⟨B, -, hB⟩ := Ksharp_bdd_lip hd hs hKreg hK hχ hr₀ hM N δ H α
  have hB' : ∀ p q : Phase d, ‖Ksharp K χ r₀ M N δ H α p q‖ ≤ B := fun p q => (hB (p, q) (p, q)).1
  have hft : Continuous (f t) := (hf.regular t ht).1.continuous
  have hfi : Integrable (f t) := f_integrable hf₀ hf ht
  have hc := Lsharp_clamp_continuous hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α t
  set Lc : ℝ × (Phase d × Phase d) → Pos d := fun q =>
    Lsharp K χ r₀ M N δ H α (f (max 0 (min (T : ℝ) q.1)))
      (flowAt Zf (max 0 (min (T : ℝ) q.1)) t q.2.1) (flowAt Zf (max 0 (min (T : ℝ) q.1)) t q.2.2)
    with hLc
  have hLb : ∀ q, ‖Lc q‖ ≤ 2 * B := fun q =>
    Lsharp_norm_le_two hf₀ hf hB' (clamp_mem T q.1) _ _
  -- density form
  unfold densAt
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun y => ENNReal.ofReal (f t y))
    (ENNReal.measurable_ofReal.comp hft.measurable) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e1 : ∀ y, (ENNReal.ofReal (f t y)).toReal • (H⁻¹ • ∫ u in a..t,
      ξ u • Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t y)) =
      H⁻¹ • ∫ u in Ioc a t, f t y • (ξ (max 0 (min (T : ℝ) u)) • Lc (u, (z, y))) := fun y => by
    rw [ENNReal.toReal_ofReal (hf.nonneg t ht y), smul_comm, win_eq_clamp ha hat htT, integral_smul]
  simp only [e1]
  rw [integral_smul]
  -- Fubini
  have : IsFiniteMeasure (volume.restrict (Ioc a t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hgi : Integrable (fun p : Phase d × ℝ => f t p.1 * (2 * B))
      ((volume : Measure (Phase d)).prod (volume.restrict (Ioc a t))) :=
    hfi.mul_prod (integrable_const (2 * B))
  have hInt : Integrable (Function.uncurry fun (y : Phase d) (u : ℝ) =>
      f t y • (ξ (max 0 (min (T : ℝ) u)) • Lc (u, (z, y))))
      ((volume : Measure (Phase d)).prod (volume.restrict (Ioc a t))) := by
    refine hgi.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have h0 : Measurable fun p : Phase d × ℝ => f t p.1 := hft.measurable.comp measurable_fst
      have h1 : Measurable fun p : Phase d × ℝ => ξ (max 0 (min (T : ℝ) p.2)) :=
        hξm.comp (measurable_const.max (measurable_const.min measurable_snd))
      have h2 : Continuous fun p : Phase d × ℝ => Lc (p.2, (z, p.1)) :=
        hc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
      exact (h0.stronglyMeasurable.smul (h1.stronglyMeasurable.smul h2.stronglyMeasurable)).aestronglyMeasurable
    · show ‖f t p.1 • (ξ (max 0 (min (T : ℝ) p.2)) • Lc (p.2, (z, p.1)))‖ ≤ f t p.1 * (2 * B)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hf.nonneg t ht p.1), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (hf.nonneg t ht p.1)
      calc |ξ (max 0 (min (T : ℝ) p.2))| * ‖Lc (p.2, (z, p.1))‖ ≤ 1 * (2 * B) :=
            mul_le_mul (hξ _) (hLb _) (norm_nonneg _) zero_le_one
        _ = 2 * B := one_mul _
  rw [integral_integral_swap hInt]
  rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_, smul_zero]
  have huT : u ∈ Icc (0 : ℝ) T := ⟨ha.trans hu.1.le, hu.2.trans htT⟩
  simp only [hLc, clamp_eq huT]
  have hGc := Lsharp_continuous_snd hχ hKreg hr₀ hM N δ H α (f u) (flowAt Zf u t z)
  have e2 : ∀ y, f t y • (ξ u • Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t y)) =
      ξ u • (f t y • Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t y)) :=
    fun y => smul_comm _ _ _
  simp only [e2]
  rw [integral_smul, integral_flowAt_eq hd hKreg hs hK hrange hw hf₀ hf hZ huT ht hGc,
    Lsharp_mean_zero hd hs hKreg hK hχ hf₀ hf hr₀ hM N δ H α huT, smul_zero]

/-- **G2 (c)**: clauses 1-2 of eq:hilbert for fixed regime data (`H ≤ τ₀`, `H ≤ 1` discharged by the assembly). -/
theorem hilbert_app (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ : ℝ} (hr₀ : 0 < r₀) {e : ℝ}
    (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (κ K₀ δ H M : ℝ) (N : ℕ),
      ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ → H ≤ 1 → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (I : Finset (Fin N)) (ξ : ℝ → ℝ), Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      (∀ z : Phase d, ∫⁻ Z, ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, H⁻¹ • ∫ u in (max (t - H) 0)..t,
          ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t z) (flowAt Zf u t (Z k))‖ₑ ^ 2
          ∂(densAtN f t N) ≤ ENNReal.ofReal ((C * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2)) ∧
      (∫⁻ Z, (∫⁻ z, ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, H⁻¹ • ∫ u in (max (t - H) 0)..t,
          ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t z) (flowAt Zf u t (Z k))‖ₑ ^ 2 *
          ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤
        ENNReal.ofReal ((C * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 4)) := by
  obtain ⟨CF, hCF, τ₀, hτ₀, hF⟩ := hilbert_F_L2 hd hs hKreg hK hrange hw hf hZ hχ hr₀ hαs he he2
  obtain ⟨C', hC'0, hC'⟩ := f_le_shear hw hf
  refine ⟨4 * (C' + 1) * CF, by positivity, τ₀, hτ₀,
    fun κ K₀ δ H M N hreg hHτ hH1 t ht I ξ hξm hξ => ?_⟩
  obtain ⟨hN2, -, -, -, -, hNM, hMH, -⟩ := id hreg
  have hN0 : (0 : ℝ) < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hNM
  have hH : 0 < H := hM.trans_le hMH
  have ha : 0 ≤ max (t - H) 0 := le_max_right _ _
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have htH : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hf ht
  obtain ⟨B, -, hB⟩ := Ksharp_bdd_lip hd hs hKreg hK hχ hr₀ hM (N : ℝ) δ H (alpha d e)
  have hB' : ∀ p q : Phase d, ‖Ksharp K χ r₀ M N δ H (alpha d e) p q‖ ≤ B := fun p q =>
    (hB (p, q) (p, q)).1
  set F : Phase d → Phase d → Pos d := fun z y => H⁻¹ • ∫ u in (max (t - H) 0)..t,
    ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t z) (flowAt Zf u t y) with hFdef
  have hFb : ∀ z y, ‖F z y‖ ≤ 2 * B := fun z y => winF_norm_le hf₀ hf hB' hξ hH ha hat ht.2 htH z y
  have hFm : StronglyMeasurable (Function.uncurry F) :=
    winF_sm hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H _ hξm ha hat ht.2
  have hF0 : ∀ z, ∫ y, F z y ∂(densAt f t) = 0 := fun z =>
    winF_centered hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H _ hξm hξ ha hat ht.2 z
  have h1 : ∀ z, ∫⁻ p, ENNReal.ofReal (shearWeight w t p) * ‖F z p‖ₑ ^ 2 ≤
      ENNReal.ofReal ((CF * H ^ (-e)) ^ 2) := fun z => (hF κ K₀ δ N H M hreg hHτ hH1 t ht ξ hξ z).1
  have h2 : ∀ y, ∫⁻ p, ENNReal.ofReal (shearWeight w t p) * ‖F p y‖ₑ ^ 2 ≤
      ENNReal.ofReal ((CF * H ^ (-e)) ^ 2) := fun y => (hF κ K₀ δ N H M hreg hHτ hH1 t ht ξ hξ y).2
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hcard : (I.card : ℝ) ≤ N := by
    have := Finset.card_le_univ I
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hh2 : 0 ≤ (H ^ (-e)) ^ 2 := sq_nonneg _
  change (∀ z : Phase d, ∫⁻ Z, ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)‖ₑ ^ 2 ∂(densAtN f t N) ≤ _) ∧
    (∫⁻ Z, (∫⁻ z, ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)‖ₑ ^ 2 *
      ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤ _)
  unfold densAtN
  refine ⟨fun z => ?_, ?_⟩
  · -- clause 1
    have hR2 : ∫ y, ‖F z y‖ ^ 2 ∂(densAt f t) ≤ C' * (CF ^ 2 * (H ^ (-e)) ^ 2) := by
      have hmeas : Measurable fun y => ‖F z y‖ₑ ^ 2 :=
        (sm_snd_slice hFm z).measurable.enorm.pow_const 2
      have hl : ∫⁻ y, ‖F z y‖ₑ ^ 2 ∂(densAt f t) ≤ ENNReal.ofReal (C' * (CF ^ 2 * (H ^ (-e)) ^ 2)) := by
        unfold densAt
        have hfm : Measurable fun y : Phase d => ENNReal.ofReal (f t y) :=
          ENNReal.measurable_ofReal.comp (hf.regular t ht).1.continuous.measurable
        rw [lintegral_withDensity_eq_lintegral_mul _ hfm hmeas]
        calc ∫⁻ y, ((fun y => ENNReal.ofReal (f t y)) * fun y => ‖F z y‖ₑ ^ 2) y
            ≤ ∫⁻ y, ENNReal.ofReal C' * (ENNReal.ofReal (shearWeight w t y) * ‖F z y‖ₑ ^ 2) :=
              lintegral_mono fun y => by
                simp only [Pi.mul_apply]
                rw [← mul_assoc]
                exact mul_le_mul_left (hC' t ht y) _
          _ = ENNReal.ofReal C' * ∫⁻ y, ENNReal.ofReal (shearWeight w t y) * ‖F z y‖ₑ ^ 2 :=
              lintegral_const_mul _ ((measurable_shearWeight hw t).mul hmeas)
          _ ≤ ENNReal.ofReal C' * ENNReal.ofReal ((CF * H ^ (-e)) ^ 2) := mul_le_mul_right (h1 z) _
          _ = ENNReal.ofReal (C' * (CF ^ 2 * (H ^ (-e)) ^ 2)) := by
              rw [← ENNReal.ofReal_mul hC'0, mul_pow]
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => sq_nonneg _)
        ((sm_snd_slice hFm z).norm.pow 2).aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC'0 (by positivity)) ?_
      refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) hl
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hk : ∀ k : Fin N, StronglyMeasurable fun Z : Config d N => F z (Z k) := fun k =>
      (sm_snd_slice hFm z).comp_measurable (measurable_pi_apply k)
    have hsum : StronglyMeasurable fun Z : Config d N => ∑ k ∈ I, F z (Z k) :=
      Finset.stronglyMeasurable_fun_sum I fun k _ => hk k
    have hsm2 : StronglyMeasurable fun Z : Config d N => ((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k) :=
      hsum.fun_const_smul _
    have hSm : StronglyMeasurable fun Z : Config d N =>
        ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)‖ ^ 2 := hsm2.norm.pow 2
    have hint : Integrable (fun Z : Config d N => ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)‖ ^ 2)
        (Measure.pi fun _ : Fin N => densAt f t) := by
      refine Integrable.of_bound hSm.aestronglyMeasurable
        ((‖((N : ℝ) - 1)⁻¹‖ * ((I.card : ℝ) * (2 * B))) ^ 2) (Filter.Eventually.of_forall fun Z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hFb z (Z k)).trans (le_of_eq (nsmul_eq_mul _ _))))
        (norm_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      |>.trans (lintegral_congr fun Z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ∫ Z, ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)‖ ^ 2 ∂(Measure.pi fun _ : Fin N => densAt f t) =
        (((N : ℝ) - 1)⁻¹) ^ 2 * ((I.card : ℝ) * ∫ y, ‖F z y‖ ^ 2 ∂(densAt f t)) := by
      simp_rw [norm_smul, mul_pow, Real.norm_of_nonneg hc0]
      rw [integral_const_mul, sum_centered_sq (densAt f t) (sm_snd_slice hFm z) (hFb z) (hF0 z) I]
    rw [e1]
    have e2 : (4 * (C' + 1) * CF * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2 =
        (4 * (C' + 1) * CF) ^ 2 * (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (H ^ (-e)) ^ 2) := by ring
    rw [e2, rpow_neg_half_sq hN0]
    exact clause1_num hN2 (Nat.cast_nonneg _) hcard hR2 hC'0 hh2
  · -- clause 2
    have hωm : Measurable (shearWeight w t) := by
      unfold shearWeight
      exact (hw.2.1.continuous.comp
        ((continuous_fst.sub (continuous_snd.const_smul t)).prodMk continuous_snd)).measurable
    have hω0 : ∀ z, 0 ≤ shearWeight w t z := fun z => (hw.1 _).le
    have hωi : Integrable (shearWeight w t) := by
      have hwint : Integrable w := hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
          nlinarith [hw.1 z, sq_nonneg ‖z.2‖])
      refine ⟨hωm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hω0), lintegral_shearWeight_eq hw t,
        ← ofReal_integral_eq_lintegral_ofReal hwint (Filter.Eventually.of_forall fun z => (hw.1 z).le)]
      exact ENNReal.ofReal_lt_top
    have hV : ∀ y, ∫ z, shearWeight w t z * ‖F z y‖ ^ 2 ≤ (CF * H ^ (-e)) ^ 2 := fun y => by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun z => mul_nonneg (hω0 z) (sq_nonneg _))
        (hωm.aestronglyMeasurable.mul ((sm_fst_slice hFm y).norm.pow 2).aestronglyMeasurable)]
      refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
        (le_trans (le_of_eq (lintegral_congr fun z => ?_)) (h2 y))
      rw [ENNReal.ofReal_mul (hω0 z), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hW := weighted_sum_sq_sq (densAt f t) volume hω0 hωm hωi hFm hFb hF0 hV I
    have e1 : ∀ Z : Config d N, (∫⁻ z, ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)‖ₑ ^ 2 *
        ENNReal.ofReal (shearWeight w t z)) ^ 2 = ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 4) *
          (∫⁻ z, ‖∑ k ∈ I, F z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ^ 2 := fun Z => by
      have hpt : ∀ z, ‖((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z) =
          ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2) *
            (‖∑ k ∈ I, F z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) := fun z => by
        rw [enorm_smul, mul_pow, Real.enorm_of_nonneg hc0, ← ENNReal.ofReal_pow hc0, mul_assoc]
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_pow, ← ENNReal.ofReal_pow (sq_nonneg _),
        ← pow_mul]
    simp_rw [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hW _).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hc0 4)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : (4 * (C' + 1) * CF * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 4 =
        (4 * (C' + 1) * CF) ^ 4 * ((((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) ^ 2 * ((H ^ (-e)) ^ 2) ^ 2) := by ring
    rw [e2, rpow_neg_half_sq hN0, mul_pow CF]
    exact clause2_num hN2 (Nat.cast_nonneg _) hcard hC'0

end Flow

end KineticRiesz.Impl.LaneC.PropGradientAux
