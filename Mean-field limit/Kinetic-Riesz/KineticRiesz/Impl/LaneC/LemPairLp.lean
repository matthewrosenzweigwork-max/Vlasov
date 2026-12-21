module

public import KineticRiesz.Impl.LaneC.LemPairBp
public import KineticRiesz.Impl.LaneC.LemPairAssembly

/-!
# lem:pair, row 8: `L^p` occupation bounds behind eq:Bp (l.1431-1440)

Consumer: `Row8Window` (eq:Bp conjunct and the second-range score-only conjunct), hence `lem_pair`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- The right side of eq:occint with exponent `b'` at scale `2ρ` (constant `A` of `occint_second`). -/
@[expose] noncomputable def occLp (d : ℕ) (A : ℝ≥0) (b' ρ Me M1 : ℝ) : ℝ≥0∞ :=
  ((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * (volume (closedBall (0 : Pos d) (2 * ρ)) *
    (ENNReal.ofReal Me * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b'))) +
      ENNReal.ofReal M1))

theorem indicator_one_mul_rpow {s : Set (Pos d)} (y : Pos d) (x : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (s.indicator (1 : Pos d → ℝ≥0∞) y * x) ^ p = s.indicator 1 y * x ^ p := by
  by_cases hy : y ∈ s
  · simp [indicator_of_mem hy]
  · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hp]

/-- The common Tonelli step: integrate the second point first, with eq:occint (exponent `b'`). -/
theorem lp_occ_core (hd : 1 ≤ d) : ∃ A : ℝ≥0, ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h ρ : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    IsPairPath K χ f N R u₀ t P →
    (∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u))) →
    LipschitzWith LR (KR K χ R) → 2 ≤ N → 0 < h → u₀ ≤ t → t - u₀ ≤ h →
    ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 →
    ∀ {wt g : Phase d → ℝ} {m : Pos d → ℝ} {Me M1 Pd Cw : ℝ}, Measurable wt → Measurable g →
    Measurable m → Integrable m → (∀ v, 0 ≤ m v ∧ m v ≤ Me) → ∫ v, m v ≤ M1 →
    (∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x, v') ≤ m v) →
    (∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd) →
    0 ≤ Cw → (∀ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (Cw * wt z)) →
    ∀ {S : Phase d → ℝ}, Measurable S → ∀ {p b' : ℝ}, 0 ≤ p → 0 ≤ b' →
    ∀ {X : Phase d × Phase d → ℝ≥0∞} {c : ℝ≥0∞}, c ≠ ⊤ →
    (∀ zz, X zz ^ p ≤ c * ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-b')) →
    ∫⁻ zz, (ENNReal.ofReal (S zz.1) * X zz) ^ p
        ∂((volume.withDensity fun z => ENNReal.ofReal (g z)).prod
          (volume.withDensity fun z => ENNReal.ofReal (g z))) ≤
      c * ENNReal.ofReal Cw * ENNReal.ofReal h * occLp d A b' ρ Me M1 *
        ∫⁻ z, ENNReal.ofReal (S z) ^ p ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) := by
  obtain ⟨A, hA⟩ := occint_second d hd
  refine ⟨A, ?_⟩
  intro K χ f N R u₀ t h ρ L LR P hP hF hKR hN hh hut hth hsmall wt g m Me M1 Pd Cw hwt hg hm
    hmi hmM hmI henv hdrift hCw hgw S hS p b' hp hb0 X c hc hX
  set μ := volume.withDensity fun z => ENNReal.ofReal (g z) with hμ
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hgm : Measurable fun z => ENNReal.ofReal (g z) := hg.ennreal_ofReal
  have hvol : ENNReal.ofReal (t - u₀) ≤ ENNReal.ofReal h := ENNReal.ofReal_le_ofReal hth
  set B := occLp d A b' ρ Me M1 with hB
  have inner : ∀ z₁, ∫⁻ z₂, (ENNReal.ofReal (S z₁) * X (z₁, z₂)) ^ p ∂μ ≤
      ENNReal.ofReal (S z₁) ^ p * (c * ENNReal.ofReal Cw * ENNReal.ofReal h * B) := by
    intro z₁
    have hT := tonelli_endpoint hPc (e := fun z₂ => (z₁, z₂)) (by fun_prop) hwt (r := ρ)
      (b' := b') (fun u hu => hA hP hF hKR hN hh hut hth hsmall hu z₁ hb0 hm hmi hmM hmI henv
        (hdrift u hu) ρ)
    set I : Phase d → ℝ≥0∞ := fun z₂ => ∫⁻ u in Icc u₀ t,
      (closedBall (0 : Pos d) (2 * ρ)).indicator 1 ((P (z₁, z₂) u).1.1 - (P (z₁, z₂) u).2.1) *
        ‖(P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2‖ₑ ^ (-b') with hI
    have hSt : ENNReal.ofReal (S z₁) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
    calc ∫⁻ z₂, (ENNReal.ofReal (S z₁) * X (z₁, z₂)) ^ p ∂μ
        ≤ ∫⁻ z₂, ENNReal.ofReal (g z₂) * (ENNReal.ofReal (S z₁) * X (z₁, z₂)) ^ p :=
          lintegral_withDensity_le_lintegral_mul _ hgm _
      _ ≤ ∫⁻ z₂, ENNReal.ofReal (S z₁) ^ p * c * ENNReal.ofReal Cw *
            (I z₂ * ENNReal.ofReal (wt z₂)) := by
          refine lintegral_mono fun z₂ => ?_
          have h2 := hgw z₂
          rw [ENNReal.ofReal_mul hCw] at h2
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
          calc ENNReal.ofReal (g z₂) * (ENNReal.ofReal (S z₁) ^ p * X (z₁, z₂) ^ p)
              ≤ ENNReal.ofReal Cw * ENNReal.ofReal (wt z₂) *
                  (ENNReal.ofReal (S z₁) ^ p * (c * I z₂)) :=
                mul_le_mul' h2 (mul_le_mul' le_rfl (hX (z₁, z₂)))
            _ = _ := by ring
      _ = ENNReal.ofReal (S z₁) ^ p * c * ENNReal.ofReal Cw *
            ∫⁻ z₂, I z₂ * ENNReal.ofReal (wt z₂) := by
          rw [lintegral_const_mul']
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hSt hc) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (S z₁) ^ p * c * ENNReal.ofReal Cw * (ENNReal.ofReal h * B) := by
          gcongr
          exact hT.trans (mul_le_mul' hvol le_rfl)
      _ = _ := by ring
  calc ∫⁻ zz, (ENNReal.ofReal (S zz.1) * X zz) ^ p ∂(μ.prod μ)
      ≤ ∫⁻ z₁, ∫⁻ z₂, (ENNReal.ofReal (S (z₁, z₂).1) * X (z₁, z₂)) ^ p ∂μ ∂μ :=
        lintegral_prod_le _
    _ ≤ ∫⁻ z₁, ENNReal.ofReal (S z₁) ^ p * (c * ENNReal.ofReal Cw * ENNReal.ofReal h * B) ∂μ :=
        lintegral_mono fun z₁ => inner z₁
    _ = (∫⁻ z₁, ENNReal.ofReal (S z₁) ^ p ∂μ) * (c * ENNReal.ofReal Cw * ENNReal.ofReal h * B) :=
        lintegral_mul_const _ (hS.ennreal_ofReal.pow_const p)
    _ = _ := by ring

/-- The two time integrals of eq:intder raised to the power `p`: Hölder with the occupation time
(`pair_occ_rpow`) for `∫ 1_E`, and Jensen in time (`time_rpow_le`) for `∫ 1_E/|W|`. -/
theorem lp_time_I {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t h ρ : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hρ : 0 < ρ)
    {p : ℝ} (hp : 1 ≤ p) (zz : Phase d × Phase d) :
    (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1)) ^ p ≤ ENNReal.ofReal (12 * ρ) ^ (p - 1) *
      ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-(p - 1)) :=
  pair_occ_rpow hχ hP hF hKR hN (small_eight hN hut hth hsmall) hρ zz hp

theorem lp_time_J {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t h ρ : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hth : t - u₀ ≤ h)
    {p : ℝ} (hp : 1 ≤ p) (zz : Phase d × Phase d) :
    (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ⁻¹) ^ p ≤
      ENNReal.ofReal h ^ (p - 1) *
      ∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-p) := by
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hQ : AEMeasurable (fun u => P zz u) (volume.restrict (Icc u₀ t)) :=
    (hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu => ⟨mem_univ _, hu⟩)).aemeasurable measurableSet_Icc
  have hX : Measurable fun q : Phase d × Phase d => q.1.1 - q.2.1 := by fun_prop
  have hV : Measurable fun q : Phase d × Phase d => q.1.2 - q.2.2 := by fun_prop
  have hg : AEMeasurable (fun u => (closedBall (0 : Pos d) (2 * ρ)).indicator (1 : Pos d → ℝ≥0∞)
      ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ⁻¹)
      (volume.restrict (Icc u₀ t)) :=
    ((measurable_one.indicator measurableSet_closedBall).comp_aemeasurable
      (hX.comp_aemeasurable hQ)).mul (hV.comp_aemeasurable hQ).enorm.inv
  have hp0 : 0 < p := by linarith
  refine (time_rpow_le hg hp).trans (mul_le_mul' ?_ (le_of_eq ?_))
  · exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hth) (by linarith)
  · refine lintegral_congr fun u => ?_
    rw [indicator_one_mul_rpow _ _ hp0, ENNReal.inv_rpow, ENNReal.rpow_neg]

/-- Real form of `occLp` per unit `ρ^d`. -/
@[expose] noncomputable def occQ (d : ℕ) (A : ℝ≥0) (b' Me M1 : ℝ) : ℝ :=
  ((A : ℝ) * 4) ^ (d + d) * 2 ^ d * (volume (ball (0 : Pos d) 1)).toReal *
    (Me * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b'))).toReal + M1)

theorem occQ_nonneg (A : ℝ≥0) {b' Me M1 : ℝ} (hMe : 0 ≤ Me) (hM1 : 0 ≤ M1) :
    0 ≤ occQ d A b' Me M1 := by
  unfold occQ; positivity

theorem occLp_le (hd : 1 ≤ d) (A : ℝ≥0) {b' ρ Me M1 : ℝ} (hb : b' < d) (hρ : 0 ≤ ρ)
    (hMe : 0 ≤ Me) (hM1 : 0 ≤ M1) :
    occLp d A b' ρ Me M1 ≤ ENNReal.ofReal (occQ d A b' Me M1 * ρ ^ d) := by
  have hI := lintegral_ball_rpow_lt_top (d := d) hd hb
  have hne : occLp d A b' ρ Me M1 ≠ ⊤ := by
    unfold occLp
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (ENNReal.mul_ne_top ?_ ?_)
    · exact measure_closedBall_lt_top.ne
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne,
        ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold occLp occQ
  rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_pow, ENNReal.coe_toReal,
    NNReal.coe_mul, NNReal.coe_ofNat]
  rw [max_eq_left (by positivity), max_eq_left hMe, max_eq_left hM1]
  ring

theorem aemeasurable_timeInt {P : Phase d × Phase d → ℝ → Phase d × Phase d} {u₀ t : ℝ}
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t))
    {G : Phase d × Phase d → ℝ≥0∞} (hG : Measurable G) (ν : Measure (Phase d × Phase d))
    [SFinite ν] :
    AEMeasurable (fun zz => ∫⁻ u in Icc u₀ t, G (P zz u)) ν := by
  have hμ : ν.prod (volume.restrict (Icc u₀ t)) =
      (ν.prod volume).restrict (univ ×ˢ Icc u₀ t) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h : AEMeasurable (fun q : (Phase d × Phase d) × ℝ => G (P q.1 q.2))
      (ν.prod (volume.restrict (Icc u₀ t))) := by
    rw [hμ]
    exact hG.comp_aemeasurable (hPc.aemeasurable (MeasurableSet.univ.prod measurableSet_Icc))
  exact h.lintegral_prod_right'

theorem ofReal_mul_five {a b c e g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c * ENNReal.ofReal e *
      ENNReal.ofReal g = ENNReal.ofReal (a * b * c * e * g) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hb),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ha hb) hc),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) he)]

/-- eq:Bp core (l.1431-1440): the `L^p(f_t ⊗ f_t)` norm of a majorant
`S₁ I + S₂ I + S₃ J`, with `I = ∫ 1_{|Y|≤2ρ}`, `J = ∫ 1_{|Y|≤2ρ}/|W|` and `S_i` functions of the
first point. Terms with `I`: Hölder + occint (`b' = p-1`); the term with `J`: Jensen in time +
occint (`b' = p < d`). -/
theorem lp_three (hd : 1 ≤ d) : ∃ A : ℝ≥0, ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h ρ : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    IsRadialCutoff χ → IsPairPath K χ f N R u₀ t P →
    (∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u))) →
    LipschitzWith LR (KR K χ R) → 2 ≤ N → 0 < h → u₀ ≤ t → t - u₀ ≤ h →
    ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 → 0 < ρ →
    ∀ {wt g : Phase d → ℝ} {m : Pos d → ℝ} {Me M1 Pd Cw : ℝ}, Measurable wt → Measurable g →
    Measurable m → Integrable m → (∀ v, 0 ≤ m v ∧ m v ≤ Me) → ∫ v, m v ≤ M1 →
    (∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x, v') ≤ m v) →
    (∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd) →
    0 ≤ Cw → (∀ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (Cw * wt z)) → 0 ≤ Me → 0 ≤ M1 →
    ∀ {S₁ S₂ S₃ : Phase d → ℝ}, Measurable S₁ → Measurable S₂ → Measurable S₃ →
    ∀ {p : ℝ}, 1 ≤ p → p < d → ∀ {M₁ M₂ M₃ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ M₃ →
    ∫⁻ z, ENNReal.ofReal (S₁ z) ^ p ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal M₁ →
    ∫⁻ z, ENNReal.ofReal (S₂ z) ^ p ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal M₂ →
    ∫⁻ z, ENNReal.ofReal (S₃ z) ^ p ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal M₃ →
    ∀ {D : Phase d × Phase d → ℝ≥0∞}, (∀ zz, D zz ≤
      ENNReal.ofReal (S₁ zz.1) * (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1)) +
      ENNReal.ofReal (S₂ zz.1) * (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1)) +
      ENNReal.ofReal (S₃ zz.1) * (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * ρ)).indicator 1
        ((P zz u).1.1 - (P zz u).2.1) * ‖(P zz u).1.2 - (P zz u).2.2‖ₑ⁻¹)) →
    (∫⁻ zz, D zz ^ p ∂((volume.withDensity fun z => ENNReal.ofReal (g z)).prod
          (volume.withDensity fun z => ENNReal.ofReal (g z)))) ^ (1 / p) ≤
      ENNReal.ofReal (((12 * ρ) ^ (p - 1) * Cw * h * (occQ d A (p - 1) Me M1 * ρ ^ d) * M₁) ^
        (1 / p)) +
      ENNReal.ofReal (((12 * ρ) ^ (p - 1) * Cw * h * (occQ d A (p - 1) Me M1 * ρ ^ d) * M₂) ^
        (1 / p)) +
      ENNReal.ofReal ((h ^ (p - 1) * Cw * h * (occQ d A p Me M1 * ρ ^ d) * M₃) ^ (1 / p)) := by
  obtain ⟨A, hA⟩ := lp_occ_core hd
  refine ⟨A, ?_⟩
  intro K χ f N R u₀ t h ρ L LR P hχ hP hF hKR hN hh hut hth hsmall hρ wt g m Me M1 Pd Cw hwt
    hg hm hmi hmM hmI henv hdrift hCw hgw hMe hM1 S₁ S₂ S₃ hS₁ hS₂ hS₃ p hp hpd M₁ M₂ M₃ hM₁
    hM₂ hM₃ hI₁ hI₂ hI₃ D hD
  set μ := volume.withDensity fun z => ENNReal.ofReal (g z) with hμ
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hsf0 : SFinite (volume : Measure (Phase d)) := inferInstance
  have hsf1 : SFinite μ := Measure.withDensity.instSFinite
  have : SFinite (μ.prod μ) := Measure.prod.instSFinite
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  set I : Phase d × Phase d → ℝ≥0∞ := fun zz => ∫⁻ u in Icc u₀ t,
    (closedBall (0 : Pos d) (2 * ρ)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) with hIdef
  set J : Phase d × Phase d → ℝ≥0∞ := fun zz => ∫⁻ u in Icc u₀ t,
    (closedBall (0 : Pos d) (2 * ρ)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) *
      ‖(P zz u).1.2 - (P zz u).2.2‖ₑ⁻¹ with hJdef
  have hX : Measurable fun q : Phase d × Phase d => q.1.1 - q.2.1 := by fun_prop
  have hV : Measurable fun q : Phase d × Phase d => q.1.2 - q.2.2 := by fun_prop
  have hIm : AEMeasurable I (μ.prod μ) :=
    aemeasurable_timeInt hPc (G := fun q => (closedBall (0 : Pos d) (2 * ρ)).indicator
      (1 : Pos d → ℝ≥0∞) (q.1.1 - q.2.1))
      ((measurable_one.indicator measurableSet_closedBall).comp hX) _
  have hJm : AEMeasurable J (μ.prod μ) :=
    aemeasurable_timeInt hPc (G := fun q => (closedBall (0 : Pos d) (2 * ρ)).indicator
      (1 : Pos d → ℝ≥0∞) (q.1.1 - q.2.1) * ‖q.1.2 - q.2.2‖ₑ⁻¹)
      (((measurable_one.indicator measurableSet_closedBall).comp hX).mul hV.enorm.inv) _
  set X₁ : Phase d × Phase d → ℝ≥0∞ := fun zz => ENNReal.ofReal (S₁ zz.1) * I zz
  set X₂ : Phase d × Phase d → ℝ≥0∞ := fun zz => ENNReal.ofReal (S₂ zz.1) * I zz
  set X₃ : Phase d × Phase d → ℝ≥0∞ := fun zz => ENNReal.ofReal (S₃ zz.1) * J zz
  have hX₁ : AEMeasurable X₁ (μ.prod μ) :=
    (hS₁.ennreal_ofReal.comp measurable_fst).aemeasurable.mul hIm
  have hX₂ : AEMeasurable X₂ (μ.prod μ) :=
    (hS₂.ennreal_ofReal.comp measurable_fst).aemeasurable.mul hIm
  have hX₃ : AEMeasurable X₃ (μ.prod μ) :=
    (hS₃.ennreal_ofReal.comp measurable_fst).aemeasurable.mul hJm
  -- each term
  have hc₁ : ENNReal.ofReal (12 * ρ) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp1 ENNReal.ofReal_ne_top
  have hc₃ : ENNReal.ofReal h ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp1 ENNReal.ofReal_ne_top
  have hQ1 := occLp_le hd A (b' := p - 1) (by linarith) hρ.le hMe hM1
  have hQ2 := occLp_le hd A (b' := p) hpd hρ.le hMe hM1
  have hQ0 := occQ_nonneg (d := d) A (b' := p - 1) hMe hM1
  have hQ0' := occQ_nonneg (d := d) A (b' := p) hMe hM1
  have hρd : 0 ≤ ρ ^ d := by positivity
  have term : ∀ {S : Phase d → ℝ} {X : Phase d × Phase d → ℝ≥0∞} {c : ℝ} {b' M : ℝ},
      Measurable S → 0 ≤ c → 0 ≤ b' → b' < d → 0 ≤ M →
      ∫⁻ z, ENNReal.ofReal (S z) ^ p ∂μ ≤ ENNReal.ofReal M →
      (∀ zz, X zz ^ p ≤ ENNReal.ofReal c * ∫⁻ u in Icc u₀ t,
        (closedBall (0 : Pos d) (2 * ρ)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) *
          ‖(P zz u).1.2 - (P zz u).2.2‖ₑ ^ (-b')) →
      (∫⁻ zz, (ENNReal.ofReal (S zz.1) * X zz) ^ p ∂(μ.prod μ)) ^ (1 / p) ≤
        ENNReal.ofReal ((c * Cw * h * (occQ d A b' Me M1 * ρ ^ d) * M) ^ (1 / p)) := by
    intro S X c b' M hS hc hb0 hbd hM hSM hXb
    have h1 := hA hP hF hKR hN hh hut hth hsmall hwt hg hm hmi hmM hmI henv hdrift hCw hgw hS
      hp0.le hb0 ENNReal.ofReal_ne_top hXb
    have hQ := occLp_le hd A (b' := b') hbd hρ.le hMe hM1
    have hQn := occQ_nonneg (d := d) A (b' := b') hMe hM1
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.rpow_le_rpow (h1.trans ?_) (by positivity)
    rw [← ofReal_mul_five hc hCw hh.le (by positivity)]
    gcongr
  have hT₁ : (∫⁻ zz, X₁ zz ^ p ∂(μ.prod μ)) ^ (1 / p) ≤
      ENNReal.ofReal (((12 * ρ) ^ (p - 1) * Cw * h * (occQ d A (p - 1) Me M1 * ρ ^ d) * M₁) ^
        (1 / p)) :=
    term (X := I) hS₁ (by positivity) hp1 (by linarith) hM₁ hI₁ fun zz => by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1]
      exact lp_time_I hχ hP hF hKR hN hut hth hsmall hρ hp zz
  have hT₂ : (∫⁻ zz, X₂ zz ^ p ∂(μ.prod μ)) ^ (1 / p) ≤
      ENNReal.ofReal (((12 * ρ) ^ (p - 1) * Cw * h * (occQ d A (p - 1) Me M1 * ρ ^ d) * M₂) ^
        (1 / p)) :=
    term (X := I) hS₂ (by positivity) hp1 (by linarith) hM₂ hI₂ fun zz => by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1]
      exact lp_time_I hχ hP hF hKR hN hut hth hsmall hρ hp zz
  have hT₃ : (∫⁻ zz, X₃ zz ^ p ∂(μ.prod μ)) ^ (1 / p) ≤
      ENNReal.ofReal ((h ^ (p - 1) * Cw * h * (occQ d A p Me M1 * ρ ^ d) * M₃) ^ (1 / p)) :=
    term (X := J) hS₃ (by positivity) hp0.le hpd hM₃ hI₃ fun zz => by
      rw [← ENNReal.ofReal_rpow_of_nonneg hh.le hp1]
      exact lp_time_J hP hF hKR hN hth hp zz
  have hmink : (∫⁻ zz, (X₁ zz + X₂ zz + X₃ zz) ^ p ∂(μ.prod μ)) ^ (1 / p) ≤
      (∫⁻ zz, X₁ zz ^ p ∂(μ.prod μ)) ^ (1 / p) + (∫⁻ zz, X₂ zz ^ p ∂(μ.prod μ)) ^ (1 / p) +
        (∫⁻ zz, X₃ zz ^ p ∂(μ.prod μ)) ^ (1 / p) := by
    have e1 := ENNReal.lintegral_Lp_add_le (hX₁.add hX₂) hX₃ hp
    have e2 := ENNReal.lintegral_Lp_add_le hX₁ hX₂ hp
    simp only [Pi.add_apply] at e1 e2
    exact e1.trans (add_le_add_left e2 _)
  calc (∫⁻ zz, D zz ^ p ∂(μ.prod μ)) ^ (1 / p)
      ≤ (∫⁻ zz, (X₁ zz + X₂ zz + X₃ zz) ^ p ∂(μ.prod μ)) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun zz => ?_) (by positivity)
        exact ENNReal.rpow_le_rpow (hD zz) hp0.le
    _ ≤ _ := hmink.trans (add_le_add (add_le_add hT₁ hT₂) hT₃)

/-- eq:intder in majorant form (l.1424-1430): with `Σ_u ≤ k σ(z₁)` along the path and
`1 ≤ 2σ`, the endpoint-velocity derivative is bounded by `S₁ I + S₂ I + S₃ J`. -/
theorem bp_pointwise {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ}
    {N : ℕ} {R u₀ t h r b lam : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    {cutoff : Bool}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hh : 0 < h)
    (hh1 : h ≤ 1) (hr : 0 < r)
    (hχ : IsRadialCutoff χ) {M Kmax Lr CS C La : ℝ}
    (hM0 : 0 ≤ M) (hdχ : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2χ : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0)
    (hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0) (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kmax)
    (hLr : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lr * ‖y' - y‖) (hLr0 : 0 ≤ Lr)
    (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hLa0 : 0 ≤ La) (hb : 0 < b) (hlam : 0 < lam)
    (ha0 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z)
    (haL : ∀ u ∈ Icc u₀ t, ∀ z z', |a u z' - a u z| ≤ La * ‖z' - z‖)
    (hS : ∀ u ∈ Icc u₀ t, ∀ z, ‖ψ (a u z / b) • velScore (f u) z‖ ≤ CS * (a u z + b)⁻¹)
    (hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a u z' / b) • velScore (f u) z' - ψ (a u z / b) • velScore (f u) z‖ ≤
        C * (a u z + b)⁻¹ ^ 2 * ‖z' - z‖)
    (hint : ∀ ζ, IntervalIntegrable (fun u => (1 - (t - u) / h) *
      pairG K χ ψ r b lam cutoff (f u) (a u) (P ζ u).1 (P ζ u).2) volume u₀ t)
    {k : ℝ} {σ : Phase d → ℝ} (hk : 0 ≤ k) (hσ1 : ∀ z, 1 ≤ 2 * σ z)
    (hcomp : ∀ ζ, ∀ u ∈ Icc u₀ t, (a u (P ζ u).1 + b)⁻¹ ≤ k * σ ζ.1)
    (ζ : Phase d × Phase d) :
    ‖pairBVelDeriv K χ ψ f a r b lam h u₀ t cutoff P ζ‖ₑ ≤
      ENNReal.ofReal (4 * (CS + C) * Lr * h * (k * σ ζ.1)) *
        (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * (3 * r / 2))).indicator 1
          ((P ζ u).1.1 - (P ζ u).2.1)) +
      ENNReal.ofReal ((2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * (k * σ ζ.1) ^ 2) *
        (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * (3 * r / 2))).indicator 1
          ((P ζ u).1.1 - (P ζ u).2.1)) +
      ENNReal.ofReal ((4 * max (4 * M) 2 * CS * Kmax * k + 2) * σ ζ.1) *
        (∫⁻ u in Icc u₀ t, (closedBall (0 : Pos d) (2 * (3 * r / 2))).indicator 1
          ((P ζ u).1.1 - (P ζ u).2.1) * ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹) := by
  have h0 := pairBVelDeriv_enorm_le hP hF hKR hN hut hth hsmall hh hh1 hr hχ hM0 hdχ hMχ h2χ
    hKr0 hKmax hLr hLr0 hCS hC hLa0 hb hlam ha0 haL hS hSl hint ζ
  have e3 : 2 * (3 * r / 2) = 3 * r := by ring
  rw [e3]
  refine h0.trans ?_
  have hKm0 : 0 ≤ Kmax := (norm_nonneg _).trans (hKmax 0)
  have hσ0 : 0 ≤ σ ζ.1 := by linarith [hσ1 ζ.1]
  set c₂ : ℝ := 2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La with hc₂
  set c₃ : ℝ := 4 * max (4 * M) 2 * CS * Kmax with hc₃
  have hc₂0 : 0 ≤ c₂ := by
    have : 0 ≤ max (4 * M) 2 := le_max_of_le_right (by norm_num)
    positivity
  have hc₃0 : 0 ≤ c₃ := by
    have : 0 ≤ max (4 * M) 2 := le_max_of_le_right (by norm_num)
    positivity
  set E : Pos d → ℝ≥0∞ := (closedBall (0 : Pos d) (3 * r)).indicator 1 with hE
  set S₁ : ℝ := 4 * (CS + C) * Lr * h * (k * σ ζ.1)
  set S₂ : ℝ := c₂ * (k * σ ζ.1) ^ 2
  set S₃ : ℝ := (c₃ * k + 2) * σ ζ.1
  have hpt : ∀ u ∈ Icc u₀ t,
      E ((P ζ u).1.1 - (P ζ u).2.1) *
        (ENNReal.ofReal ((a u (P ζ u).1 + b)⁻¹ * (4 * (CS + C) * Lr * (t - u) +
            c₂ * (a u (P ζ u).1 + b)⁻¹)) +
          ENNReal.ofReal (c₃ * (a u (P ζ u).1 + b)⁻¹ + 1) *
            ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹) ≤
      (ENNReal.ofReal S₁ * E ((P ζ u).1.1 - (P ζ u).2.1) +
        ENNReal.ofReal S₂ * E ((P ζ u).1.1 - (P ζ u).2.1)) +
      ENNReal.ofReal S₃ * (E ((P ζ u).1.1 - (P ζ u).2.1) *
        ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹) := by
    intro u hu
    set Su : ℝ := (a u (P ζ u).1 + b)⁻¹ with hSudef
    have hSu0 : 0 ≤ Su := inv_nonneg.2 (by linarith [ha0 u hu (P ζ u).1])
    have hSuk : Su ≤ k * σ ζ.1 := hcomp ζ u hu
    have htu0 : 0 ≤ t - u := by linarith [hu.2]
    have htu : t - u ≤ h := by linarith [hu.1]
    have hA0 : 0 ≤ 4 * (CS + C) * Lr := by positivity
    have h1 : ENNReal.ofReal (Su * (4 * (CS + C) * Lr * (t - u) + c₂ * Su)) ≤
        ENNReal.ofReal S₁ + ENNReal.ofReal S₂ := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      have e1 : Su * (4 * (CS + C) * Lr * (t - u)) ≤ (k * σ ζ.1) * (4 * (CS + C) * Lr * h) :=
        mul_le_mul hSuk (mul_le_mul_of_nonneg_left htu hA0) (by positivity) (by positivity)
      have e2 : Su * (c₂ * Su) ≤ c₂ * (k * σ ζ.1) ^ 2 := by
        have := mul_le_mul hSuk hSuk hSu0 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left this hc₂0]
      have : S₁ = (k * σ ζ.1) * (4 * (CS + C) * Lr * h) := by ring
      rw [this, mul_add]
      linarith
    have h2 : ENNReal.ofReal (c₃ * Su + 1) ≤ ENNReal.ofReal S₃ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left hSuk hc₃0
      have := hσ1 ζ.1
      have : S₃ = c₃ * (k * σ ζ.1) + 2 * σ ζ.1 := by ring
      linarith
    calc E ((P ζ u).1.1 - (P ζ u).2.1) *
          (ENNReal.ofReal (Su * (4 * (CS + C) * Lr * (t - u) + c₂ * Su)) +
            ENNReal.ofReal (c₃ * Su + 1) * ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹)
        ≤ E ((P ζ u).1.1 - (P ζ u).2.1) * ((ENNReal.ofReal S₁ + ENNReal.ofReal S₂) +
            ENNReal.ofReal S₃ * ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹) := by
          gcongr
      _ = _ := by ring
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hQ : AEMeasurable (fun u => P ζ u) (volume.restrict (Icc u₀ t)) :=
    (hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu => ⟨mem_univ _, hu⟩)).aemeasurable measurableSet_Icc
  have hX : Measurable fun q : Phase d × Phase d => q.1.1 - q.2.1 := by fun_prop
  have hEm : AEMeasurable (fun u => E ((P ζ u).1.1 - (P ζ u).2.1)) (volume.restrict (Icc u₀ t)) :=
    (measurable_one.indicator measurableSet_closedBall).comp_aemeasurable
      (hX.comp_aemeasurable hQ)
  calc _ ≤ ∫⁻ u in Icc u₀ t, ((ENNReal.ofReal S₁ * E ((P ζ u).1.1 - (P ζ u).2.1) +
        ENNReal.ofReal S₂ * E ((P ζ u).1.1 - (P ζ u).2.1)) +
      ENNReal.ofReal S₃ * (E ((P ζ u).1.1 - (P ζ u).2.1) *
        ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹)) := setLIntegral_mono' measurableSet_Icc hpt
    _ = _ := by
      rw [lintegral_add_left' (f := fun u => ENNReal.ofReal S₁ * E ((P ζ u).1.1 - (P ζ u).2.1) +
          ENNReal.ofReal S₂ * E ((P ζ u).1.1 - (P ζ u).2.1))
          ((hEm.const_mul _).add (hEm.const_mul _)),
        lintegral_add_left' (f := fun u => ENNReal.ofReal S₁ * E ((P ζ u).1.1 - (P ζ u).2.1))
          (hEm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end KineticRiesz.Impl.LaneC.LemPairAux
