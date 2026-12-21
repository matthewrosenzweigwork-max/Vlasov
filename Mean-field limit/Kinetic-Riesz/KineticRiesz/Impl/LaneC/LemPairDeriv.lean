module

public import KineticRiesz.Impl.LaneC.LemPairVar
public import KineticRiesz.Impl.LaneC.LemPairTime
public import KineticRiesz.Frozen.LaneC.Sec2.PairBVelDeriv
public import KineticRiesz.Frozen.LaneC.Sec2.PairBScoreDeriv

/-!
# lem:pair, row 8: the derivative bound in the endpoint velocities (eq:intder, l.1424-1430)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- A one-point Lipschitz bound at `x₀` bounds the Fréchet derivative there (which is `0` where
the map is not differentiable). -/
theorem fderiv_enorm_le_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} {x₀ : E} {C : ℝ≥0∞} (h : ∀ᶠ x in 𝓝 x₀, ‖H x - H x₀‖ₑ ≤ C * ‖x - x₀‖ₑ) :
    ‖fderiv ℝ H x₀‖ₑ ≤ C := by
  by_cases hC : C = ⊤
  · rw [hC]; exact le_top
  by_cases hd : DifferentiableAt ℝ H x₀
  · have hlip : ∀ᶠ x in 𝓝 x₀, ‖H x - H x₀‖ ≤ C.toReal * ‖x - x₀‖ := by
      filter_upwards [h] with x hx
      have h1 : ENNReal.ofReal ‖H x - H x₀‖ ≤ ENNReal.ofReal (C.toReal * ‖x - x₀‖) := by
        rw [ofReal_norm_eq_enorm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hC, ofReal_norm_eq_enorm]
        exact hx
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).1 h1
    have := hd.hasFDerivAt.le_of_lip' ENNReal.toReal_nonneg hlip
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_toReal hC]
    exact ENNReal.ofReal_le_ofReal this
  · rw [fderiv_zero_of_not_differentiableAt hd, ← ofReal_norm_eq_enorm, norm_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- Variation of a parametric interval integral, controlled pointwise in time. -/
theorem intervalIntegral_sub_enorm_le {E : Type*} [NormedAddCommGroup E] {F : E → ℝ → ℝ}
    {u₀ t : ℝ} (hut : u₀ ≤ t) (hint : ∀ x, IntervalIntegrable (F x) volume u₀ t) {x x₀ : E}
    {D : ℝ → ℝ≥0∞} (hD : ∀ u ∈ Icc u₀ t, ‖F x u - F x₀ u‖ₑ ≤ ‖x - x₀‖ₑ * D u) :
    ‖(∫ u in u₀..t, F x u) - ∫ u in u₀..t, F x₀ u‖ₑ ≤ ‖x - x₀‖ₑ * ∫⁻ u in Icc u₀ t, D u := by
  rw [← intervalIntegral.integral_sub (hint x) (hint x₀), intervalIntegral.integral_of_le hut]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ u in Ioc u₀ t, ‖F x u - F x₀ u‖ₑ ≤ ∫⁻ u in Icc u₀ t, ‖F x u - F x₀ u‖ₑ :=
        lintegral_mono_set Ioc_subset_Icc_self
    _ ≤ ∫⁻ u in Icc u₀ t, ‖x - x₀‖ₑ * D u := setLIntegral_mono' measurableSet_Icc hD
    _ = _ := lintegral_const_mul' _ _ enorm_ne_top

/-- Displacements of the pair at time `u` when the endpoint velocities move from those of `ζ` to
`vv'` (from `pairPath_vel_var`). -/
theorem pairPath_disp {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t h : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hh1 : h ≤ 1)
    (ζ : Phase d × Phase d) (vv' : Pos d × Pos d) {u : ℝ} (hu : u ∈ Icc u₀ t) :
    ‖(P (withVel ζ vv') u).1 - (P ζ u).1‖ ≤ 2 * ‖vv' - (ζ.1.2, ζ.2.2)‖ ∧
    ‖((P (withVel ζ vv') u).1.1 - (P (withVel ζ vv') u).2.1) - ((P ζ u).1.1 - (P ζ u).2.1)‖ ≤
      4 * (t - u) * ‖vv' - (ζ.1.2, ζ.2.2)‖ ∧
    ‖((P (withVel ζ vv') u).1.2 - (P (withVel ζ vv') u).2.2) - ((P ζ u).1.2 - (P ζ u).2.2)‖ ≤
      4 * ‖vv' - (ζ.1.2, ζ.2.2)‖ := by
  have hw : withVel ζ (ζ.1.2, ζ.2.2) = ζ := rfl
  obtain ⟨hX, hV⟩ := pairPath_vel_var hP hF hKR hN hut hth hsmall ζ (ζ.1.2, ζ.2.2) vv' hu
  rw [hw] at hX hV
  set δ := ‖vv' - (ζ.1.2, ζ.2.2)‖
  set ζ' := withVel ζ vv'
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have htu : t - u ≤ 1 := by linarith [hu.1]
  have htu0 : 0 ≤ t - u := by linarith [hu.2]
  have hX1 : ‖(P ζ' u).1.1 - (P ζ u).1.1‖ ≤ 2 * (t - u) * δ :=
    (norm_fst_le (posPair P ζ' u - posPair P ζ u)).trans hX
  have hX2 : ‖(P ζ' u).2.1 - (P ζ u).2.1‖ ≤ 2 * (t - u) * δ :=
    (norm_snd_le (posPair P ζ' u - posPair P ζ u)).trans hX
  have hV1 : ‖(P ζ' u).1.2 - (P ζ u).1.2‖ ≤ 2 * δ :=
    (norm_fst_le (velPair P ζ' u - velPair P ζ u)).trans hV
  have hV2 : ‖(P ζ' u).2.2 - (P ζ u).2.2‖ ≤ 2 * δ :=
    (norm_snd_le (velPair P ζ' u - velPair P ζ u)).trans hV
  have h2 : 2 * (t - u) * δ ≤ 2 * δ := by
    have := mul_le_mul_of_nonneg_right htu (mul_nonneg zero_le_two hδ0); linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.norm_def]
    exact max_le (hX1.trans h2) hV1
  · have e : ((P ζ' u).1.1 - (P ζ' u).2.1) - ((P ζ u).1.1 - (P ζ u).2.1) =
        ((P ζ' u).1.1 - (P ζ u).1.1) - ((P ζ' u).2.1 - (P ζ u).2.1) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · have e : ((P ζ' u).1.2 - (P ζ' u).2.2) - ((P ζ u).1.2 - (P ζ u).2.2) =
        ((P ζ' u).1.2 - (P ζ u).1.2) - ((P ζ' u).2.2 - (P ζ u).2.2) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith

/-- The per-time variation of `G_u` along the pair path, in `ℝ≥0∞` (fine form; the bound is `⊤`
where the relative velocity vanishes inside the `3r`-ball). -/
theorem pairG_path_diff_enorm {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {f : ℝ → Phase d → ℝ}
    {N : ℕ} {R u₀ t h r b lam : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    {cutoff : Bool} {g a : Phase d → ℝ}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hh1 : h ≤ 1)
    (hχ : IsRadialCutoff χ) {M Kmax Lr CS C La : ℝ}
    (hM0 : 0 ≤ M) (hdχ : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2χ : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0)
    (hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0) (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kmax)
    (hLr : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lr * ‖y' - y‖) (hLr0 : 0 ≤ Lr)
    (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hLa0 : 0 ≤ La) (hb : 0 < b) (hlam : 0 < lam)
    (ha0 : ∀ z, 0 ≤ a z) (haL : ∀ z z', |a z' - a z| ≤ La * ‖z' - z‖)
    (hS : ∀ z, ‖ψ (a z / b) • velScore g z‖ ≤ CS * (a z + b)⁻¹)
    (hSl : ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a z' / b) • velScore g z' - ψ (a z / b) • velScore g z‖ ≤
        C * (a z + b)⁻¹ ^ 2 * ‖z' - z‖)
    (ζ : Phase d × Phase d) (vv' : Pos d × Pos d) {u : ℝ} (hu : u ∈ Icc u₀ t)
    (hδb : 2 * ‖vv' - (ζ.1.2, ζ.2.2)‖ ≤ b) (hδr : 4 * ‖vv' - (ζ.1.2, ζ.2.2)‖ ≤ r) :
    ‖pairG K χ ψ r b lam cutoff g a (P (withVel ζ vv') u).1 (P (withVel ζ vv') u).2 -
        pairG K χ ψ r b lam cutoff g a (P ζ u).1 (P ζ u).2‖ₑ ≤
      ‖vv' - (ζ.1.2, ζ.2.2)‖ₑ *
        (closedBall (0 : Pos d) (3 * r)).indicator 1 ((P ζ u).1.1 - (P ζ u).2.1) *
        (ENNReal.ofReal ((a (P ζ u).1 + b)⁻¹ * (4 * (CS + C) * Lr * (t - u) +
            (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * (a (P ζ u).1 + b)⁻¹)) +
          ENNReal.ofReal (4 * max (4 * M) 2 * CS * Kmax * (a (P ζ u).1 + b)⁻¹ + 1) *
            ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹) := by
  obtain ⟨hQ1, hY, hWd⟩ := pairPath_disp hP hF hKR hN hut hth hsmall hh1 ζ vv' hu
  set δ := ‖vv' - (ζ.1.2, ζ.2.2)‖ with hδdef
  set Q := P ζ u
  set Q' := P (withVel ζ vv') u
  set Sg := (a Q.1 + b)⁻¹ with hSgdef
  set A1 := 4 * (CS + C) * Lr
  set A2 := 2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La
  set A3 := 4 * max (4 * M) 2 * CS * Kmax
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have htu0 : 0 ≤ t - u := by linarith [hu.2]
  have htu1 : t - u ≤ 1 := by linarith [hu.1]
  have hY' : ‖(Q'.1.1 - Q'.2.1) - (Q.1.1 - Q.2.1)‖ ≤ r := by
    refine hY.trans ?_
    have := mul_le_mul_of_nonneg_right htu1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ0)
    linarith
  have hab : 0 < a Q.1 + b := by linarith [ha0 Q.1]
  have hSg0 : 0 ≤ Sg := (inv_pos.2 hab).le
  have hK1 : 0 ≤ max (4 * M) 2 := le_max_of_le_right zero_le_two
  have hKm0 : 0 ≤ Kmax := (norm_nonneg _).trans (hKmax 0)
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  by_cases hY3 : ‖Q.1.1 - Q.2.1‖ ≤ 3 * r
  swap
  · push Not at hY3
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hY'
    have hfar : 2 * r < ‖Q.1.1 - Q.2.1‖ := by linarith
    have hfar' : 2 * r < ‖Q'.1.1 - Q'.2.1‖ := by
      have := norm_sub_norm_le (Q.1.1 - Q.2.1) ((Q.1.1 - Q.2.1) - (Q'.1.1 - Q'.2.1))
      rw [sub_sub_cancel] at this
      rw [norm_sub_rev] at hY'
      linarith
    rw [pairG_eq_zero_of_far hKr0 hfar, pairG_eq_zero_of_far hKr0 hfar', sub_zero]
    simp
  have hind : (closedBall (0 : Pos d) (3 * r)).indicator (1 : Pos d → ℝ≥0∞) (Q.1.1 - Q.2.1) = 1 :=
    by rw [indicator_of_mem (by simpa [mem_closedBall, dist_zero_right] using hY3), Pi.one_apply]
  rw [hind, mul_one]
  by_cases hW : Q.1.2 - Q.2.2 = 0
  · by_cases hvv : vv' = (ζ.1.2, ζ.2.2)
    · have : withVel ζ vv' = ζ := by rw [hvv]; rfl
      have hQQ : Q' = Q := by simp only [Q', Q]; rw [this]
      rw [hQQ, sub_self, enorm_zero]
      exact zero_le
    · have hne : ‖vv' - (ζ.1.2, ζ.2.2)‖ₑ ≠ 0 := by
        rw [enorm_ne_zero]; exact sub_ne_zero.2 hvv
      have hpos : ENNReal.ofReal (A3 * Sg + 1) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [hW, enorm_zero, ENNReal.inv_zero, ENNReal.mul_top hpos, add_top,
        ENNReal.mul_top hne]
      exact le_top
  have hWp : 0 < ‖Q.1.2 - Q.2.2‖ := norm_pos_iff.2 hW
  have key := pairG_diff_pt (cutoff := cutoff) (lam := lam) hχ hM0 hdχ hMχ h2χ hKr0 hKmax hLr hLr0 hCS hC hLa0 hb
    hlam ha0 haL hS hSl hδ0 htu0 hQ1 hY hWd hδb (by
      have := mul_le_mul_of_nonneg_right htu1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ0)
      linarith) hW
  rw [indicator_of_mem (by simpa [mem_closedBall, dist_zero_right] using hY3), Pi.one_apply,
    mul_one] at key
  rw [Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  have e : δ * (Sg * (A1 * (t - u) + A2 * Sg + A3 / ‖Q.1.2 - Q.2.2‖)) =
      δ * (Sg * (A1 * (t - u) + A2 * Sg)) + δ * (A3 * Sg) * ‖Q.1.2 - Q.2.2‖⁻¹ := by
    rw [div_eq_mul_inv]; ring
  rw [e, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
  refine (ENNReal.ofReal_add_le).trans (le_of_le_of_eq (add_le_add ?_ ?_) (mul_add _ _ _).symm)
  · rw [ENNReal.ofReal_mul hδ0]
  · rw [ENNReal.ofReal_mul (mul_nonneg hδ0 (mul_nonneg hA3 hSg0)), ENNReal.ofReal_mul hδ0,
      ENNReal.ofReal_inv_of_pos hWp, mul_assoc]
    gcongr
    linarith

/-- Regrouping `((x₁,v₁),(x₂,v₂)) ↦ ((x₁,x₂),(v₁,v₂))` preserves Lebesgue measure. -/
theorem measurePreserving_regroup :
    MeasurePreserving (fun zz : Phase d × Phase d => ((zz.1.1, zz.2.1), (zz.1.2, zz.2.2)))
      (volume : Measure (Phase d × Phase d))
      ((volume : Measure (Pos d × Pos d)).prod (volume : Measure (Pos d × Pos d))) := by
  have mA := measurePreserving_prodAssoc (volume : Measure (Pos d)) (volume : Measure (Pos d))
    ((volume : Measure (Pos d)).prod (volume : Measure (Pos d)))
  have mB := measurePreserving_prodAssoc (volume : Measure (Pos d)) (volume : Measure (Pos d))
    (volume : Measure (Pos d))
  have mS := (Measure.measurePreserving_swap (μ := (volume : Measure (Pos d)))
    (ν := (volume : Measure (Pos d))))
  have mC := measurePreserving_prodAssoc (volume : Measure (Pos d)) (volume : Measure (Pos d))
    ((volume : Measure (Pos d)).prod (volume : Measure (Pos d)))
  have m2 := (MeasurePreserving.id (volume : Measure (Pos d))).prod mB.symm
  have m3 := (MeasurePreserving.id (volume : Measure (Pos d))).prod
    (mS.prod (MeasurePreserving.id (volume : Measure (Pos d))))
  have m4 := (MeasurePreserving.id (volume : Measure (Pos d))).prod mB
  have mAll := mC.symm.comp (m4.comp (m3.comp (m2.comp mA)))
  exact mAll

/-- Rademacher in the velocities plus Fubini: a jointly continuous family `Ψ x`, locally
Lipschitz in the velocities, is differentiable in `(v₁, v₂)` at a.e. pair, for any `μ ≪ vol`. -/
theorem ae_differentiableAt_withVel {Ψ : (Pos d × Pos d) → (Pos d × Pos d) → ℝ}
    (hc : Continuous (Function.uncurry Ψ)) (hL : ∀ x, LocallyLipschitz (Ψ x))
    {μ : Measure (Phase d × Phase d)} (hμ : μ ≪ volume) :
    ∀ᵐ zz ∂μ, DifferentiableAt ℝ (Ψ (zz.1.1, zz.2.1)) (zz.1.2, zz.2.2) := by
  have : (volume : Measure (Pos d × Pos d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hS : MeasurableSet {p : (Pos d × Pos d) × (Pos d × Pos d) |
      DifferentiableAt ℝ (Ψ p.1) p.2} := measurableSet_of_differentiableAt_with_param ℝ hc
  have h1 : ∀ᵐ p ∂((volume : Measure (Pos d × Pos d)).prod (volume : Measure (Pos d × Pos d))),
      p ∈ {p : (Pos d × Pos d) × (Pos d × Pos d) | DifferentiableAt ℝ (Ψ p.1) p.2} :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 (Eventually.of_forall fun x =>
      KineticRiesz.Impl.LaneA.ForceC1.ae_differentiableAt_of_locallyLipschitz volume (hL x))
  have h2 := measurePreserving_regroup.quasiMeasurePreserving.ae h1
  exact hμ.ae_le h2

/-- The velocity derivative of a jointly continuous family is Borel in the pair. -/
theorem measurable_fderiv_withVel {Ψ : (Pos d × Pos d) → (Pos d × Pos d) → ℝ}
    (hc : Continuous (Function.uncurry Ψ)) :
    Measurable fun zz : Phase d × Phase d => fderiv ℝ (Ψ (zz.1.1, zz.2.1)) (zz.1.2, zz.2.2) := by
  have h := measurable_fderiv_with_param ℝ hc
  have he : Measurable fun zz : Phase d × Phase d => ((zz.1.1, zz.2.1), (zz.1.2, zz.2.2)) :=
    measurePreserving_regroup.measurable
  exact h.comp he

theorem window_weight_enorm_le {t u h u₀ : ℝ} (hh : 0 < h) (hth : t - u₀ ≤ h)
    (hu : u ∈ Icc u₀ t) : ‖1 - (t - u) / h‖ₑ ≤ 1 := by
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_one, Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ (t - u) / h := div_nonneg (by linarith [hu.2]) hh.le
  have h2 : (t - u) / h ≤ 1 := (div_le_one hh).2 (by linarith [hu.1])
  constructor <;> linarith

/-- eq:intder: the velocity derivative of `B_t` at `ζ` is bounded by the time integral of the
pointwise variation constants of `G_u` along the pair path. -/
theorem pairBVelDeriv_enorm_le {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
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
    (ζ : Phase d × Phase d) :
    ‖pairBVelDeriv K χ ψ f a r b lam h u₀ t cutoff P ζ‖ₑ ≤
      ∫⁻ u in Icc u₀ t,
        (closedBall (0 : Pos d) (3 * r)).indicator 1 ((P ζ u).1.1 - (P ζ u).2.1) *
        (ENNReal.ofReal ((a u (P ζ u).1 + b)⁻¹ * (4 * (CS + C) * Lr * (t - u) +
            (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * (a u (P ζ u).1 + b)⁻¹)) +
          ENNReal.ofReal (4 * max (4 * M) 2 * CS * Kmax * (a u (P ζ u).1 + b)⁻¹ + 1) *
            ‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹) := by
  unfold pairBVelDeriv
  refine fderiv_enorm_le_of_local ?_
  set x₀ : Pos d × Pos d := (ζ.1.2, ζ.2.2) with hx₀
  have hε : 0 < min (b / 2) (r / 4) := lt_min (by positivity) (by positivity)
  filter_upwards [ball_mem_nhds x₀ hε] with vv' hvv'
  rw [mem_ball, dist_eq_norm] at hvv'
  have hδb : 2 * ‖vv' - (ζ.1.2, ζ.2.2)‖ ≤ b := by
    have := hvv'.le.trans (min_le_left _ _); linarith
  have hδr : 4 * ‖vv' - (ζ.1.2, ζ.2.2)‖ ≤ r := by
    have := hvv'.le.trans (min_le_right _ _); linarith
  have hw : withVel ζ x₀ = ζ := rfl
  unfold pairB
  rw [hw, mul_comm]
  refine intervalIntegral_sub_enorm_le (F := fun vv u => (1 - (t - u) / h) *
      pairG K χ ψ r b lam cutoff (f u) (a u) (P (withVel ζ vv) u).1 (P (withVel ζ vv) u).2)
    hut (fun vv => hint (withVel ζ vv)) (x₀ := x₀) fun u hu => ?_
  simp only [hw]
  rw [← mul_sub, enorm_mul]
  have hG := pairG_path_diff_enorm (cutoff := cutoff) (lam := lam) hP hF hKR hN hut hth hsmall
    hh1 hχ hM0 hdχ hMχ h2χ hKr0 hKmax hLr hLr0 hCS hC hLa0 hb hlam (ha0 u hu) (haL u hu)
    (hS u hu) (hSl u hu) ζ vv' hu hδb hδr
  calc ‖1 - (t - u) / h‖ₑ * ‖_ - _‖ₑ ≤ 1 * ‖_ - _‖ₑ :=
        mul_le_mul' (window_weight_enorm_le hh hth hu) le_rfl
    _ = _ := one_mul _
    _ ≤ _ := hG.trans (le_of_eq (mul_assoc _ _ _))

/-- Uniform (crude) per-time variation of `G_u` along the pair path. -/
theorem pairG_path_diff_crude {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {f : ℝ → Phase d → ℝ}
    {N : ℕ} {R u₀ t h r b lam : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    {cutoff : Bool} {g a : Phase d → ℝ}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hh1 : h ≤ 1)
    (hχ : IsRadialCutoff χ) {M Kmax Lr CS C La : ℝ}
    (hM0 : 0 ≤ M) (hdχ : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2χ : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0) (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kmax)
    (hLr : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lr * ‖y' - y‖) (hLr0 : 0 ≤ Lr)
    (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hLa0 : 0 ≤ La) (hb : 0 < b) (hlam : 0 < lam)
    (ha0 : ∀ z, 0 ≤ a z) (ha1 : ∀ z, a z ≤ 1) (haL : ∀ z z', |a z' - a z| ≤ La * ‖z' - z‖)
    (hS : ∀ z, ‖ψ (a z / b) • velScore g z‖ ≤ CS * (a z + b)⁻¹)
    (hSl : ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a z' / b) • velScore g z' - ψ (a z / b) • velScore g z‖ ≤
        C * (a z + b)⁻¹ ^ 2 * ‖z' - z‖)
    (ζ : Phase d × Phase d) (vv' : Pos d × Pos d) {u : ℝ} (hu : u ∈ Icc u₀ t)
    (hδb : 2 * ‖vv' - (ζ.1.2, ζ.2.2)‖ ≤ b) :
    |pairG K χ ψ r b lam cutoff g a (P (withVel ζ vv') u).1 (P (withVel ζ vv') u).2 -
        pairG K χ ψ r b lam cutoff g a (P ζ u).1 (P ζ u).2| ≤
      ‖vv' - (ζ.1.2, ζ.2.2)‖ * (b⁻¹ * (4 * (CS + C) * Lr +
        (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * b⁻¹ +
        4 * CS * Kmax * M * ((1 + b) / lam))) := by
  obtain ⟨hQ1, hY, hWd⟩ := pairPath_disp hP hF hKR hN hut hth hsmall hh1 ζ vv' hu
  have htu0 : 0 ≤ t - u := by linarith [hu.2]
  have htu1 : t - u ≤ 1 := by linarith [hu.1]
  have key := pairG_diff_pt_crude (cutoff := cutoff) (lam := lam) hχ hM0 hdχ hMχ h2χ hKmax hLr
    hLr0 hCS hC hLa0 hb hlam ha0 haL hS hSl (norm_nonneg _) htu0 hQ1 hY hWd hδb
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  set α := a (P ζ u).1
  have hα0 : 0 ≤ α := ha0 _
  have hab : 0 < α + b := by linarith
  have hSg : (α + b)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith)
  have hSg0 : 0 ≤ (α + b)⁻¹ := (inv_pos.2 hab).le
  have hK1 : 0 ≤ max (4 * M) 2 := le_max_of_le_right zero_le_two
  have hKm0 : 0 ≤ Kmax := (norm_nonneg _).trans (hKmax 0)
  have hA1 : 0 ≤ 4 * (CS + C) * Lr := by positivity
  have hA2 : 0 ≤ 2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La := by positivity
  have hA3 : 0 ≤ 4 * CS * Kmax * M := by positivity
  have h1 : 4 * (CS + C) * Lr * (t - u) ≤ 4 * (CS + C) * Lr :=
    mul_le_of_le_one_right hA1 htu1
  have h2 : (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * (α + b)⁻¹ ≤
      (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * b⁻¹ :=
    mul_le_mul_of_nonneg_left hSg hA2
  have h3 : 4 * CS * Kmax * M * ((α + b) / lam) ≤ 4 * CS * Kmax * M * ((1 + b) / lam) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [ha1 (P ζ u).1])
      hlam.le) hA3
  have hin : 0 ≤ 4 * (CS + C) * Lr * (t - u) +
      (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * (α + b)⁻¹ +
      4 * CS * Kmax * M * ((α + b) / lam) := by
    have : 0 ≤ (α + b) / lam := div_nonneg hab.le hlam.le
    positivity
  exact mul_le_mul hSg (add_le_add (add_le_add h1 h2) h3) hin (inv_pos.2 hb).le

/-- `vv ↦ B_t(withVel ζ vv)` is locally Lipschitz (the input to Rademacher). -/
theorem pairB_withVel_locallyLipschitz {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ}
    {N : ℕ} {R u₀ t h r b lam : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    {cutoff : Bool}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32)
    (hh : 0 < h) (hh1 : h ≤ 1)
    (hχ : IsRadialCutoff χ) {M Kmax Lr CS C La : ℝ}
    (hM0 : 0 ≤ M) (hdχ : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2χ : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0) (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kmax)
    (hLr : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lr * ‖y' - y‖) (hLr0 : 0 ≤ Lr)
    (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hLa0 : 0 ≤ La) (hb : 0 < b) (hlam : 0 < lam)
    (ha0 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z) (ha1 : ∀ u ∈ Icc u₀ t, ∀ z, a u z ≤ 1)
    (haL : ∀ u ∈ Icc u₀ t, ∀ z z', |a u z' - a u z| ≤ La * ‖z' - z‖)
    (hS : ∀ u ∈ Icc u₀ t, ∀ z, ‖ψ (a u z / b) • velScore (f u) z‖ ≤ CS * (a u z + b)⁻¹)
    (hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a u z' / b) • velScore (f u) z' - ψ (a u z / b) • velScore (f u) z‖ ≤
        C * (a u z + b)⁻¹ ^ 2 * ‖z' - z‖)
    (hint : ∀ ζ, IntervalIntegrable (fun u => (1 - (t - u) / h) *
      pairG K χ ψ r b lam cutoff (f u) (a u) (P ζ u).1 (P ζ u).2) volume u₀ t)
    (ζ : Phase d × Phase d) :
    LocallyLipschitz fun vv => pairB K χ ψ f a r b lam h u₀ t cutoff P (withVel ζ vv) := by
  set Kc : ℝ := b⁻¹ * (4 * (CS + C) * Lr +
    (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * b⁻¹ +
    4 * CS * Kmax * M * ((1 + b) / lam)) with hKc
  have hK1 : 0 ≤ max (4 * M) 2 := le_max_of_le_right zero_le_two
  have hKm0 : 0 ≤ Kmax := (norm_nonneg _).trans (hKmax 0)
  have hKc0 : 0 ≤ Kc := by
    have : 0 ≤ (1 + b) / lam := div_nonneg (by linarith) hlam.le
    have : 0 ≤ b⁻¹ := (inv_pos.2 hb).le
    positivity
  intro vv₀
  refine ⟨Real.toNNReal Kc, ball vv₀ (b / 4), ball_mem_nhds _ (by positivity), ?_⟩
  intro vv₁ hv₁ vv₂ hv₂
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub]
  have hd : ‖vv₂ - vv₁‖ < b / 2 := by
    rw [mem_ball, dist_eq_norm] at hv₁ hv₂
    have := norm_sub_le (vv₂ - vv₀) (vv₁ - vv₀)
    rw [sub_sub_sub_cancel_right, norm_sub_rev vv₁ vv₀] at this
    rw [norm_sub_rev] at hv₁
    linarith
  set ζ₁ := withVel ζ vv₁
  have hv : (ζ₁.1.2, ζ₁.2.2) = vv₁ := rfl
  have key := intervalIntegral_sub_enorm_le (F := fun vv u => (1 - (t - u) / h) *
      pairG K χ ψ r b lam cutoff (f u) (a u) (P (withVel ζ₁ vv) u).1 (P (withVel ζ₁ vv) u).2)
    hut (fun vv => hint (withVel ζ₁ vv)) (x := vv₂) (x₀ := vv₁)
    (D := fun _ => ENNReal.ofReal Kc) fun u hu => by
      rw [show withVel ζ₁ vv₁ = ζ₁ from rfl, ← mul_sub, enorm_mul]
      have hc := pairG_path_diff_crude (cutoff := cutoff) (lam := lam) hP hF hKR hN hut hth
        hsmall hh1 hχ hM0 hdχ hMχ h2χ hKmax hLr hLr0 hCS hC hLa0 hb hlam (ha0 u hu) (ha1 u hu)
        (haL u hu) (hS u hu) (hSl u hu) ζ₁ vv₂ hu (by rw [hv]; linarith)
      rw [hv] at hc
      calc ‖1 - (t - u) / h‖ₑ * ‖_ - _‖ₑ ≤ 1 * ‖_ - _‖ₑ :=
            mul_le_mul' (window_weight_enorm_le hh hth hu) le_rfl
        _ = ENNReal.ofReal |_ - _| := by rw [one_mul, Real.enorm_eq_ofReal_abs]
        _ ≤ ENNReal.ofReal (‖vv₂ - vv₁‖ * Kc) := ENNReal.ofReal_le_ofReal hc
        _ = ‖vv₂ - vv₁‖ₑ * ENNReal.ofReal Kc := by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm]
  have ht1 : t - u₀ ≤ 1 := hth.trans hh1
  calc ‖pairB K χ ψ f a r b lam h u₀ t cutoff P (withVel ζ vv₁) -
        pairB K χ ψ f a r b lam h u₀ t cutoff P (withVel ζ vv₂)‖ₑ
      = ‖pairB K χ ψ f a r b lam h u₀ t cutoff P (withVel ζ vv₂) -
        pairB K χ ψ f a r b lam h u₀ t cutoff P (withVel ζ vv₁)‖ₑ := enorm_sub_rev _ _
    _ ≤ ‖vv₂ - vv₁‖ₑ * ∫⁻ u in Icc u₀ t, ENNReal.ofReal Kc := key
    _ = ‖vv₂ - vv₁‖ₑ * (ENNReal.ofReal Kc * ENNReal.ofReal (t - u₀)) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ ≤ ‖vv₂ - vv₁‖ₑ * (ENNReal.ofReal Kc * 1) := by
        gcongr; exact ENNReal.ofReal_le_one.2 ht1
    _ = (Real.toNNReal Kc : ℝ≥0∞) * ‖vv₁ - vv₂‖ₑ := by
        rw [mul_one, mul_comm, enorm_sub_rev vv₂ vv₁]; rfl

/-- The time integrand of `B_t` is interval integrable for every endpoint pair, once it has a
Borel version and a uniform bound. -/
theorem pairB_integrand_intervalIntegrable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t r b lam h Bd : ℝ}
    {L LR : ℝ≥0} {cutoff : Bool} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hh : 0 < h)
    (hth : t - u₀ ≤ h)
    (hBd : ∀ u ∈ Icc u₀ t, ∀ z₁ z₂, |pairG K χ ψ r b lam cutoff (f u) (a u) z₁ z₂| ≤ Bd)
    (G : ℝ × (Phase d × Phase d) → ℝ) (hG : Measurable G)
    (hGe : ∀ u ∈ Icc u₀ t, ∀ z₁ z₂, pairG K χ ψ r b lam cutoff (f u) (a u) z₁ z₂ = G (u, (z₁, z₂)))
    (ζ : Phase d × Phase d) :
    IntervalIntegrable (fun u => (1 - (t - u) / h) *
      pairG K χ ψ r b lam cutoff (f u) (a u) (P ζ u).1 (P ζ u).2) volume u₀ t := by
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hPt : Continuous fun u => P ζ (projIcc u₀ t hut u) :=
    hPc.comp_continuous (f := fun u : ℝ => (ζ, (projIcc u₀ t hut u : ℝ)))
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc))
      fun u => ⟨mem_univ _, (projIcc u₀ t hut u).2⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hut]
  have hm : Measurable fun u => (1 - (t - u) / h) *
      G (u, ((P ζ (projIcc u₀ t hut u)).1, (P ζ (projIcc u₀ t hut u)).2)) :=
    (measurable_const.sub ((measurable_const.sub measurable_id).div_const h)).mul
      (hG.comp (measurable_id.prodMk hPt.measurable))
  have hae : AEStronglyMeasurable (fun u => (1 - (t - u) / h) *
      pairG K χ ψ r b lam cutoff (f u) (a u) (P ζ u).1 (P ζ u).2) (volume.restrict (Ioc u₀ t)) := by
    refine hm.aestronglyMeasurable.congr ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
    have hu' : u ∈ Icc u₀ t := Ioc_subset_Icc_self hu
    simp only [projIcc_of_mem hut hu']
    rw [hGe u hu']
  haveI : IsFiniteMeasure (volume.restrict (Ioc u₀ t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.of_bound hae Bd ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
  have hw0 : 0 ≤ 1 - (t - u) / h := by
    rw [sub_nonneg, div_le_one hh]; linarith [hu.1]
  have hw1 : 1 - (t - u) / h ≤ 1 := by
    have : 0 ≤ (t - u) / h := div_nonneg (by linarith [hu.2]) hh.le
    linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0]
  calc (1 - (t - u) / h) * |pairG K χ ψ r b lam cutoff (f u) (a u) (P ζ u).1 (P ζ u).2|
      ≤ 1 * Bd := mul_le_mul hw1 (hBd u (Ioc_subset_Icc_self hu) _ _) (abs_nonneg _)
        zero_le_one
    _ = Bd := one_mul _

/-- `(x, vv) ↦ B_t((x₁,v₁),(x₂,v₂))` is jointly continuous. -/
theorem pairB_withVel_continuous {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {r b lam h u₀ t : ℝ} {cutoff : Bool}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hB : Continuous (pairB K χ ψ f a r b lam h u₀ t cutoff P)) :
    Continuous (Function.uncurry fun (x vv : Pos d × Pos d) =>
      pairB K χ ψ f a r b lam h u₀ t cutoff P ((x.1, vv.1), (x.2, vv.2))) :=
  hB.comp (by fun_prop)

end KineticRiesz.Impl.LaneC.LemPairAux
