module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertScale

/-!
# prop:gradient G2 (d), part 1: phase-space hits (source l.2443-2445, "the velocity volume `C δ_L^d` at time `w`")

`phase_hit`: `∫ ω_t² 1{|X_u(p) − c| ≤ ρ} 1{|V_u(p) − c'| ≤ η} ≤ C ρ^d η^d`, uniformly in `u, t ∈ [0,T]`, `c, c'`, `ρ, η ≥ 0`.
Proof as `single_hit`: weight transport `ω_t ≤ C_w ω_u ∘ Z_{u,t}`, the flow's Jacobian bound, and the product volume
`lintegral_posvel_shearWeight_le`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

theorem enn_mul_sq_le {a b c : ℝ≥0∞} (h : b ≤ c) : a * b ^ 2 ≤ c * (a * b) := by
  rw [sq, ← mul_assoc, mul_comm c]
  exact mul_le_mul' le_rfl h

/-- Abstract occupation square bound: `g ≤ 1`, `|S| ≤ H`, per-time weighted bound `B`. -/
theorem occ_sq_generic {W : Phase d → ℝ≥0∞} (hW : Measurable W) {g : Phase d → ℝ → ℝ≥0∞}
    (hgm : Measurable (Function.uncurry g)) (hg1 : ∀ p u, g p u ≤ 1) {S : Set ℝ} {H : ℝ} (hvol : volume S ≤ ENNReal.ofReal H) {B : ℝ≥0∞}
    (hB : ∀ u ∈ S, ∫⁻ p, W p * g p u ≤ B) :
    ∫⁻ p, W p * (∫⁻ u in S, g p u) ^ 2 ≤ ENNReal.ofReal H * (B * ENNReal.ofReal H) := by
  have hocc1 : ∀ p, ∫⁻ u in S, g p u ≤ ENNReal.ofReal H := fun p =>
    (lintegral_mono fun u => hg1 p u).trans (by rw [lintegral_one, Measure.restrict_apply_univ]; exact hvol)
  calc ∫⁻ p, W p * (∫⁻ u in S, g p u) ^ 2
      ≤ ∫⁻ p, ENNReal.ofReal H * (W p * ∫⁻ u in S, g p u) :=
        lintegral_mono fun p => enn_mul_sq_le (hocc1 p)
    _ = ENNReal.ofReal H * ∫⁻ p, ∫⁻ u in S, W p * g p u := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun p => ?_
        exact (lintegral_const_mul (f := g p) _ (hgm.comp measurable_prodMk_left)).symm
    _ = ENNReal.ofReal H * ∫⁻ u in S, ∫⁻ p, W p * g p u := by
        rw [lintegral_lintegral_swap ((hW.comp measurable_fst).mul hgm).aemeasurable]
    _ ≤ ENNReal.ofReal H * ∫⁻ _ in S, B :=
        mul_le_mul' le_rfl (setLIntegral_mono measurable_const hB)
    _ ≤ ENNReal.ofReal H * (B * ENNReal.ofReal H) := by
        rw [setLIntegral_const]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hvol)

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem lintegral_ball_indicator (c : Pos d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ x : Pos d, (closedBall c ρ).indicator (1 : Pos d → ℝ≥0∞) x =
      ENNReal.ofReal (ρ ^ d) * ENNReal.ofReal (volume (closedBall (0 : Pos d) 1)).toReal := by
  rw [lintegral_indicator_one measurableSet_closedBall,
    Measure.addHaar_closedBall' (volume : Measure (Pos d)) c hρ, finrank_euclideanSpace_fin,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- Phase-space single hit along the unshifted characteristic, weight `ω_t²`. -/
theorem phase_hit (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ (c c' : Pos d) (ρ η : ℝ),
      0 ≤ ρ → 0 ≤ η →
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          ((closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) *
            (closedBall c' η).indicator 1 ((flowAt Zf u t p).2)) ≤
        ENNReal.ofReal (C * (ρ ^ d * η ^ d)) := by
  obtain ⟨Cw, hCw, hCwle⟩ := shearWeight_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Kc, hKc, hKcle⟩ := lintegral_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Bw, hBw, hpv⟩ := lintegral_posvel_shearWeight_le hw
  set V : ℝ := (volume (closedBall (0 : Pos d) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨Cw * (Kc.toReal * (Bw.toReal * (V * V))) + 1, by positivity,
    fun u hu t ht c c' ρ η hρ hη => ?_⟩
  have hI1 : Measurable ((closedBall c ρ).indicator (1 : Pos d → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_closedBall
  have hI2 : Measurable ((closedBall c' η).indicator (1 : Pos d → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_closedBall
  set G : Phase d → ℝ≥0∞ := fun z =>
    (closedBall c ρ).indicator (1 : Pos d → ℝ≥0∞) z.1 * (closedBall c' η).indicator 1 z.2 *
      ENNReal.ofReal (shearWeight w u z) with hG
  have hGm : Measurable G :=
    ((hI1.comp measurable_fst).mul (hI2.comp measurable_snd)).mul (measurable_shearWeight hw u)
  have hP : 0 ≤ ρ ^ d * η ^ d := mul_nonneg (pow_nonneg hρ d) (pow_nonneg hη d)
  calc ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          ((closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) *
            (closedBall c' η).indicator 1 ((flowAt Zf u t p).2))
      ≤ ∫⁻ p, ENNReal.ofReal Cw * G (flowAt Zf u t p) := lintegral_mono fun p => by
        simp only [hG]
        calc ENNReal.ofReal (shearWeight w t p) *
              ((closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) *
                (closedBall c' η).indicator 1 ((flowAt Zf u t p).2))
            ≤ ENNReal.ofReal (Cw * shearWeight w u (flowAt Zf u t p)) *
                ((closedBall c ρ).indicator 1 ((flowAt Zf u t p).1) *
                  (closedBall c' η).indicator 1 ((flowAt Zf u t p).2)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (hCwle u hu t ht p)) le_rfl
          _ = _ := by rw [ENNReal.ofReal_mul hCw.le]; ring
    _ = ENNReal.ofReal Cw * ∫⁻ p, G (flowAt Zf u t p) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Cw * (Kc * ∫⁻ z, G z) := mul_le_mul' le_rfl (hKcle u hu t ht G hGm)
    _ ≤ ENNReal.ofReal Cw * (Kc * (Bw * ((ENNReal.ofReal (ρ ^ d) * ENNReal.ofReal V) *
          (ENNReal.ofReal (η ^ d) * ENNReal.ofReal V)))) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        rw [← lintegral_ball_indicator c hρ, ← lintegral_ball_indicator c' hη]
        exact hpv u _ _ hI1 hI2
    _ = ENNReal.ofReal (Cw * (Kc.toReal * (Bw.toReal * (V * V))) * (ρ ^ d * η ^ d)) := by
        rw [← ENNReal.ofReal_toReal hKc, ← ENNReal.ofReal_toReal hBw, ← ENNReal.ofReal_mul (pow_nonneg hρ d),
          ← ENNReal.ofReal_mul (pow_nonneg hη d), ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hρ d) hV0),
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul hCw.le]
        congr 1
        simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring
    _ ≤ ENNReal.ofReal ((Cw * (Kc.toReal * (Bw.toReal * (V * V))) + 1) * (ρ ^ d * η ^ d)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hP)

theorem measurable_hitIndV (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    (t : ℝ) {c : ℝ → Pos d} (hc : Measurable c) (ρ : ℝ) :
    Measurable (Function.uncurry fun (p : Phase d) (u : ℝ) =>
      (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).2)) := by
  have hX : Continuous fun q : Phase d × ℝ => (flowAt Zf q.2 t q.1).2 :=
    (hfc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).snd
  have heq : (Function.uncurry fun (p : Phase d) (u : ℝ) =>
      (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).2)) =
      {q : Phase d × ℝ | dist (flowAt Zf q.2 t q.1).2 (c q.2) ≤ ρ}.indicator 1 := by
    funext q
    by_cases h : dist (flowAt Zf q.2 t q.1).2 (c q.2) ≤ ρ
    · simp [Function.uncurry, Set.indicator, mem_closedBall, h]
    · simp [Function.uncurry, Set.indicator, mem_closedBall, h]
  rw [heq]
  exact measurable_one.indicator
    (measurableSet_le (hX.measurable.dist (hc.comp measurable_snd)) measurable_const)

theorem ind_mul_ind_le_one {X : Type*} (A B : Set X) (a b : X) :
    A.indicator (1 : X → ℝ≥0∞) a * B.indicator (1 : X → ℝ≥0∞) b ≤ 1 := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;> simp [ha, hb]

/-- Band occupation: `∫ ω_t² (∫_{t₀}^t 1{|X_u p − c_u| ≤ ρ} 1{|V_u p − c'_u| ≤ η} du)² ≤ C H² ρ^d η^d`. -/
theorem band_occ_sq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ H : ℝ, 0 < H →
      ∀ c c' : ℝ → Pos d, Measurable c → Measurable c' → ∀ ρ η : ℝ, 0 ≤ ρ → 0 ≤ η →
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) *
          (∫⁻ u in Ioc (max (t - H) 0) t,
            (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).1) *
              (closedBall (c' u) η).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).2)) ^ 2 ≤
        ENNReal.ofReal (C * (H ^ 2 * (ρ ^ d * η ^ d))) := by
  obtain ⟨C, hC, hph⟩ := phase_hit hd hK2 hs hKb hr hw hsol hZ
  have hfc := (LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1
  refine ⟨C, hC, fun t ht H hH c c' hc hc' ρ η hρ hη => ?_⟩
  have hvol : volume (Ioc (max (t - H) 0) t) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by have := le_max_left (t - H) 0; linarith)
  have hgen := occ_sq_generic (measurable_shearWeight hw t)
    (g := fun p u => (closedBall (c u) ρ).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).1) *
      (closedBall (c' u) η).indicator (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t p).2))
    ((measurable_hitInd hfc t hc ρ).mul (measurable_hitIndV hfc t hc' η))
    (fun p u => ind_mul_ind_le_one _ _ _ _) hvol
    (B := ENNReal.ofReal (C * (ρ ^ d * η ^ d)))
    (fun u hu => hph u ⟨le_trans (le_max_right _ _) hu.1.le, hu.2.trans ht.2⟩ t ht (c u) (c' u) ρ η hρ hη)
  refine hgen.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hH.le]
  congr 1
  ring

end Flow

end KineticRiesz.Impl.LaneC.PropGradientAux
