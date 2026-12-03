import Mathlib
import TerminalFieldCoulomb.Frozen.CoulombField
import TerminalFieldCoulomb.Glassey.Classical.SupportIntegrals
import TerminalFieldCoulomb.Glassey.Classical.SolutionRegularity

/-!
# The good set: splitting the field ((4.37)–(4.39))

supporting estimate `g_good_bad_ugly` (partial). For a bounded, boundedly supported density slice `u` and a
measurable "good" set `S` of phase points whose velocities lie in two balls of radius `A'`, the
field of `ρ_u = ∫ u dv` splits as the field of `ρ̃ = ∫ 1_S u dv` plus that of `∫ 1_{Sᶜ} u dv`.
The first is bounded by (4.22) (consumed through the hypothesis `hFB`, which has exactly the
shape of `Analytic.field_bound_general` with its constant `C₀`), using `ρ̃ ≤ 2 M₀ |B_{A'}|` and
`‖ρ̃‖_{5/3} ≤ ‖ρ‖_{5/3}`; the second by the absolute kernel integral, written as a lower
integral over phase space.

Glassey applies the kernel bound (4.22) to `∫ ρ̃ |x-y|⁻²`; since the reviewed (4.22) bounds the
FIELD norm, we instead split the field linearly first (same strength, no extra input).
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function Real
open scoped ENNReal NNReal

theorem measurable_phase_left (y : Space) : Measurable fun w : Space => phase y w :=
  (phaseL.continuous.comp (continuous_const.prodMk continuous_id)).measurable

theorem measurable_phase_uncurry : Measurable fun p : Space × Space => phase p.1 p.2 :=
  (phaseL : (Space × Space) →L[ℝ] Phase).continuous.measurable

/-- A bounded measurable function vanishing outside a closed ball is integrable. -/
theorem integrable_of_bound_support {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) {B R : ℝ} (hB : ∀ x, |g x| ≤ B)
    (hs : ∀ x, g x ≠ 0 → ‖x‖ ≤ R) : Integrable g μ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine Integrable.mono' (g := (closedBall (0 : X) R).indicator fun _ => B) ?_ hg ?_
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall 0 R).measure_lt_top.ne)
  · refine Eventually.of_forall fun x => ?_
    by_cases h : g x = 0
    · rw [h, norm_zero]; exact indicator_nonneg (fun _ _ => hB0) _
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 (hs x h)), Real.norm_eq_abs]
      exact hB x

/-- The velocity integral of a measurable phase-space function is measurable. -/
theorem measurable_vintegral {g : Phase → ℝ} (hg : Measurable g) :
    Measurable fun y : Space => ∫ w, g (phase y w) :=
  (StronglyMeasurable.integral_prod_right'
    (f := fun p : Space × Space => g (phase p.1 p.2))
    (hg.comp measurable_phase_uncurry).stronglyMeasurable).measurable

/-- Velocity slices of bounded, boundedly supported functions are integrable. -/
theorem integrable_vslice {g : Phase → ℝ} (hg : Measurable g) {B Rs : ℝ}
    (hB : ∀ ζ, |g ζ| ≤ B) (hs : ∀ ζ, g ζ ≠ 0 → ‖ζ‖ ≤ Rs) (y : Space) :
    Integrable fun w => g (phase y w) :=
  integrable_of_bound_support (hg.comp (measurable_phase_left y)).aestronglyMeasurable
    (fun _ => hB _) (fun w hw => (norm_vel_le (phase y w)).trans (hs _ hw))

theorem vintegral_eq_zero_of_norm_gt {g : Phase → ℝ} {Rs : ℝ}
    (hs : ∀ ζ, g ζ ≠ 0 → ‖ζ‖ ≤ Rs) {y : Space} (hy : Rs < ‖y‖) :
    ∫ w, g (phase y w) = 0 := by
  have : (fun w => g (phase y w)) = fun _ => 0 := by
    funext w
    by_contra h
    have := (norm_pos_le (phase y w)).trans (hs _ h)
    simp only [pos_phase] at this
    linarith
  rw [this, integral_zero]

/-- **Good-set splitting of the field** ((4.37)–(4.39) with the field split linearly). -/
theorem split_bound {C₀ : ℝ}
    (hFB : ∀ (ρ : Space → ℝ) (A B : ℝ), Measurable ρ → (∀ y, |ρ y| ≤ A) →
      Integrable (fun y => |ρ y| ^ (5 / 3 : ℝ)) → (∫ y, |ρ y| ^ (5 / 3 : ℝ)) ≤ B →
      ∀ x, ‖(1 / (4 * Real.pi)) • ∫ y, ρ y • coulombForce (x - y)‖ ≤
        C₀ * A ^ (4 / 9 : ℝ) * B ^ (1 / 3 : ℝ))
    {u : Phase → ℝ} (hu : Measurable u) {M₀ Rs Ek A' : ℝ} (hu0 : ∀ ζ, 0 ≤ u ζ)
    (huM : ∀ ζ, u ζ ≤ M₀) (hus : ∀ ζ, u ζ ≠ 0 → ‖ζ‖ ≤ Rs)
    (hEk : ∫ y, |∫ w, u (phase y w)| ^ (5 / 3 : ℝ) ≤ Ek)
    {S : Set Phase} (hS : MeasurableSet S) {ŵ : Space}
    (hSv : ∀ ζ ∈ S, u ζ ≠ 0 → ‖ζ.vel‖ ≤ A' ∨ ‖ζ.vel - ŵ‖ ≤ A') (x : Space) :
    ENNReal.ofReal ‖(1 / (4 * Real.pi)) • ∫ y, (∫ w, u (phase y w)) • coulombForce (x - y)‖ ≤
      ENNReal.ofReal (C₀ * (2 * M₀ * cBallVol A') ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ)) +
      ENNReal.ofReal (1 / (4 * Real.pi)) *
        ∫⁻ ζ, ENNReal.ofReal (Sᶜ.indicator u ζ) * ENNReal.ofReal (invSq (x - ζ.pos)) := by
  have hM₀ : 0 ≤ M₀ := (hu0 0).trans (huM 0)
  set uS := S.indicator u with huSdef
  set uN := Sᶜ.indicator u with huNdef
  have huS : Measurable uS := hu.indicator hS
  have huN : Measurable uN := hu.indicator hS.compl
  have habs : ∀ ζ, |u ζ| ≤ M₀ := fun ζ => by rw [abs_of_nonneg (hu0 ζ)]; exact huM ζ
  have habsS : ∀ ζ, |uS ζ| ≤ M₀ := fun ζ => by
    simp only [huSdef, indicator]; split_ifs
    · exact habs ζ
    · simpa using hM₀
  have habsN : ∀ ζ, |uN ζ| ≤ M₀ := fun ζ => by
    simp only [huNdef, indicator]; split_ifs
    · exact habs ζ
    · simpa using hM₀
  have hsS : ∀ ζ, uS ζ ≠ 0 → ‖ζ‖ ≤ Rs := fun ζ h => hus ζ (fun h' => h (by simp [huSdef, h']))
  have hsN : ∀ ζ, uN ζ ≠ 0 → ‖ζ‖ ≤ Rs := fun ζ h => hus ζ (fun h' => h (by simp [huNdef, h']))
  have hS0 : ∀ ζ, 0 ≤ uS ζ := fun ζ => indicator_nonneg (fun ζ _ => hu0 ζ) ζ
  have hN0 : ∀ ζ, 0 ≤ uN ζ := fun ζ => indicator_nonneg (fun ζ _ => hu0 ζ) ζ
  set ρ : Space → ℝ := fun y => ∫ w, u (phase y w) with hρdef
  set ρS : Space → ℝ := fun y => ∫ w, uS (phase y w) with hρSdef
  set ρN : Space → ℝ := fun y => ∫ w, uN (phase y w) with hρNdef
  have hiu := integrable_vslice hu habs hus
  have hiS := integrable_vslice huS habsS hsS
  have hiN := integrable_vslice huN habsN hsN
  have hsum : ∀ y, ρ y = ρS y + ρN y := fun y => by
    simp only [hρdef, hρSdef, hρNdef]
    rw [← integral_add (hiS y) (hiN y)]
    congr 1; funext w
    simp only [huSdef, huNdef, indicator_self_add_compl_apply]
  have hρm : Measurable ρ := measurable_vintegral hu
  have hρSm : Measurable ρS := measurable_vintegral huS
  have hρNm : Measurable ρN := measurable_vintegral huN
  have hρS0 : ∀ y, 0 ≤ ρS y := fun y => integral_nonneg fun _ => hS0 _
  have hρN0 : ∀ y, 0 ≤ ρN y := fun y => integral_nonneg fun _ => hN0 _
  have hρSle : ∀ y, ρS y ≤ ρ y := fun y => by
    rw [hsum y]; linarith [hρN0 y]
  -- sup bounds
  have hρb : ∀ y, |ρ y| ≤ M₀ * cBallVol Rs := fun y =>
    abs_integral_le_of_support (fun w => habs _)
      (fun w hw => (norm_vel_le (phase y w)).trans (hus _ hw))
  have hρNb : ∀ y, |ρN y| ≤ M₀ * cBallVol Rs := fun y =>
    abs_integral_le_of_support (fun w => habsN _)
      (fun w hw => (norm_vel_le (phase y w)).trans (hsN _ hw))
  have hρSA : ∀ y, |ρS y| ≤ 2 * M₀ * cBallVol A' := by
    intro y
    rw [abs_of_nonneg (hρS0 y)]
    set hb : Space → ℝ := fun w => (closedBall (0 : Space) A').indicator (fun _ => M₀) w +
      (closedBall ŵ A').indicator (fun _ => M₀) w with hhb
    have hfin : ∀ c : Space, volume (closedBall c A') ≠ ∞ := fun c => measure_closedBall_lt_top.ne
    have hib : Integrable hb :=
      ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (hfin 0))).add
        ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (hfin ŵ)))
    have hpt : ∀ w, uS (phase y w) ≤ hb w := by
      intro w
      have h1 : 0 ≤ (closedBall (0 : Space) A').indicator (fun _ => M₀) w :=
        indicator_nonneg (fun _ _ => hM₀) w
      have h2 : 0 ≤ (closedBall ŵ A').indicator (fun _ => M₀) w :=
        indicator_nonneg (fun _ _ => hM₀) w
      simp only [huSdef, hhb]
      by_cases hmem : phase y w ∈ S
      · rw [indicator_of_mem hmem]
        by_cases h0 : u (phase y w) = 0
        · rw [h0]; linarith
        · rcases hSv _ hmem h0 with h | h
          · rw [indicator_of_mem (mem_closedBall_zero_iff.2 (by simpa using h))]
            linarith [huM (phase y w)]
          · rw [indicator_of_mem (show w ∈ closedBall ŵ A' by
              rw [mem_closedBall, dist_eq_norm]; simpa using h)]
            linarith [huM (phase y w)]
      · rw [indicator_of_notMem hmem]; linarith
    calc ρS y ≤ ∫ w, hb w := integral_mono (hiS y) hib hpt
      _ = 2 * M₀ * cBallVol A' := by
        rw [hhb, integral_add ((integrable_indicator_iff measurableSet_closedBall).2
            (integrableOn_const (hfin 0)))
          ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (hfin ŵ))),
          integral_indicator_const _ measurableSet_closedBall,
          integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, smul_eq_mul,
          measureReal_def, measureReal_def, Measure.addHaar_closedBall_center volume ŵ A']
        simp only [cBallVol, measureReal_def]
        ring
  -- supports
  have hsupp : ∀ (g : Phase → ℝ), (∀ ζ, g ζ ≠ 0 → ‖ζ‖ ≤ Rs) → ∀ y,
      (∫ w, g (phase y w)) ≠ 0 → ‖y‖ ≤ Rs := fun g hg y hy => by
    by_contra h
    exact hy (vintegral_eq_zero_of_norm_gt hg (lt_of_not_ge h))
  -- `L^{5/3}` comparison
  have hpow : ∀ (g : Space → ℝ), Measurable g → ∀ B, (∀ y, |g y| ≤ B) →
      (∀ y, g y ≠ 0 → ‖y‖ ≤ Rs) → Integrable fun y => |g y| ^ (5 / 3 : ℝ) := by
    intro g hg B hB hs
    refine integrable_of_bound_support (hg.abs.pow_const _).aestronglyMeasurable
      (B := B ^ (5 / 3 : ℝ)) (R := Rs) (fun y => ?_) (fun y hy => ?_)
    · rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hB y) (by norm_num)
    · refine hs y fun h => hy ?_
      rw [h, abs_zero, Real.zero_rpow (by norm_num)]
  have hipS := hpow ρS hρSm _ hρSA (hsupp uS hsS)
  have hip := hpow ρ hρm _ hρb (hsupp u hus)
  have hEkS : ∫ y, |ρS y| ^ (5 / 3 : ℝ) ≤ Ek := by
    refine le_trans (integral_mono hipS hip fun y => ?_) hEk
    rw [abs_of_nonneg (hρS0 y), abs_of_nonneg ((hρS0 y).trans (hρSle y))]
    exact Real.rpow_le_rpow (hρS0 y) (hρSle y) (by norm_num)
  have hgood := hFB ρS _ _ hρSm hρSA hipS hEkS x
  -- linear splitting of the field
  have hFS := field_bound hρSm.aestronglyMeasurable (M := 2 * M₀ * cBallVol A') (R := Rs + 1)
    hρSA (fun y hy => lt_of_le_of_lt (hsupp uS hsS y hy) (by linarith)) x
  have hFN := field_bound hρNm.aestronglyMeasurable (M := M₀ * cBallVol Rs) (R := Rs + 1)
    hρNb (fun y hy => lt_of_le_of_lt (hsupp uN hsN y hy) (by linarith)) x
  have hsplit : ∫ y, ρ y • coulombForce (x - y) =
      (∫ y, ρS y • coulombForce (x - y)) + ∫ y, ρN y • coulombForce (x - y) := by
    rw [← integral_add hFS.1 hFN.1]
    congr 1; funext y
    rw [hsum y, add_smul]
  -- the bad + ugly remainder as an absolute kernel integral
  have hNnorm : ‖∫ y, ρN y • coulombForce (x - y)‖ ≤ ∫ y, ρN y * invSq (x - y) := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext y
    rw [norm_smul, norm_coulombForce, Real.norm_eq_abs, abs_of_nonneg (hρN0 y)]
  have hmeasI : AEStronglyMeasurable (fun y => ρN y * invSq (x - y)) volume :=
    (hρNm.mul (measurable_invSq.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hlint : ENNReal.ofReal (∫ y, ρN y * invSq (x - y)) ≤
      ∫⁻ ζ, ENNReal.ofReal (uN ζ) * ENNReal.ofReal (invSq (x - ζ.pos)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y =>
      mul_nonneg (hρN0 y) (invSq_nonneg _)) hmeasI]
    refine ENNReal.ofReal_toReal_le.trans (le_of_eq ?_)
    rw [lintegral_phase (by
      exact (ENNReal.measurable_ofReal.comp huN).mul (ENNReal.measurable_ofReal.comp
        (measurable_invSq.comp (measurable_const.sub (posL.continuous.measurable)))))]
    congr 1; funext y
    rw [ENNReal.ofReal_mul (hρN0 y), hρNdef]
    dsimp only
    rw [ofReal_integral_eq_lintegral_ofReal (hiN y) (Eventually.of_forall fun w => hN0 _),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    rfl
  -- assemble
  have hc0 : (0 : ℝ) ≤ 1 / (4 * Real.pi) := by positivity
  calc ENNReal.ofReal ‖(1 / (4 * Real.pi)) • ∫ y, (∫ w, u (phase y w)) • coulombForce (x - y)‖
      = ENNReal.ofReal ‖(1 / (4 * Real.pi)) • (∫ y, ρS y • coulombForce (x - y)) +
          (1 / (4 * Real.pi)) • ∫ y, ρN y • coulombForce (x - y)‖ := by
        rw [← smul_add, ← hsplit]
    _ ≤ ENNReal.ofReal (‖(1 / (4 * Real.pi)) • (∫ y, ρS y • coulombForce (x - y))‖ +
          (1 / (4 * Real.pi)) * ∫ y, ρN y * invSq (x - y)) := by
        refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add_right ?_ _))
        rw [norm_smul, Real.norm_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left hNnorm hc0
    _ ≤ ENNReal.ofReal (C₀ * (2 * M₀ * cBallVol A') ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ)) +
          ENNReal.ofReal (1 / (4 * Real.pi)) * ENNReal.ofReal (∫ y, ρN y * invSq (x - y)) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hc0 (integral_nonneg fun y =>
          mul_nonneg (hρN0 y) (invSq_nonneg _))), ENNReal.ofReal_mul hc0]
        gcongr
    _ ≤ _ := by gcongr
