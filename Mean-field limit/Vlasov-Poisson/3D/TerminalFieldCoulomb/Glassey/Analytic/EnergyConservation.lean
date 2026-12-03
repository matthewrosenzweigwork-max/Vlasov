import Mathlib
import TerminalFieldCoulomb.Glassey.Analytic.EnergyBounds
import TerminalFieldCoulomb.Glassey.Analytic.PhaseIBP
import TerminalFieldCoulomb.Glassey.Analytic.WeakFormTime
import TerminalFieldCoulomb.Glassey.Analytic.DensityC1
import TerminalFieldCoulomb.Glassey.Analytic.PotentialDecay
import TerminalFieldCoulomb.Glassey.Analytic.NewtonPairing
import TerminalFieldCoulomb.Glassey.Analytic.EnergyFiniteHorizon

/-!
# Energy conservation `∬ |v|² f + ∫ |E|² = const` on `[0,T]` (supporting estimate `g_energy`, (4.10)–(4.15))

Proof of Glassey's formal computation (4.11)–(4.15) *without* differentiating the energy:
for `0 ≤ s ≤ t ≤ T` the time-integrated weak form (`integrated_weak_form`) with the test functions
`|v|²` and `Φ_t + Φ_s` (`Φ_τ = potOf ρ_τ`, `∇Φ_τ = -K*ρ_τ`) together with Newton's identity
(`newton_pairing`: `∫|K*ρ|² = 4π ∫ ρ Φ_ρ`, and symmetry `∫ρ_tΦ_s = ∫ρ_sΦ_t`) gives
`𝓔(t) - 𝓔(s) = c ∫ₛᵗ ∫ F_τ ⟨v, 2E_τ' - E_t' - E_s'⟩ dτ`, which is `O((t-s)²)` since `τ ↦ K*ρ_τ`
is Lipschitz in sup norm; hence `𝓔` is constant.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

local instance : ContinuousSMul ℝ Phase := IsBoundedSMul.continuousSMul

section Setup

variable {F : ℝ → Phase → ℝ} {T R : ℝ}

theorem rho_props (h : IsC1Bounded F T R) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (spatialDensity F t) ∧ HasCompactSupport (spatialDensity F t) ∧
      Continuous (fieldOf (spatialDensity F t)) :=
  ⟨contDiff_spatialDensity h ht, hasCompactSupport_spatialDensity h ht, continuous_field h hT ht⟩

theorem coulombField_eq_fieldOf (F : ℝ → Phase → ℝ) (t : ℝ) :
    coulombField F t = fieldOf (spatialDensity F t) := rfl

/-- `fieldEnergy` in terms of the Coulomb interaction energy, with integrability. -/
theorem fieldEnergy_eq (h : IsC1Bounded F T R) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x : Space => ‖(1 / (4 * Real.pi)) • coulombField F t x‖ ^ 2) ∧
      fieldEnergy F t =
        (1 / (4 * Real.pi)) * ∫ y, spatialDensity F t y * potOf (spatialDensity F t) y := by
  obtain ⟨h1, h2, h3⟩ := rho_props h hT ht
  have hint := integrable_field_pair h1.continuous h2 h1.continuous h2 h3 h3
  have e : ∀ x, ‖(1 / (4 * Real.pi)) • coulombField F t x‖ ^ 2 =
      (1 / (4 * Real.pi)) ^ 2 * ⟪fieldOf (spatialDensity F t) x, fieldOf (spatialDensity F t) x⟫ := by
    intro x
    rw [norm_smul, mul_pow, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; rfl
  refine ⟨?_, ?_⟩
  · simp_rw [e]; exact hint.const_mul _
  · unfold fieldEnergy
    simp_rw [e]
    rw [integral_const_mul, newton_pairing h1.continuous h2 h1 h2 h3 h3]
    have : (4 * Real.pi) ≠ 0 := by positivity
    field_simp

end Setup

/-- Velocity as a continuous linear map. -/
noncomputable def velL : Phase →L[ℝ] Space :=
  (ContinuousLinearMap.snd ℝ Space Space).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space : Phase →L[ℝ] Space × Space)

/-- Position as a continuous linear map. -/
noncomputable def posL : Phase →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ Space Space).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space : Phase →L[ℝ] Space × Space)

theorem velL_apply (z : Phase) : velL z = Phase.vel z := rfl

theorem posL_apply (z : Phase) : posL z = Phase.pos z := rfl

section Diff

variable {F : ℝ → Phase → ℝ} {T R : ℝ}

theorem contDiff_potOf {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hcs : HasCompactSupport ρ)
    (hG : Continuous (fieldOf ρ)) : ContDiff ℝ 1 (potOf ρ) := by
  have hdu := hasFDerivAt_potOf hρ hcs
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hdu x).differentiableAt, ?_⟩
  have : fderiv ℝ (potOf ρ) = fun x => -(innerSL ℝ (fieldOf ρ x)) := funext fun x => (hdu x).fderiv
  rw [this]
  exact ((innerSL ℝ).continuous.comp hG).neg

theorem integral_pos_mul (h : IsC1Bounded F T R) {Φ : Space → ℝ} (hΦ : Continuous Φ) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∫ z : Phase, Φ (Phase.pos z) * (F t z - F s z) =
      ∫ x : Space, Φ x * (spatialDensity F t x - spatialDensity F s x) := by
  have hc : HasCompactSupport (fun z => F t z - F s z) :=
    (hasCompactSupport_slice h ht).sub (hasCompactSupport_slice h hs)
  have hcont : Continuous (fun z : Phase => Φ (Phase.pos z) * (F t z - F s z)) :=
    (hΦ.comp continuous_pos).mul ((continuous_slice h ht).sub (continuous_slice h hs))
  obtain ⟨-, -, e⟩ := integral_phase_eq hcont hc.mul_left
  rw [e]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only [pos_phase]
  rw [integral_const_mul, integral_sub (integrable_slice h ht x) (integrable_slice h hs x)]
  rfl

/-- Potential-energy symmetry and the bilinear identity:
`∫ (Φ_t + Φ_s)(ρ_t - ρ_s) = P(t) - P(s)`, `P(τ) = ∫ ρ_τ Φ_τ`. -/
theorem pot_energy_diff (h : IsC1Bounded F T R) (hT : 0 ≤ T) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) :
    ∫ y, (potOf (spatialDensity F t) y + potOf (spatialDensity F s) y) *
        (spatialDensity F t y - spatialDensity F s y) =
      (∫ y, spatialDensity F t y * potOf (spatialDensity F t) y) -
        ∫ y, spatialDensity F s y * potOf (spatialDensity F s) y := by
  obtain ⟨a1, a2, a3⟩ := rho_props h hT ht
  obtain ⟨b1, b2, b3⟩ := rho_props h hT hs
  have hΦt := contDiff_potOf a1 a2 a3
  have hΦs := contDiff_potOf b1 b2 b3
  have sym : ∫ y, spatialDensity F t y * potOf (spatialDensity F s) y =
      ∫ y, spatialDensity F s y * potOf (spatialDensity F t) y := by
    have e1 := newton_pairing a1.continuous a2 b1 b2 a3 b3
    have e2 := newton_pairing b1.continuous b2 a1 a2 b3 a3
    simp_rw [real_inner_comm (fieldOf (spatialDensity F t) _)] at e1
    have : (4 * Real.pi) * ∫ y, spatialDensity F t y * potOf (spatialDensity F s) y =
        (4 * Real.pi) * ∫ y, spatialDensity F s y * potOf (spatialDensity F t) y := by
      rw [← e1, ← e2]
    exact mul_left_cancel₀ (by positivity) this
  have hi : ∀ {ρ : Space → ℝ} {Φ : Space → ℝ}, Continuous ρ → HasCompactSupport ρ → Continuous Φ →
      Integrable (fun y => ρ y * Φ y) := fun hρ hc hΦ =>
    (hρ.mul hΦ).integrable_of_hasCompactSupport hc.mul_right
  have i1 := hi a1.continuous a2 hΦt.continuous
  have i2 := hi a1.continuous a2 hΦs.continuous
  have i3 := hi b1.continuous b2 hΦt.continuous
  have i4 := hi b1.continuous b2 hΦs.continuous
  have : ∀ y, (potOf (spatialDensity F t) y + potOf (spatialDensity F s) y) *
        (spatialDensity F t y - spatialDensity F s y) =
      (spatialDensity F t y * potOf (spatialDensity F t) y -
        spatialDensity F s y * potOf (spatialDensity F t) y) +
      (spatialDensity F t y * potOf (spatialDensity F s) y -
        spatialDensity F s y * potOf (spatialDensity F s) y) := fun y => by ring
  simp_rw [this]
  have j1 : Integrable (fun y => spatialDensity F t y * potOf (spatialDensity F t) y -
      spatialDensity F s y * potOf (spatialDensity F t) y) := i1.sub i3
  have j2 : Integrable (fun y => spatialDensity F t y * potOf (spatialDensity F s) y -
      spatialDensity F s y * potOf (spatialDensity F s) y) := i2.sub i4
  rw [integral_add j1 j2, integral_sub i1 i3, integral_sub i2 i4]
  linarith

/-- **Time-integrated energy identity** (Glassey (4.11), (4.14) in integrated, rigorous form):
for `0 ≤ s ≤ t ≤ T`, with `c = 1/(4π)`, `P(τ) = ∫ ρ_τ Φ_τ`,
`𝓚(t) - 𝓚(s) + c (P(t) - P(s)) = ∫ₛᵗ ∫ ⟨v, 2c E_τ - c (E_t + E_s)⟩ F_τ dz dτ`
(`E = K*ρ`). -/
theorem total_diff (h : IsC1Bounded F T R) (hT : 0 ≤ T)
    (hpde : VlasovEqOn (1 / (4 * Real.pi)) F T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    kinEnergy F t - kinEnergy F s + (1 / (4 * Real.pi)) *
        ((∫ y, spatialDensity F t y * potOf (spatialDensity F t) y) -
          ∫ y, spatialDensity F s y * potOf (spatialDensity F s) y) =
      ∫ τ in s..t, ∫ z : Phase, ⟪Phase.vel z, (2 * (1 / (4 * Real.pi))) • coulombField F τ (Phase.pos z) -
        (1 / (4 * Real.pi)) • (coulombField F t (Phase.pos z) + coulombField F s (Phase.pos z))⟫ *
          F τ z := by
  set c : ℝ := 1 / (4 * Real.pi) with hc
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans htT⟩
  have htT' : t ∈ Icc 0 T := ⟨hs.trans hst, htT⟩
  obtain ⟨a1, a2, a3⟩ := rho_props h hT htT'
  obtain ⟨b1, b2, b3⟩ := rho_props h hT hsT
  have hΦt := contDiff_potOf a1 a2 a3
  have hΦs := contDiff_potOf b1 b2 b3
  set ψ : Phase → ℝ := fun z => ‖velL z‖ ^ 2 +
    c * (potOf (spatialDensity F t) (posL z) + potOf (spatialDensity F s) (posL z)) with hψ
  have hψc : ContDiff ℝ 1 ψ :=
    ((contDiff_norm_sq ℝ).comp velL.contDiff).add
      (contDiff_const.mul ((hΦt.comp posL.contDiff).add (hΦs.comp posL.contDiff)))
  have hψd : ∀ z, HasFDerivAt ψ ((2 • innerSL ℝ (velL z)).comp velL +
      c • ((-(innerSL ℝ (fieldOf (spatialDensity F t) (posL z)))).comp posL +
        (-(innerSL ℝ (fieldOf (spatialDensity F s) (posL z)))).comp posL)) z := fun z =>
    ((hasStrictFDerivAt_norm_sq (velL z)).hasFDerivAt.comp z velL.hasFDerivAt).add
      ((((hasFDerivAt_potOf a1 a2 (posL z)).comp z posL.hasFDerivAt).add
        ((hasFDerivAt_potOf b1 b2 (posL z)).comp z posL.hasFDerivAt)).const_mul c)
  have hI := integrated_weak_form h hpde hψc.continuous hs hst htT
  -- left side
  have hcs : HasCompactSupport (fun z => F t z - F s z) :=
    (hasCompactSupport_slice h htT').sub (hasCompactSupport_slice h hsT)
  have hdiffc : Continuous (fun z => F t z - F s z) :=
    (continuous_slice h htT').sub (continuous_slice h hsT)
  have ia : Integrable (fun z : Phase => ‖velL z‖ ^ 2 * (F t z - F s z)) :=
    ((velL.continuous.norm.pow 2).mul hdiffc).integrable_of_hasCompactSupport hcs.mul_left
  have ib : Integrable (fun z : Phase => (potOf (spatialDensity F t) (Phase.pos z) +
      potOf (spatialDensity F s) (Phase.pos z)) * (F t z - F s z)) :=
    (((hΦt.continuous.comp continuous_pos).add (hΦs.continuous.comp continuous_pos)).mul
      hdiffc).integrable_of_hasCompactSupport hcs.mul_left
  have hk : ∫ z : Phase, ‖velL z‖ ^ 2 * (F t z - F s z) = kinEnergy F t - kinEnergy F s := by
    have i1 : ∀ r ∈ Icc 0 T, Integrable (fun z : Phase => ‖velL z‖ ^ 2 * F r z) := by
      intro r hr
      exact ((velL.continuous.norm.pow 2).mul (continuous_slice h hr)).integrable_of_hasCompactSupport
        (hasCompactSupport_slice h hr).mul_left
    have k : ∀ r, kinEnergy F r = ∫ z : Phase, ‖velL z‖ ^ 2 * F r z := fun r => rfl
    rw [k t, k s, ← integral_sub (i1 t htT') (i1 s hsT)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    ring
  have hp : ∫ z : Phase, (potOf (spatialDensity F t) (Phase.pos z) +
      potOf (spatialDensity F s) (Phase.pos z)) * (F t z - F s z) =
      (∫ y, spatialDensity F t y * potOf (spatialDensity F t) y) -
        ∫ y, spatialDensity F s y * potOf (spatialDensity F s) y :=
    (integral_pos_mul h (Φ := fun y => potOf (spatialDensity F t) y + potOf (spatialDensity F s) y)
      (hΦt.continuous.add hΦs.continuous) hsT htT').trans (pot_energy_diff h hT hsT htT')
  have lhs : ∫ z, ψ z * (F t z - F s z) = kinEnergy F t - kinEnergy F s + c *
      ((∫ y, spatialDensity F t y * potOf (spatialDensity F t) y) -
        ∫ y, spatialDensity F s y * potOf (spatialDensity F s) y) := by
    rw [← hk, ← hp, ← integral_const_mul, ← integral_add ia (ib.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    simp only [hψ, posL_apply]
    ring
  rw [← lhs, hI]
  refine intervalIntegral.integral_congr (fun τ hτ => ?_)
  rw [uIcc_of_le hst] at hτ
  have hτT : τ ∈ Icc 0 T := ⟨hs.trans hτ.1, hτ.2.trans htT⟩
  beta_reduce
  rw [weak_form h hT hpde hψc hτT]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  beta_reduce
  rw [(hψd z).fderiv]
  simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
    velL_apply, posL_apply, pos_phase, vel_phase, coulombField_eq_fieldOf, nsmul_eq_mul, smul_eq_mul]
  simp only [inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_comm (Phase.vel z)]
  push_cast
  ring

theorem abs_sub_le_time (h : IsC1Bounded F T R) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ z, |tderiv F t z| ≤ C) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : Phase) : |F a z - F b z| ≤ C * |a - b| := by
  have key : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → b ≤ a → |F a z - F b z| ≤ C * |a - b| := by
    intro a b ha hb hba
    rw [sub_eq_integral_tderiv h.contDiffOn hb.1 hba z]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a)
      (f := fun τ => tderiv F τ z) (C := C) (fun τ hτ => by
        rw [uIoc_of_le hba] at hτ
        exact hC τ ⟨hb.1.trans hτ.1.le, hτ.2.trans ha.2⟩ z)
    rw [Real.norm_eq_abs, abs_sub_comm a b] at *
    simpa [abs_sub_comm] using this
  rcases le_total b a with hba | hab
  · exact key ha hb hba
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key hb ha hab

/-- `τ ↦ K*ρ_τ` is Lipschitz in sup norm on `[0,T]`. -/
theorem field_lipschitz_time (h : IsC1Bounded F T R) (hT : 0 ≤ T)
    (hpde : VlasovEqOn (1 / (4 * Real.pi)) F T) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ∀ x,
      ‖coulombField F a x - coulombField F b x‖ ≤ Cg * |a - b| := by
  obtain ⟨C0, hC0⟩ := exists_tderiv_bound h hpde
  set C : ℝ := max C0 0 with hC
  have hCb : ∀ t ∈ Icc 0 T, ∀ z, |tderiv F t z| ≤ C := fun t ht z => (hC0 t ht z).trans (le_max_left _ _)
  set V : ℝ := (volume (closedBall (0 : Space) R)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(4 * Real.pi + V) * C * V, by positivity, fun a ha b hb x => ?_⟩
  obtain ⟨a1, a2, a3⟩ := rho_props h hT ha
  obtain ⟨b1, b2, b3⟩ := rho_props h hT hb
  set hh : Space → ℝ := fun y => spatialDensity F a y - spatialDensity F b y with hhh
  have hhint : Integrable hh := (integrable_of_cc a1.continuous a2).sub (integrable_of_cc b1.continuous b2)
  have hdiff : coulombField F a x - coulombField F b x = ∫ y, hh y • coulombForce (x - y) := by
    rw [coulombField_eq_fieldOf, coulombField_eq_fieldOf]
    unfold fieldOf
    rw [← integral_sub (integrable_field_integrand a1.continuous a2 x)
      (integrable_field_integrand b1.continuous b2 x)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only [hhh, sub_smul]
  set M : ℝ := C * V * |a - b| with hM
  have hM0 : 0 ≤ M := by positivity
  have hρd : ∀ y, |hh y| ≤ M := by
    intro y
    have hint : Integrable ((closedBall (0 : Space) R).indicator (fun _ => C * |a - b|)) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have := norm_integral_le_of_norm_le hint (μ := (volume : Measure Space))
      (f := fun v => F a (phase y v) - F b (phase y v))
      (Filter.Eventually.of_forall (fun v => by
        by_cases hv : v ∈ closedBall (0 : Space) R
        · rw [Set.indicator_of_mem hv, Real.norm_eq_abs]
          exact abs_sub_le_time h hCb ha hb _
        · rw [Set.indicator_of_notMem hv]
          have e1 : F a (phase y v) = 0 := by
            by_contra hne; exact hv (by simpa using (h.support a ha y v hne).2)
          have e2 : F b (phase y v) = 0 := by
            by_contra hne; exact hv (by simpa using (h.support b hb y v hne).2)
          rw [e1, e2]; simp))
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at this
    have e : hh y = ∫ v, (F a (phase y v) - F b (phase y v)) := by
      simp only [hhh, spatialDensity]
      rw [integral_sub (integrable_slice h ha y) (integrable_slice h hb y)]
    rw [e, ← Real.norm_eq_abs]
    refine this.trans (le_of_eq ?_)
    rw [hM, hV, measureReal_def]; ring
  have hL1 : ∫ y, ‖hh y‖ ≤ M * V := by
    have hint : Integrable ((closedBall (0 : Space) R).indicator (fun _ => M)) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    calc ∫ y, ‖hh y‖ ≤ ∫ y, (closedBall (0 : Space) R).indicator (fun _ => M) y := by
          refine integral_mono hhint.norm hint (fun y => ?_)
          by_cases hy : y ∈ closedBall (0 : Space) R
          · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]; exact hρd y
          · rw [Set.indicator_of_notMem hy]
            have e1 : spatialDensity F a y = 0 := by
              by_contra hne; exact hy (by simpa using density_support h ha hne)
            have e2 : spatialDensity F b y = 0 := by
              by_contra hne; exact hy (by simpa using density_support h hb hne)
            simp [hhh, e1, e2]
      _ = M * V := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, hV,
            measureReal_def]; ring
  rw [hdiff]
  have := (field_sup_bound_of_ae_le hh hhint (M := M)
    (Filter.Eventually.of_forall hρd) x).2
  refine this.trans ?_
  have : 4 * Real.pi * M + ∫ y, ‖hh y‖ ≤ 4 * Real.pi * M + M * V := by linarith
  refine this.trans (le_of_eq ?_)
  rw [hM]; ring

/-- A function with `|f t - f s| ≤ K (t-s)²` on `[0,T]` is constant. -/
theorem const_of_quadratic_bound {f : ℝ → ℝ} {T K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → |f t - f s| ≤ K * (t - s) ^ 2) :
    ∀ t ∈ Icc 0 T, f t = f 0 := by
  intro t ht
  have hbound : ∀ n : ℕ, 0 < n → |f t - f 0| ≤ K * t ^ 2 / n := by
    intro n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    set g : ℕ → ℝ := fun i => f (i * t / n) with hg
    have hsum : f t - f 0 = ∑ i ∈ Finset.range n, (g (i + 1) - g i) := by
      rw [Finset.sum_range_sub]
      simp only [hg]
      congr 2
      · field_simp
      · simp
    rw [hsum]
    calc |∑ i ∈ Finset.range n, (g (i + 1) - g i)| ≤ ∑ i ∈ Finset.range n, |g (i + 1) - g i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, K * (t / n) ^ 2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
          have h1 : 0 ≤ (i : ℝ) * t / n := by have := ht.1; positivity
          have h2 : (i : ℝ) * t / n ≤ ((i : ℝ) + 1) * t / n := by
            have := ht.1
            rw [div_le_div_iff_of_pos_right hnr]; nlinarith
          have h3 : ((i : ℝ) + 1) * t / n ≤ T := by
            have : ((i : ℝ) + 1) * t / n ≤ t := by
              rw [div_le_iff₀ hnr]; nlinarith [ht.1]
            exact this.trans ht.2
          have := hf _ _ h1 h2 h3
          simp only [hg] at this ⊢
          push_cast
          have e : ((i : ℝ) + 1) * t / n - (i : ℝ) * t / n = t / n := by ring
          rw [e] at this
          exact this
      _ = K * t ^ 2 / n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  by_contra hne
  have hpos : 0 < |f t - f 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (K * t ^ 2 / |f t - f 0|)
  have hn0 : 0 < n := by
    have : 0 ≤ K * t ^ 2 / |f t - f 0| := by positivity
    exact_mod_cast lt_of_le_of_lt this hn
  have := hbound n hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hnr] at this
  nlinarith

/-- The total energy changes by `O((t-s)²)`. -/
theorem energy_quadratic_bound (h : IsC1Bounded F T R) (hT : 0 ≤ T)
    (hpde : VlasovEqOn (1 / (4 * Real.pi)) F T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      |(kinEnergy F t + fieldEnergy F t) - (kinEnergy F s + fieldEnergy F s)| ≤ K * (t - s) ^ 2 := by
  set c : ℝ := 1 / (4 * Real.pi) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨Cg, hCg0, hCg⟩ := field_lipschitz_time h hT hpde
  obtain ⟨B, Mu, hB, hMu, -, hbd⟩ := exists_bounds h
  set R1 : ℝ := max R 0 with hR1
  have hR10 : 0 ≤ R1 := le_max_right _ _
  set V2 : ℝ := (volume (closedBall (0 : Phase) (2 * R1))).toReal with hV2
  have hV20 : 0 ≤ V2 := ENNReal.toReal_nonneg
  refine ⟨R1 * Mu * 2 * c * Cg * V2, by positivity, fun s t hs hst htT => ?_⟩
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans htT⟩
  have htT' : t ∈ Icc 0 T := ⟨hs.trans hst, htT⟩
  have hfe : ∀ r ∈ Icc 0 T, fieldEnergy F r =
      c * ∫ y, spatialDensity F r y * potOf (spatialDensity F r) y :=
    fun r hr => (fieldEnergy_eq h hT hr).2
  have e : (kinEnergy F t + fieldEnergy F t) - (kinEnergy F s + fieldEnergy F s) =
      kinEnergy F t - kinEnergy F s + c * ((∫ y, spatialDensity F t y * potOf (spatialDensity F t) y) -
        ∫ y, spatialDensity F s y * potOf (spatialDensity F s) y) := by
    rw [hfe t htT', hfe s hsT]; ring
  rw [e, total_diff h hT hpde hs hst htT]
  set Bd : ℝ := R1 * Mu * (2 * c * Cg * (t - s)) * V2 with hBd
  have hBd0 : 0 ≤ Bd := by
    have : 0 ≤ t - s := sub_nonneg.mpr hst
    rw [hBd]; positivity
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := Bd)
    (f := fun τ => ∫ z : Phase, ⟪Phase.vel z, (2 * c) • coulombField F τ (Phase.pos z) -
        c • (coulombField F t (Phase.pos z) + coulombField F s (Phase.pos z))⟫ * F τ z)
    (fun τ hτ => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at this
    refine this.trans (le_of_eq ?_)
    rw [hBd]; ring
  · rw [uIoc_of_le hst] at hτ
    have hτT : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le, hτ.2.trans htT⟩
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    set g : Phase → ℝ := (closedBall (0 : Phase) (2 * R1)).indicator (fun _ => R1 * Mu * (2 * c * Cg * (t - s)))
      with hg
    have hgi : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
    have hle := norm_integral_le_of_norm_le hgi (μ := (volume : Measure Phase))
      (f := fun z : Phase => ⟪Phase.vel z, (2 * c) • coulombField F τ (Phase.pos z) -
        c • (coulombField F t (Phase.pos z) + coulombField F s (Phase.pos z))⟫ * F τ z)
      (Filter.Eventually.of_forall (fun z => ?_))
    · refine hle.trans (le_of_eq ?_)
      rw [hg, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, hBd, hV2,
        measureReal_def]; ring
    · by_cases hz : F τ z = 0
      · rw [hz, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
      · have hsup := h.support τ hτT (Phase.pos z) (Phase.vel z) (by
          have : phase (Phase.pos z) (Phase.vel z) = z := rfl
          rw [this]; exact hz)
        have hzn : ‖z‖ ≤ 2 * R1 := by
          have := norm_phase_le' (Phase.pos z) (Phase.vel z)
          have e : phase (Phase.pos z) (Phase.vel z) = z := rfl
          rw [e] at this
          have h1 : R ≤ R1 := le_max_left _ _
          linarith [hsup.1, hsup.2]
        rw [hg, Set.indicator_of_mem (show z ∈ closedBall (0 : Phase) (2 * R1) by simpa using hzn)]
        have hD : ‖(2 * c) • coulombField F τ (Phase.pos z) -
            c • (coulombField F t (Phase.pos z) + coulombField F s (Phase.pos z))‖ ≤
            2 * c * Cg * (t - s) := by
          have e : (2 * c) • coulombField F τ (Phase.pos z) -
              c • (coulombField F t (Phase.pos z) + coulombField F s (Phase.pos z)) =
              c • ((coulombField F τ (Phase.pos z) - coulombField F t (Phase.pos z)) +
                (coulombField F τ (Phase.pos z) - coulombField F s (Phase.pos z))) := by module
          rw [e, norm_smul, Real.norm_of_nonneg hc0]
          have a1 := hCg τ hτT t htT' (Phase.pos z)
          have a2 := hCg τ hτT s hsT (Phase.pos z)
          have b1 : |τ - t| ≤ t - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
          have b2 : |τ - s| ≤ t - s := by rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
          have : ‖(coulombField F τ (Phase.pos z) - coulombField F t (Phase.pos z)) +
              (coulombField F τ (Phase.pos z) - coulombField F s (Phase.pos z))‖ ≤ 2 * Cg * (t - s) := by
            calc _ ≤ ‖coulombField F τ (Phase.pos z) - coulombField F t (Phase.pos z)‖ +
                ‖coulombField F τ (Phase.pos z) - coulombField F s (Phase.pos z)‖ := norm_add_le _ _
              _ ≤ Cg * |τ - t| + Cg * |τ - s| := add_le_add a1 a2
              _ ≤ Cg * (t - s) + Cg * (t - s) := add_le_add (mul_le_mul_of_nonneg_left b1 hCg0)
                  (mul_le_mul_of_nonneg_left b2 hCg0)
              _ = 2 * Cg * (t - s) := by ring
          calc c * _ ≤ c * (2 * Cg * (t - s)) := mul_le_mul_of_nonneg_left this hc0
            _ = _ := by ring
        have hFz : ‖F τ z‖ ≤ Mu := by
          rw [Real.norm_eq_abs]; exact hbd τ hτT z
        have hvz : ‖Phase.vel z‖ ≤ R1 := hsup.2.trans (le_max_left _ _)
        rw [norm_mul]
        calc ‖⟪Phase.vel z, _⟫‖ * ‖F τ z‖ ≤ (‖Phase.vel z‖ * ‖(2 * c) • coulombField F τ (Phase.pos z) -
              c • (coulombField F t (Phase.pos z) + coulombField F s (Phase.pos z))‖) * Mu :=
              mul_le_mul (norm_inner_le_norm _ _) hFz (norm_nonneg _) (by positivity)
          _ ≤ (R1 * (2 * c * Cg * (t - s))) * Mu :=
              mul_le_mul (mul_le_mul hvz hD (norm_nonneg _) hR10) le_rfl hMu (by positivity)
          _ = R1 * Mu * (2 * c * Cg * (t - s)) := by ring

theorem energy_const_on (h : IsC1Bounded F T R) (hT : 0 ≤ T)
    (hpde : VlasovEqOn (1 / (4 * Real.pi)) F T) :
    ∀ t ∈ Icc 0 T, kinEnergy F t + fieldEnergy F t = kinEnergy F 0 + fieldEnergy F 0 := by
  obtain ⟨K, hK0, hK⟩ := energy_quadratic_bound h hT hpde
  exact const_of_quadratic_bound (f := fun t => kinEnergy F t + fieldEnergy F t) hK0 hK

end Diff

/-- **Energy conservation on a finite horizon (supporting estimate `g_energy`, Glassey (4.10)–(4.15),
plasma sign `γ = +1`).**  For `F` of class `C¹` on `[0,∞) × ℝ⁶`, with phase-space support in
`{‖x‖, ‖v‖ ≤ R}` on `[0,T]` and solving the frozen-form equation on `[0,T]`, kinetic and field
energies are given by absolutely convergent integrals and their sum is constant on `[0,T]`.
The two integrability conjuncts exclude junk (Bochner) values. -/
theorem energy_conservation_finite_horizon (F : ℝ → Phase → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ))
    (hsupp : ∃ R, ∀ t ∈ Icc 0 T, ∀ x v, F t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x v,
      fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
        (1, phase v ((1 / (4 * Real.pi)) • coulombField F t x)) = 0) :
    ∀ t ∈ Icc 0 T,
      Integrable (fun z : Phase => ‖Phase.vel z‖ ^ 2 * F t z) ∧
      Integrable (fun x : Space => ‖(1 / (4 * Real.pi)) • coulombField F t x‖ ^ 2) ∧
      kinEnergy F t + fieldEnergy F t = kinEnergy F 0 + fieldEnergy F 0 := by
  obtain ⟨R, hR⟩ := hsupp
  have h : IsC1Bounded F T R := ⟨hF, hR⟩
  intro t ht
  refine ⟨?_, (fieldEnergy_eq h hT ht).1, energy_const_on h hT hpde t ht⟩
  exact ((continuous_vel.norm.pow 2).mul (continuous_slice h ht)).integrable_of_hasCompactSupport
    (hasCompactSupport_slice h ht).mul_left

/-- **Finite-horizon energy bound, with energy conservation proved.**  Same conclusion as
`energy_bounds_finite_horizon_of_conservation`, but the conservation hypothesis `H3` is discharged by
`energy_conservation_finite_horizon`; only `H1` (`0 ≤ F`) and `H2` (`F ≤ sup F₀`) remain (transport,
classical lane). -/
theorem energy_bounds_finite_horizon_of_transport :
    ∃ Ekin : (Phase → ℝ) → ℝ, ∀ (F₀ : Phase → ℝ) (F : ℝ → Phase → ℝ) (T : ℝ),
      (∀ z, 0 ≤ F₀ z) → ContDiff ℝ 1 F₀ → HasCompactSupport F₀ → 0 ≤ T →
      ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) → F 0 = F₀ →
      (∃ R, ∀ t ∈ Icc 0 T, ∀ x v, F t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) →
      (∀ t ∈ Icc 0 T, ∀ x v,
        fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
          (1, phase v ((1 / (4 * Real.pi)) • coulombField F t x)) = 0) →
      (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ F t z) →
      (∀ t ∈ Icc 0 T, ∀ z, F t z ≤ sSup (Set.range F₀)) →
      ∀ t ∈ Icc 0 T, kinEnergy F t ≤ Ekin F₀ ∧
        ∫ y : Space, |spatialDensity F t y| ^ (5 / 3 : ℝ) ≤ Ekin F₀ := by
  obtain ⟨Ekin, hE⟩ := energy_bounds_finite_horizon_of_conservation
  refine ⟨Ekin, fun F₀ F T hF₀ hC1 hcs hT hF hF0 hsupp hpde hpos hsup => ?_⟩
  exact hE F₀ F T hF₀ hC1 hcs hT hF hF0 hsupp hpde hpos hsup
    (fun t ht => (energy_conservation_finite_horizon F T hT hF hsupp hpde t ht).2.2)

end TerminalFieldCoulomb.Glassey.Analytic
