import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.Phase
import TerminalFieldCoulomb.Frozen.PhasePoint
import TerminalFieldCoulomb.Frozen.PhaseVel
import TerminalFieldCoulomb.Frozen.CoulombField
import TerminalFieldCoulomb.Frozen.SpatialDensity
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Glassey.Analytic.FieldC1

/-!
# Glassey (4.18)–(4.19): `‖ρ‖_{5/3}^{5/3} ≤ c ‖f‖_∞^{2/3} ∬ |v|² f`   (supporting estimate `g_energy`)

Only the interpolation part of §4.2.3 is proved here unconditionally.  Conservation of
`∬ |v|² f + ∫ |E|²` ((4.10)–(4.15)) is *not* proved in this file; the final
`energy_bounds_of_conservation` is a conditional helper that takes it as an explicit hypothesis.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

open TerminalFieldCoulomb

/-- Pointwise interpolation (4.18): `∫ g ≤ (4π/3 + 1) A^{2/5} (∫ |v|² g)^{3/5}`
for `0 ≤ g ≤ A` with `g`, `|v|² g` integrable. -/
theorem integral_le_energy_pow (g : Space → ℝ) {A : ℝ} (hg0 : ∀ v, 0 ≤ g v) (hgA : ∀ v, g v ≤ A)
    (hint : Integrable g) (hint2 : Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    ∫ v, g v ≤ (4 * Real.pi / 3 + 1) * A ^ (2 / 5 : ℝ) * (∫ v, ‖v‖ ^ 2 * g v) ^ (3 / 5 : ℝ) := by
  have hA0 : 0 ≤ A := (hg0 0).trans (hgA 0)
  set e : ℝ := ∫ v, ‖v‖ ^ 2 * g v with he
  have he0 : 0 ≤ e := integral_nonneg (fun v => by have := hg0 v; positivity)
  -- the basic estimate, for every `R > 0`
  have key : ∀ R : ℝ, 0 < R → ∫ v, g v ≤ A * (4 * Real.pi / 3 * R ^ 3) + (R ^ 2)⁻¹ * e := by
    intro R hR
    have hball : Integrable ((ball (0 : Space) R).indicator (fun _ => A)) :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const measure_ball_lt_top.ne)
    have hbd : Integrable (fun v => (ball (0 : Space) R).indicator (fun _ => A) v +
        (R ^ 2)⁻¹ * (‖v‖ ^ 2 * g v)) := hball.add (hint2.const_mul _)
    have hle : ∫ v, g v ≤ ∫ v, ((ball (0 : Space) R).indicator (fun _ => A) v +
        (R ^ 2)⁻¹ * (‖v‖ ^ 2 * g v)) := by
      refine integral_mono hint hbd (fun v => ?_)
      by_cases hv : v ∈ ball (0 : Space) R
      · rw [Set.indicator_of_mem hv]
        have := hg0 v
        have : 0 ≤ (R ^ 2)⁻¹ * (‖v‖ ^ 2 * g v) := by positivity
        linarith [hgA v]
      · rw [Set.indicator_of_notMem hv]
        have hv' : R ≤ ‖v‖ := by simpa [not_lt] using hv
        have h1 : R ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
        have h2 : g v ≤ (R ^ 2)⁻¹ * (‖v‖ ^ 2 * g v) := by
          have hq : 1 ≤ (R ^ 2)⁻¹ * ‖v‖ ^ 2 := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
          have := mul_le_mul_of_nonneg_right hq (hg0 v)
          calc g v = 1 * g v := (one_mul _).symm
            _ ≤ ((R ^ 2)⁻¹ * ‖v‖ ^ 2) * g v := this
            _ = _ := by ring
        linarith
    refine hle.trans (le_of_eq ?_)
    rw [integral_add hball (hint2.const_mul _), integral_const_mul, integral_indicator measurableSet_ball,
      setIntegral_const, smul_eq_mul]
    have hvol : (volume (ball (0 : Space) R)).toReal = 4 * Real.pi / 3 * R ^ 3 := by
      rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (by positivity)]
      ring
    unfold Measure.real
    rw [hvol]; ring
  by_cases hA : A = 0
  · subst hA
    have : ∀ v, g v = 0 := fun v => le_antisymm (hgA v) (hg0 v)
    simp [this]
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  by_cases hee : e = 0
  · -- `g = 0` a.e. hence the integral vanishes
    have hz : (fun v => ‖v‖ ^ 2 * g v) =ᵐ[volume] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg (fun v => by have := hg0 v; positivity) hint2]
      exact hee
    have hg00 : ∀ᵐ v ∂(volume : Measure Space), g v = 0 := by
      have hne : ∀ᵐ v ∂(volume : Measure Space), v ≠ 0 := by
        rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hz, hne] with v hv hv0
      have : ‖v‖ ^ 2 ≠ 0 := by positivity
      simpa [this] using hv
    have : ∫ v, g v = 0 := integral_eq_zero_of_ae hg00
    rw [this, hee, Real.zero_rpow (by norm_num), mul_zero]
  have hepos : 0 < e := lt_of_le_of_ne he0 (Ne.symm hee)
  -- choose `R = (e / A)^{1/5}`
  set R : ℝ := (e / A) ^ (1 / 5 : ℝ) with hR
  have hRpos : 0 < R := by positivity
  have hR5 : R ^ 5 = e / A := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h1 := key R hRpos
  have h2 : A * (4 * Real.pi / 3 * R ^ 3) + (R ^ 2)⁻¹ * e =
      (4 * Real.pi / 3 + 1) * ((R ^ 2)⁻¹ * e) := by
    have : A * R ^ 3 = (R ^ 2)⁻¹ * e := by
      field_simp
      have : R ^ 5 * A = e := by rw [hR5]; field_simp
      nlinarith [this]
    calc A * (4 * Real.pi / 3 * R ^ 3) + (R ^ 2)⁻¹ * e = 4 * Real.pi / 3 * (A * R ^ 3) + (R ^ 2)⁻¹ * e := by ring
      _ = _ := by rw [this]; ring
  have h3 : (R ^ 2)⁻¹ * e = A ^ (2 / 5 : ℝ) * e ^ (3 / 5 : ℝ) := by
    have a1 : R ^ 2 = (e / A) ^ (2 / 5 : ℝ) := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have a2 : e = e ^ (2 / 5 : ℝ) * e ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_add hepos]; norm_num
    have hp : 0 < e ^ (2 / 5 : ℝ) := by positivity
    have hq : 0 < A ^ (2 / 5 : ℝ) := by positivity
    rw [a1, Real.div_rpow he0 hApos.le, inv_div]
    calc A ^ (2 / 5 : ℝ) / e ^ (2 / 5 : ℝ) * e
        = A ^ (2 / 5 : ℝ) / e ^ (2 / 5 : ℝ) * (e ^ (2 / 5 : ℝ) * e ^ (3 / 5 : ℝ)) := by rw [← a2]
      _ = _ := by field_simp
  rw [h2, h3] at h1
  linarith [h1]

/-- **(4.19), integrated form.** For `0 ≤ g ≤ A`:
`∫ (∫ g(x,v) dv)^{5/3} dx ≤ (4π/3 + 1)^{5/3} A^{2/3} ∬ |v|² g`. -/
theorem integral_density_pow_le (g : Space → Space → ℝ) {A : ℝ} (hg0 : ∀ x v, 0 ≤ g x v)
    (hgA : ∀ x v, g x v ≤ A) (hint : ∀ x, Integrable (g x))
    (hint2 : ∀ x, Integrable (fun v => ‖v‖ ^ 2 * g x v))
    (hE : Integrable (fun x => ∫ v, ‖v‖ ^ 2 * g x v)) :
    ∫ x, |∫ v, g x v| ^ (5 / 3 : ℝ) ≤
      (4 * Real.pi / 3 + 1) ^ (5 / 3 : ℝ) * A ^ (2 / 3 : ℝ) * ∫ x, ∫ v, ‖v‖ ^ 2 * g x v := by
  have hA0 : 0 ≤ A := (hg0 0 0).trans (hgA 0 0)
  have hC0 : 0 ≤ 4 * Real.pi / 3 + 1 := by positivity
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => by positivity))
    (hE.const_mul _) (Filter.Eventually.of_forall (fun x => ?_))
  have hρ0 : 0 ≤ ∫ v, g x v := integral_nonneg (hg0 x)
  have hē0 : 0 ≤ ∫ v, ‖v‖ ^ 2 * g x v := integral_nonneg (fun v => by have := hg0 x v; positivity)
  show |∫ v, g x v| ^ (5 / 3 : ℝ) ≤ _
  rw [abs_of_nonneg hρ0]
  have h := integral_le_energy_pow (g x) (hg0 x) (hgA x) (hint x) (hint2 x)
  calc (∫ v, g x v) ^ (5 / 3 : ℝ)
      ≤ ((4 * Real.pi / 3 + 1) * A ^ (2 / 5 : ℝ) * (∫ v, ‖v‖ ^ 2 * g x v) ^ (3 / 5 : ℝ)) ^ (5 / 3 : ℝ) :=
        Real.rpow_le_rpow hρ0 h (by norm_num)
    _ = (4 * Real.pi / 3 + 1) ^ (5 / 3 : ℝ) * A ^ (2 / 3 : ℝ) * ∫ v, ‖v‖ ^ 2 * g x v := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hA0, ← Real.rpow_mul hē0]
        have e1 : (2 / 5 : ℝ) * (5 / 3) = 2 / 3 := by norm_num
        have e2 : (3 / 5 : ℝ) * (5 / 3) = 1 := by norm_num
        rw [e1, e2, Real.rpow_one]

/-- Kinetic energy `∫ |v|² F(t) ` over phase space. -/
noncomputable def kinEnergy (F : ℝ → Phase → ℝ) (t : ℝ) : ℝ := ∫ z : Phase, ‖Phase.vel z‖ ^ 2 * F t z

/-- Field energy `∫ |E(t,x)|² dx`, `E = (1/(4π)) coulombField`. -/
noncomputable def fieldEnergy (F : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Space, ‖(1 / (4 * Real.pi)) • coulombField F t x‖ ^ 2

theorem fieldEnergy_nonneg (F : ℝ → Phase → ℝ) (t : ℝ) : 0 ≤ fieldEnergy F t :=
  integral_nonneg (fun x => by positivity)

/-- Fubini for a continuous compactly supported function on phase space. -/
theorem integral_phase_eq {H : Phase → ℝ} (hH : Continuous H) (hc : HasCompactSupport H) :
    Integrable H ∧ Integrable (fun x : Space => ∫ v : Space, H (phase x v)) ∧
      ∫ z : Phase, H z = ∫ x : Space, ∫ v : Space, H (phase x v) := by
  have hint : Integrable H (volume : Measure Phase) := hH.integrable_of_hasCompactSupport (μ := volume) hc
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Space × Space)) :=
    WithLp.volume_preserving_toLp Space Space
  have hint' : Integrable (fun p : Space × Space => H (WithLp.toLp 2 p)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Space × Space)).measurableEmbedding).mpr hint
  refine ⟨hint, hint'.integral_prod_left, ?_⟩
  have h1 : ∫ z : Phase, H z = ∫ p : Space × Space, H (WithLp.toLp 2 p) :=
    (hmp.integral_comp' (g := H)).symm
  rw [h1, Measure.volume_eq_prod, integral_prod _ hint']
  rfl

/-- **Conditional helper (`g_energy`, (4.15)+(4.19), plasma case).**  If `F ≥ 0`, `F ≤ A` and the
total energy `∬ |v|² F + ∫ |E|²` is conserved on `[0,∞)`, then kinetic energy and
`∫ ρ^{5/3}` are bounded by a constant depending only on the data at `t = 0` and on `A`.
The two hypotheses `hpos`, `hsup` (propagation of `0 ≤ F ≤ sup F₀` along characteristics, classical
lane) and `hcons` (conservation, (4.10)–(4.15), NOT proved in this file) are the unproved inputs. -/
theorem energy_bounds_of_conservation (F₀ : Phase → ℝ) (F : ℝ → Phase → ℝ) (A : ℝ)
    (hsol : IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ F) (hsupp : HasLocallyBoundedSupport F)
    (hpos : ∀ t, 0 ≤ t → ∀ z, 0 ≤ F t z) (hsup : ∀ t, 0 ≤ t → ∀ z, F t z ≤ A)
    (hcons : ∀ t, 0 ≤ t → kinEnergy F t + fieldEnergy F t = kinEnergy F 0 + fieldEnergy F 0) :
    ∃ Ekin : ℝ, ∀ t, 0 ≤ t → kinEnergy F t ≤ Ekin ∧
      ∫ y : Space, |spatialDensity F t y| ^ (5 / 3 : ℝ) ≤ Ekin := by
  set E0 : ℝ := kinEnergy F 0 + fieldEnergy F 0 with hE0
  set C : ℝ := (4 * Real.pi / 3 + 1) ^ (5 / 3 : ℝ) * A ^ (2 / 3 : ℝ) with hC
  refine ⟨max E0 (C * E0), fun t ht => ?_⟩
  have hkin : kinEnergy F t ≤ E0 := by
    have := hcons t ht; have := fieldEnergy_nonneg F t; linarith
  have hA0 : 0 ≤ A := (hpos 0 le_rfl 0).trans (hsup 0 le_rfl 0)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨hkin.trans (le_max_left _ _), ?_⟩
  obtain ⟨R, hR⟩ := hsupp t
  have hb : IsC1Bounded F t R := ⟨hsol.1, fun s hs x v hne => hR s hs x v hne⟩
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  -- the kinetic integrand
  have hHc : Continuous (fun z : Phase => ‖Phase.vel z‖ ^ 2 * F t z) := by
    have hv : Continuous (fun z : Phase => Phase.vel z) :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).continuous
    exact (hv.norm.pow 2).mul (continuous_slice hb ht')
  have hHs : HasCompactSupport (fun z : Phase => ‖Phase.vel z‖ ^ 2 * F t z) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Phase) (2 * R)) (fun z hz => ?_)
    have : F t z = 0 := eq_zero_of_norm_gt hb ht' (by simpa using hz)
    simp [this]
  obtain ⟨-, hEint, hfub⟩ := integral_phase_eq hHc hHs
  have hg : ∀ x, Integrable (fun v => F t (phase x v)) := integrable_slice hb ht'
  have hg2 : ∀ x, Integrable (fun v => ‖v‖ ^ 2 * F t (phase x v)) := by
    intro x
    refine (((continuous_norm (E := Space)).pow 2).mul ((continuous_slice hb ht').comp
      (continuous_phase_snd x))).integrable_of_hasCompactSupport (μ := (volume : Measure Space)) (HasCompactSupport.intro
      (isCompact_closedBall (0 : Space) R) (fun v hv => ?_))
    have : F t (phase x v) = 0 := by
      by_contra hne; exact hv (by simpa using (hb.support t ht' x v hne).2)
    simp [this]
  have hE' : Integrable (fun x : Space => ∫ v : Space, ‖v‖ ^ 2 * F t (phase x v)) := by
    refine hEint.congr (Filter.Eventually.of_forall (fun x => ?_))
    rfl
  have key := integral_density_pow_le (fun x v => F t (phase x v)) (A := A)
    (fun x v => hpos t ht _) (fun x v => hsup t ht _) hg hg2 hE'
  have hk : kinEnergy F t = ∫ x : Space, ∫ v : Space, ‖v‖ ^ 2 * F t (phase x v) := by
    unfold kinEnergy; rw [hfub]; rfl
  calc ∫ y : Space, |spatialDensity F t y| ^ (5 / 3 : ℝ)
      = ∫ x : Space, |∫ v : Space, F t (phase x v)| ^ (5 / 3 : ℝ) := rfl
    _ ≤ C * ∫ x : Space, ∫ v : Space, ‖v‖ ^ 2 * F t (phase x v) := key
    _ = C * kinEnergy F t := by rw [hk]
    _ ≤ C * E0 := mul_le_mul_of_nonneg_left hkin hC0
    _ ≤ _ := le_max_right _ _

end TerminalFieldCoulomb.Glassey.Analytic
