import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.SupportBound
import TerminalFieldCoulomb.Glassey.Classical.FieldC1Discharged
import TerminalFieldCoulomb.Glassey.Analytic.FieldBound
import TerminalFieldCoulomb.Glassey.Analytic.EnergyBounds

/-!
# A priori support bound for field-form solutions (§4.5)

Graph nodes `g_good_bad_ugly`, `g_velocity_support`, `g_support_compact` (assembly).

* `suppQ_bound`: for a `C¹` field `E` with `E = (4π)⁻¹ K * ρ_F` on `[0, t₀]` and the energy
  bounds there, `Q(t₀) ≤ 2 Q(0) + (c_w t₀ √33 + 1/4)²`, with `c_w` depending only on `C₀` (from
  (4.22)), `M₀`, `Ek` and `κ` (frozen-`Q*` route: windows `(8κ)⁻¹ Q*^{-32/33}`, (4.51) verified
  on every window by `window_estimate` + `window_rhs_le`, absorption by
  `velocity_support_bound_of_window_bounds`).
* `support_apriori_of_energy` (**conditional helper**: consumes ONLY the finite-horizon energy
  shape `hEn`, verbatim the statement of `Analytic.energy_bounds_finite_horizon_of_transport`
  (UPDATE-4 shape plus the premises `0 ≤ F`, `F ≤ sup F₀`, which are discharged here); (4.22) is
  `Analytic.field_bound_general`): per-horizon support radius for every field-form solution.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function Real
open scoped ENNReal NNReal

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

theorem window_len_mul {Q κ : ℝ} (hQ : 0 < Q) (hκ : 0 < κ) :
    (4 * (2 * κ))⁻¹ * Q ^ (-(32 / 33 : ℝ)) * (κ * Q ^ (4 / 3 : ℝ)) = Q ^ (4 / 11 : ℝ) / 8 := by
  have e : Q ^ (-(32 / 33 : ℝ)) * Q ^ (4 / 3 : ℝ) = Q ^ (4 / 11 : ℝ) := by
    rw [← Real.rpow_add hQ]; norm_num
  rw [← e]
  field_simp
  ring

/-- **Velocity-support bound along a field-form solution** (frozen-`Q*` route). -/
theorem suppQ_bound (hE : IsC1SpaceField E DE) {f₀ : Phase → ℝ} {R₀ M₀ L₀ : ℝ}
    (hd : IsDatum f₀ R₀ M₀ L₀) (h0 : ∀ z, 0 ≤ f₀ z) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hFB : ∀ (ρ : Space → ℝ) (A B : ℝ), Measurable ρ → (∀ y, |ρ y| ≤ A) →
      Integrable (fun y => |ρ y| ^ (5 / 3 : ℝ)) → (∫ y, |ρ y| ^ (5 / 3 : ℝ)) ≤ B →
      ∀ x, ‖(1 / (4 * Real.pi)) • ∫ y, ρ y • coulombForce (x - y)‖ ≤
        C₀ * A ^ (4 / 9 : ℝ) * B ^ (1 / 3 : ℝ))
    {Ek κ t₀ : ℝ} (hEk : 0 ≤ Ek) (hκ : 0 < κ)
    (hκ' : C₀ * (M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) ≤ κ) (ht₀ : 0 ≤ t₀)
    (hEq : ∀ τ ∈ Icc 0 t₀, ∀ x, E τ x = (1 / (4 * Real.pi)) •
      coulombField (fun t z => f₀ (hE.isC1Field.lip.flow t z 0)) τ x)
    (hkin : ∀ τ ∈ Icc 0 t₀, ∫ z, ‖z.vel‖ ^ 2 * f₀ (hE.isC1Field.lip.flow τ z 0) ≤ Ek)
    (hlp : ∀ τ ∈ Icc 0 t₀,
      ∫ y, |spatialDensity (fun t z => f₀ (hE.isC1Field.lip.flow t z 0)) τ y| ^ (5 / 3 : ℝ) ≤ Ek) :
    suppQ hE.isC1Field.lip f₀ t₀ ≤ 2 * suppQ hE.isC1Field.lip f₀ 0 +
      ((C₀ * (16 * M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) + 32 * π * M₀ +
        16 / 3 * Ek * κ) * t₀ * √33 + 1 / 4) ^ 2 := by
  set b := hE.isC1Field.lip
  set Q := suppQ b f₀
  set Qs := Q t₀ with hQs
  have hM₀ : 0 ≤ M₀ := (h0 0).trans (le_of_abs_le (hd.bound 0))
  have hQs4 : 4 ≤ Qs := four_le_suppQ b t₀
  have hQs0 : 0 < Qs := by linarith
  obtain ⟨Rs, hRs⟩ := exists_flow_support_bound b hd.support t₀
  set K := κ * Qs ^ (4 / 3 : ℝ) with hK
  have hvel : ∀ τ ∈ Icc 0 t₀, ∀ z, f₀ (b.flow τ z 0) ≠ 0 → ‖z.vel‖ ≤ Qs := fun τ hτ z hz =>
    (le_suppQ b hd.support hτ hz).trans (by linarith)
  have hfield : ∀ τ ∈ Icc 0 t₀, ∀ x, ‖E τ x‖ ≤ K := by
    intro τ hτ x
    rw [hEq τ hτ x]
    refine (crude_field_bound hFB (u := fun ζ => f₀ (b.flow τ ζ 0))
      ((hd.contDiff.continuous.comp (b.continuous_flow_apply τ 0)).measurable)
      (fun ζ => h0 _) (fun ζ => le_of_abs_le (hd.bound _)) (hRs τ hτ) hQs0.le (hvel τ hτ)
      (hlp τ hτ) x).trans ?_
    exact mul_le_mul_of_nonneg_right hκ' (by positivity)
  have hW : FrozenBounds hE f₀ t₀ M₀ Rs Qs K Ek :=
    ⟨h0, fun z => le_of_abs_le (hd.bound z), hd.contDiff.continuous, hEq, hRs, hvel, hfield,
      hkin, hlp⟩
  set cw := C₀ * (16 * M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) + 32 * π * M₀ +
    16 / 3 * Ek * κ with hcw
  have hcw0 : 0 ≤ cw := by have := cBallVol_nonneg 1; positivity
  set h := (4 * (2 * κ))⁻¹ * Qs ^ (-(32 / 33 : ℝ)) with hh
  have hh0 : 0 < h := by positivity
  set P := Qs ^ (4 / 11 : ℝ) with hP
  set R := Qs ^ (16 / 33 : ℝ) / √(log Qs) with hR
  have hP0 : 0 < P := by positivity
  have hL1 := one_le_log_of_four_le hQs4
  have hR0 : 0 < R := by
    have : 0 < √(log Qs) := Real.sqrt_pos.2 (by linarith)
    positivity
  have hPQ : P ≤ Qs := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hhK : h * K = P / 8 := window_len_mul hQs0 hκ
  have hK0 : 0 ≤ K := by positivity
  have hQ4 : ∀ t, 4 ≤ Q t := four_le_suppQ b
  have hW0 : 0 ≤ cw * h * (Qs ^ (16 / 33 : ℝ) * √(log Qs)) := by positivity
  refine velocity_support_bound_of_window_bounds (Q := Q) ht₀ hcw0 (by positivity : 0 < 2 * κ)
    (by linarith) ?_ ?_
  · -- full windows: `(4.52)–(4.53)`
    intro t ht
    have ht0 : 0 ≤ t - h := by linarith [ht.1]
    refine (suppQ_le b (B := Q (t - h) - 4 + cw * h * (Qs ^ (16 / 33 : ℝ) * √(log Qs)))
      (by linarith [hQ4 (t - h)]) fun τ hτ z hz => ?_).trans (by linarith)
    by_cases hτh : τ ≤ t - h
    · have := le_suppQ b hd.support ⟨hτ.1, hτh⟩ hz
      linarith
    push Not at hτh
    have has : t - h ≤ τ := hτh.le
    have hsa : τ - (t - h) ≤ h := by linarith [hτ.2]
    have haK : (τ - (t - h)) * K ≤ P / 8 := by
      rw [← hhK]; exact mul_le_mul_of_nonneg_right hsa hK0
    have hwin := window_estimate hE hW hC₀ hFB hP0 hR0 hPQ ht0 has (hτ.2.trans ht.2) haK hz
    have hrhs : (τ - (t - h)) * (C₀ * (2 * M₀ * cBallVol (2 * P)) ^ (4 / 9 : ℝ) *
        Ek ^ (1 / 3 : ℝ)) + 1 / (4 * π) * ((τ - (t - h)) * (2 * (32 * π ^ 2 * M₀ * R *
        log (4 * Qs / P))) + 8 * π * Ek / (3 * R)) ≤
        cw * h * (Qs ^ (16 / 33 : ℝ) * √(log Qs)) :=
      window_rhs_le hQs4 hκ hC₀ hM₀ hEk (sub_nonneg.2 has) hsa
    have hz' : f₀ (b.flow (t - h) (b.flow τ z (t - h)) 0) ≠ 0 := by
      rwa [b.flow_flow τ z (t - h) 0]
    have hprev : ‖(b.flow τ z (t - h)).vel‖ ≤ Q (t - h) - 4 :=
      le_suppQ b hd.support ⟨ht0, le_rfl⟩ hz'
    have htri := norm_le_insert' z.vel (b.flow τ z (t - h)).vel
    linarith
  · -- the initial piece: crude bound `(4.27)`
    intro t ht hth
    refine (suppQ_le b (B := Q 0 - 4 + 2 * κ * Qs ^ (4 / 3 : ℝ) * h)
      (by have := hQ4 0; positivity) fun τ hτ z hz => ?_).trans (by linarith)
    have h1 := vel_flow_sub_le hE hfield τ z le_rfl hτ.1 (hτ.2.trans ht.2)
    rw [b.flow_self, sub_zero] at h1
    have hz' : f₀ (b.flow 0 (b.flow τ z 0) 0) ≠ 0 := by rwa [b.flow_self]
    have hprev : ‖(b.flow τ z 0).vel‖ ≤ Q 0 - 4 := le_suppQ b hd.support ⟨le_rfl, le_rfl⟩ hz'
    have htri := norm_le_insert' z.vel (b.flow τ z 0).vel
    have hτK : K * τ ≤ 2 * κ * Qs ^ (4 / 3 : ℝ) * h := by
      have : K * τ ≤ K * h := mul_le_mul_of_nonneg_left (hτ.2.trans hth) hK0
      have : K * h ≤ 2 * (K * h) := by nlinarith [mul_nonneg hK0 hh0.le]
      rw [hK] at *; nlinarith
    linarith

/-- `Q(0) ≤ 4 + R₀`. -/
theorem suppQ_zero_le (b : IsLipField (charField E)) {f₀ : Phase → ℝ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hs : ∀ x v, f₀ (phase x v) ≠ 0 → ‖x‖ ≤ R₀ ∧ ‖v‖ ≤ R₀) : suppQ b f₀ 0 ≤ 4 + R₀ := by
  refine suppQ_le b hR₀ fun τ hτ z hz => ?_
  have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
  rw [hτ0, b.flow_self] at hz
  exact (hs z.pos z.vel (by rwa [phase_pos_vel])).2

/-- **A priori support bound** for field-form solutions (conditional helper: consumes only the
finite-horizon energy shape `hEn`, verbatim the statement of
`Analytic.energy_bounds_finite_horizon_of_transport`). -/
theorem support_apriori_of_energy
    (hEn : ∃ Ekin : (Phase → ℝ) → ℝ, ∀ (F₀ : Phase → ℝ) (F : ℝ → Phase → ℝ) (T : ℝ),
      (∀ z, 0 ≤ F₀ z) → ContDiff ℝ 1 F₀ → HasCompactSupport F₀ → 0 ≤ T →
      ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) → F 0 = F₀ →
      (∃ R, ∀ t ∈ Icc 0 T, ∀ x v, F t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) →
      (∀ t ∈ Icc 0 T, ∀ x v,
        fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
          (1, phase v ((1 / (4 * Real.pi)) • coulombField F t x)) = 0) →
      (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ F t z) →
      (∀ t ∈ Icc 0 T, ∀ z, F t z ≤ sSup (Set.range F₀)) →
      ∀ t ∈ Icc 0 T, Analytic.kinEnergy F t ≤ Ekin F₀ ∧
        ∫ y : Space, |spatialDensity F t y| ^ (5 / 3 : ℝ) ≤ Ekin F₀)
    {F₀ : Phase → ℝ} (h0 : ∀ z, 0 ≤ F₀ z) (h1 : ContDiff ℝ 1 F₀) (hc : HasCompactSupport F₀)
    (N : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol (1 / (4 * Real.pi)) F₀ T E →
      ∀ t ∈ Icc 0 T, ∀ x v, transportSol F₀ E t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R := by
  obtain ⟨Ekin, hEkin⟩ := hEn
  obtain ⟨C₀, hC₀, hFB⟩ := Analytic.field_bound_general
  obtain ⟨R₀, M₀, L₀, hR₀, hM₀, -, hd⟩ := isDatum_of_contDiff_hasCompactSupport h1 hc
  set Ek := max (Ekin F₀) 0 with hEkdef
  have hEk0 : 0 ≤ Ek := le_max_right _ _
  set κ := C₀ * (M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) + 1 with hκdef
  have hκ0 : 0 < κ := by have := cBallVol_nonneg 1; positivity
  set cw := C₀ * (16 * M₀ * cBallVol 1) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) + 32 * π * M₀ +
    16 / 3 * Ek * κ with hcw
  have hcw0 : 0 ≤ cw := by have := cBallVol_nonneg 1; positivity
  set N' := max N 0
  set Qb := 2 * (4 + R₀) + (cw * N' * √33 + 1 / 4) ^ 2 with hQb
  have hQb0 : 0 ≤ Qb := by positivity
  refine ⟨max Qb (R₀ + N' * Qb), le_max_of_le_left hQb0, fun T hT E hsol t ht x v hne => ?_⟩
  obtain ⟨⟨DE, hE⟩, hEq⟩ := hsol
  set b := hE.isC1Field.lip
  have hFS := (show IsFieldSol (1 / (4 * Real.pi)) F₀ T E from ⟨⟨DE, hE⟩, hEq⟩).frozenForm h1
  have htr := transportSol_eq (f₀ := F₀) b
  -- energy along the solution, on `[0, T]`
  obtain ⟨Rs, hRs⟩ := exists_flow_support_bound b hd.support T
  have hen := hEkin F₀ (transportSol F₀ E) T h0 h1 hc hT.1 hFS.1 hFS.2.1
    ⟨Rs, fun τ hτ x v hne => by
      rw [htr] at hne
      have := hRs τ hτ _ hne
      exact ⟨(norm_pos_le (phase x v)).trans this, (norm_vel_le (phase x v)).trans this⟩⟩ hFS.2.2
    (fun τ _ z => by rw [htr]; exact h0 _)
    (fun τ _ z => by
      rw [htr]
      exact le_csSup ⟨M₀, by rintro _ ⟨w, rfl⟩; exact le_of_abs_le (hd.bound w)⟩ ⟨_, rfl⟩)
  unfold Analytic.kinEnergy at hen
  rw [htr] at hen hEq hne
  have hQt : suppQ b F₀ t ≤ 2 * suppQ b F₀ 0 + (cw * t * √33 + 1 / 4) ^ 2 :=
    suppQ_bound hE hd h0 hC₀ hFB hEk0 hκ0 (by linarith) ht.1
    (fun τ hτ x => hEq τ ⟨hτ.1, hτ.2.trans ht.2⟩ x)
    (fun τ hτ => ((hen τ ⟨hτ.1, hτ.2.trans ht.2⟩).1).trans (le_max_left _ _))
    (fun τ hτ => ((hen τ ⟨hτ.1, hτ.2.trans ht.2⟩).2).trans (le_max_left _ _))
  have hQ0 := suppQ_zero_le b hR₀ hd.support
  have htN : t ≤ N' := (ht.2.trans hT.2).trans (le_max_left _ _)
  have hQt' : suppQ b F₀ t ≤ 4 + Qb := by
    have : cw * t * √33 + 1 / 4 ≤ cw * N' * √33 + 1 / 4 := by gcongr
    have : (cw * t * √33 + 1 / 4) ^ 2 ≤ (cw * N' * √33 + 1 / 4) ^ 2 :=
      pow_le_pow_left₀ (by have := ht.1; positivity) this 2
    linarith
  -- every velocity along the backward characteristic is bounded by `Qb`
  set γ := b.flow t (phase x v)
  have hγt : γ t = phase x v := b.flow_self t (phase x v)
  have hvγ : ∀ τ ∈ Icc 0 t, ‖(γ τ).vel‖ ≤ Qb := fun τ hτ => by
    have hz : F₀ (b.flow τ (γ τ) 0) ≠ 0 := by rwa [b.flow_flow]
    have := le_suppQ b hd.support hτ hz
    linarith [hQt']
  have hv : ‖v‖ ≤ Qb := by
    have := hvγ t ⟨ht.1, le_rfl⟩
    rwa [hγt, vel_phase] at this
  have hX : ‖(γ t).pos - (γ 0).pos‖ ≤ Qb * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun τ _ => (hasDerivAt_flow_pos hE t (phase x v) τ).hasDerivWithinAt)
      (fun τ hτ => hvγ τ ⟨hτ.1, hτ.2.le⟩) t ⟨ht.1, le_rfl⟩
  rw [hγt, pos_phase] at hX
  have h0s := hd.support (γ 0).pos (γ 0).vel (by rwa [phase_pos_vel])
  have hx : ‖x‖ ≤ R₀ + N' * Qb := by
    have := norm_le_insert' x (γ 0).pos
    have : Qb * t ≤ N' * Qb := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right htN hQb0
    linarith [h0s.1]
  exact ⟨hx.trans (le_max_right _ _), hv.trans (le_max_left _ _)⟩

/-- **Reduction of the frozen E1 conclusion** (conditional helper; does NOT prove the frozen
theorem): the frozen conclusion of `glassey_thm_4_1_1_plasma` verbatim, from the finite-horizon
energy shape `hEn` (verbatim `Analytic.energy_bounds_finite_horizon_of_transport`, under review)
and the per-horizon a priori LIPSCHITZ bound `hlip` for field-form solutions — the remaining
classical obligation (6) ((4.28)–(4.34)); the support half of `hap` is `support_apriori_of_energy`. -/
theorem glassey_thm_4_1_1_plasma_of_energy_of_lip
    (hEn : ∃ Ekin : (Phase → ℝ) → ℝ, ∀ (F₀ : Phase → ℝ) (F : ℝ → Phase → ℝ) (T : ℝ),
      (∀ z, 0 ≤ F₀ z) → ContDiff ℝ 1 F₀ → HasCompactSupport F₀ → 0 ≤ T →
      ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) → F 0 = F₀ →
      (∃ R, ∀ t ∈ Icc 0 T, ∀ x v, F t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) →
      (∀ t ∈ Icc 0 T, ∀ x v,
        fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
          (1, phase v ((1 / (4 * Real.pi)) • coulombField F t x)) = 0) →
      (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ F t z) →
      (∀ t ∈ Icc 0 T, ∀ z, F t z ≤ sSup (Set.range F₀)) →
      ∀ t ∈ Icc 0 T, Analytic.kinEnergy F t ≤ Ekin F₀ ∧
        ∫ y : Space, |spatialDensity F t y| ^ (5 / 3 : ℝ) ≤ Ekin F₀)
    (F₀ : Phase → ℝ) (h0 : ∀ z, 0 ≤ F₀ z) (h1 : ContDiff ℝ 1 F₀) (hc : HasCompactSupport F₀)
    (hlip : ∀ N : ℝ, 0 ≤ N → ∃ L : ℝ, 0 ≤ L ∧
      ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol (1 / (4 * Real.pi)) F₀ T E → ∀ t ∈ Icc 0 T,
        ∀ z z', |transportSol F₀ E t z - transportSol F₀ E t z'| ≤ L * ‖z - z'‖) :
    ∃ F : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ F ∧ HasLocallyBoundedSupport F) ∧
      ∀ G : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ G → HasLocallyBoundedSupport G →
          ∀ t, 0 ≤ t → G t = F t := by
  refine glassey_thm_4_1_1_plasma_of_apriori F₀ h0 h1 hc fun N hN => ?_
  obtain ⟨R, hR, hsupp⟩ := support_apriori_of_energy hEn h0 h1 hc N
  obtain ⟨L, hL, hlip'⟩ := hlip N hN
  exact ⟨R, L, hR, hL, fun T hT E hE t ht =>
    ⟨fun x v hne => hsupp T hT E hE t ht x v hne, hlip' T hT E hE t ht⟩⟩

end TerminalFieldCoulomb.Glassey
