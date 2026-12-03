import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Defs
import TerminalFieldCoulomb.Cube.CubePresFlowLq

/-!
# f₀-uniform prescribed-flow bounds for the cube test (A92 refactor, STAGE 2a; A90(B))

The registered `pres_flow_volume_initial_bochner`, `cube_prescribed_flow_bounds` and
`cube_prescribed_flow_lq_bounds` produce their constants AFTER the datum `f₀`.  Upstream,
`pres_flow_volume_ball T M R c` already depends only on the velocity-support radius `R` and the
sup bound `c`.  The `_unif` versions below quantify the constant BEFORE `f₀`:

`∃ C, 0 ≤ C ∧ ∀ f₀, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) → (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) → …`

so `C` depends only on `T, R, c` (and the test mollifier `χ`, `M`, `B`).  Nothing else of `f₀`
(mass one, nonnegativity, continuity, compact support) is used quantitatively.  The test
mollifier `χ` is generic: these are the test-side flow bounds for `testH χ` with `χ := φ`.
Proofs are those of the registered statements with the one-line change that the marginal bound
comes from `pres_flow_volume_ball T M R c` (not from `exists_bound_support_of_compact`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- **`pres_flow_volume_initial_bochner`, f₀-uniform**: the bound `C` of the real spatial marginal
depends only on `T, M, R, c`, with `R` bounding the support of `f₀` and `c` its supremum. -/
theorem pres_flow_volume_initial_bochner_unif (T M R c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → Space), IsBrownian3 P B → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ M) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∃ η : Space → ℝ, Measurable η ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ C) ∧ Integrable η ∧
        ∫ y, η y = 1 ∧
        (∀ φ : Space → ℝ, Measurable φ → (∀ y, 0 ≤ φ y) → Integrable (fun y => η y * φ y) →
          Integrable (fun z => f₀ z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
          ∫ z, f₀ z * presTransition P B ν E s t (fun z => φ z.pos) z = ∫ y, η y * φ y) ∧
        ∀ (φ : Space → ℝ) (K : ℝ), Measurable φ → (∀ y, |φ y| ≤ K) →
          Integrable (fun z => f₀ z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
          ∫ z, f₀ z * presTransition P B ν E s t (fun z => φ z.pos) z = ∫ y, η y * φ y := by
  obtain ⟨C, hC, h⟩ := pres_flow_volume_ball.{u} T M R c
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun {f₀} hf₀ hcf hRf Ω _ P _ B hB ν hν E DE hE hM s t hs hst htT => ?_⟩
  have hint : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  obtain ⟨η, hηm, hηC, hmass, hid⟩ := h P B hB ν hν E DE hE hM s t hs hst htT
    (fun z => ENNReal.ofReal (f₀ z)) (ENNReal.measurable_ofReal.comp hf₀.2.1.continuous.measurable)
    (fun z => ENNReal.ofReal_le_ofReal (hcf z))
    (fun z hz => by
      have : f₀ z ≠ 0 := fun h0 => hz (by rw [h0, ENNReal.ofReal_zero])
      exact (norm_vel_le z).trans (hRf z this))
  have hmass1 : ∫⁻ y, η y = 1 := by
    rw [hmass, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf₀.1),
      hf₀.2.2.2, ENNReal.ofReal_one]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := marginal_bochner hB.1 hB.ae_continuous
    hE.toIsLipSpaceField s t hf₀.2.1.continuous.measurable hf₀.1 hηm hC hηC
    (by rw [hmass1]; exact ENNReal.one_ne_top) hid
  exact ⟨_, h1, h2, h3, h4, by rw [h5, hmass1, ENNReal.toReal_one], h6, h7⟩

set_option maxHeartbeats 1600000 in
/-- **Prescribed-flow bounds for the cube test, f₀-uniform** (the corresponding source passage): `C` depends only on
`T, R, c, χ, M, B` (`R` the support radius and `c` the sup bound of `f₀`). -/
theorem cube_prescribed_flow_bounds_unif {T : ℝ} (R c : ℝ)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3),
        (∀ s ∈ Icc 0 t,
          (∀ z, velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z ≤
            C * (t - s) * (a ^ 3)⁻¹) ∧
          (∀ z, 0 ≤ velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z) ∧
          ∫⁻ z, ENNReal.ofReal (velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z *
              presWeight z) ≤ ENNReal.ofReal (C * (t - s) * Real.log (2 / a))) ∧
        (Integrable (fun z => |presTransition P Bm ν E 0 t (testH χ a x ℓ) z| ^ 2 * f₀ z) ∧
          ∫ z, |presTransition P Bm ν E 0 t (testH χ a x ℓ) z| ^ 2 * f₀ z ≤ C / a) := by
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hχ
  obtain ⟨Ck, hCk0, hCk⟩ := exists_fderiv_le_gradMajorant hχ
  obtain ⟨Cη, hCη0, hη⟩ := pres_flow_volume_initial_bochner_unif.{u} T M R c
  obtain ⟨Cσ, hCσ0, hσ⟩ := pres_flow_volume_weight_bochner.{u} T M
  obtain ⟨CI, hCI0, hCI⟩ := integral_gradMajorant_le (∫ z : Phase, presWeight z) Cσ
  obtain ⟨C3, hC30, hC3⟩ := hχ.pres_kernel_integrals 1 Cη
  set K0 : ℝ := Real.exp ((1 + B) * T) with hK0
  have hK00 : 0 < K0 := Real.exp_pos _
  set Cg : ℝ := 8 * K0 * Ck with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨Cg * (1 + CI) + C3, by positivity, ?_⟩
  intro f₀ hf₀ hcf hRf Ω _ P _ Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ
  have hEL := hE.toIsLipSpaceField
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  set g := kernelComponent χ a x ℓ with hgdef
  have hgc : Continuous g := (hχ.contDiff_kernelComponent ha x ℓ).continuous
  have hgb : ∀ y, |g y| ≤ Ch * (a ^ 2)⁻¹ := fun y => hb0 (phase y 0)
  have hg1 : ContDiff ℝ 1 g := (hχ.contDiff_kernelComponent ha x ℓ).of_le (by simp)
  have hlog0 : 0 ≤ Real.log (2 / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have hts0 : ∀ s ∈ Icc 0 t, 0 ≤ t - s := fun s hs => by linarith [hs.2]
  have hDex : ∀ s z, s ≤ t → ∃ D : Phase →L[ℝ] ℝ,
      HasFDerivAt (presTransition P Bm ν E s t (testH χ a x ℓ)) D z := fun s z hst =>
    hasFDerivAt_presTransition P Bm hBm ν hE hB hDE (φ := testH χ a x ℓ)
      (hCh2.of_le (by norm_num)) hb0 (fun z => hb1 z) hst z
  set Kc : ℝ := Ck with hKc
  set κ' : Space → ℝ := fun y => Kc * gradMajorant a x y with hκ'
  have hκc : Continuous κ' := continuous_const.mul (continuous_gradMajorant ha x)
  have hκ0 : ∀ y, 0 ≤ κ' y := fun y => mul_nonneg hCk0 (gradMajorant_nonneg ha x y)
  have hκb : ∀ y, κ' y ≤ Kc * (a ^ 3)⁻¹ := fun y =>
    mul_le_mul_of_nonneg_left (gradMajorant_le ha x y) hCk0
  have hgκ : ∀ y, ‖fderiv ℝ g y‖ ≤ κ' y := fun y => hCk a ha x ℓ y
  refine ⟨fun s hs => ?_, ?_⟩
  · have hst : s ≤ t := hs.2
    have hs0 : 0 ≤ s := hs.1
    have hts : 0 ≤ t - s := hts0 s hs
    set cs : ℝ := (t - s) * Real.exp ((1 + B) * (t - s)) with hcs
    have hcsK : cs ≤ (t - s) * K0 := by
      have h1 : t - s ≤ T := by linarith [ht.2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left h1 (by linarith))) hts
    set Pκ : Phase → ℝ := fun z => presTransition P Bm ν E s t (fun z => κ' z.pos) z with hPκ
    have hPκ0 : ∀ z, 0 ≤ Pκ z := fun z => integral_nonneg fun ω => hκ0 _
    have hPκb : ∀ z, Pκ z ≤ Kc * (a ^ 3)⁻¹ := fun z => by
      have := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun ω => κ' (presFlow E (noisePath Bm ν ω) s z t).pos) (C := Kc * (a ^ 3)⁻¹)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hκ0 _)]; exact hκb _)
      rw [Real.norm_eq_abs] at this
      have h2 := (le_abs_self _).trans this
      simpa [hPκ, presTransition] using h2
    have hDu : ∀ (z : Phase) (D : Phase →L[ℝ] ℝ),
        HasFDerivAt (presTransition P Bm ν E s t (testH χ a x ℓ)) D z → ∀ w : Space,
        |D (velIn w)| ≤ 8 * cs * ‖w‖ * Pκ z := fun z D hD w =>
      norm_fderiv_velIn_le (g := g) hBm ν hE hB hDE (A := Ch * (a ^ 2)⁻¹) hg1 hgb (κ := κ')
        (K := Kc * (a ^ 3)⁻¹) hκc hκ0 hκb hgκ (r := a / 2) (Λ := 8) (by positivity)
        (by norm_num)
        (fun y y' h => by
          have := gradMajorant_doubling ha x h
          simp only [hκ']
          nlinarith [mul_le_mul_of_nonneg_left this hCk0]) hst z hD w
    have hvg : ∀ z, velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z ≤ 8 * cs * Pκ z := by
      intro z
      obtain ⟨D, hD⟩ := hDex s z hst
      have h1 : HasFDerivAt (fun v => presTransition P Bm ν E s t (testH χ a x ℓ) (phase z.pos v))
          (D.comp Analytic.phaseDv) z.vel := by
        have hz : phase z.pos z.vel = z := rfl
        have hD' : HasFDerivAt (presTransition P Bm ν E s t (testH χ a x ℓ)) D
            (phase z.pos z.vel) := by
          rw [hz]; exact hD
        exact hD'.comp z.vel (Analytic.hasFDerivAt_phase_snd z.pos z.vel)
      unfold velGrad
      rw [h1.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by have := hPκ0 z; positivity) fun w => ?_
      have hw := hDu z D hD w
      have e : (D.comp Analytic.phaseDv) w = D (velIn w) := rfl
      rw [e, Real.norm_eq_abs]
      calc |D (velIn w)| ≤ 8 * cs * ‖w‖ * Pκ z := hw
        _ = 8 * cs * Pκ z * ‖w‖ := by ring
    refine ⟨fun z => ?_, fun z => norm_nonneg _, ?_⟩
    · refine (hvg z).trans ?_
      have h1 : 8 * cs * Pκ z ≤ 8 * ((t - s) * K0) * (Kc * (a ^ 3)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcsK (by norm_num)) (hPκb z) (hPκ0 z)
          (by positivity)
      refine h1.trans ?_
      have e : 8 * ((t - s) * K0) * (Kc * (a ^ 3)⁻¹) = Cg * (t - s) * (a ^ 3)⁻¹ := by
        simp only [hCg, hKc]; ring
      rw [e]
      have hq : 0 ≤ (t - s) * (a ^ 3)⁻¹ := by positivity
      have hle : Cg ≤ Cg * (1 + CI) + C3 := by
        have : 0 ≤ Cg * CI := by positivity
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hle hq]
    · obtain ⟨η', hη'm, hη'0, hη'C, hη'i, hη'mass, hη'id, -⟩ :=
        hσ P Bm hBm ν hν E DE hE hM s t hs0 hst ht.2
      obtain ⟨hκi, hκI⟩ := hCI a ha ha1 x η' hη'i hη'0 hη'mass.le (Eventually.of_forall hη'C)
      have hκη : Integrable (fun y => η' y * κ' y) := by
        have := hκi.const_mul Kc
        refine this.congr (Eventually.of_forall fun y => ?_)
        simp only [hκ']; ring
      obtain ⟨hint1, hval⟩ := hη'id κ' hκc.measurable hκ0 hκη
      have hI : ∫ y, η' y * κ' y ≤ Kc * (CI * Real.log (2 / a)) := by
        have e : ∫ y, η' y * κ' y = Kc * ∫ y, gradMajorant a x y * η' y := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hκ']; ring)
        rw [e]; exact mul_le_mul_of_nonneg_left hκI hCk0
      have hnn : ∀ z, 0 ≤ (8 * cs) * (presWeight z * Pκ z) := fun z => by
        have := presWeight_nonneg z; have := hPκ0 z; positivity
      have hmono : ∫⁻ z, ENNReal.ofReal (velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z *
            presWeight z) ≤ ∫⁻ z, ENNReal.ofReal ((8 * cs) * (presWeight z * Pκ z)) := by
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
        calc velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z * presWeight z
            ≤ 8 * cs * Pκ z * presWeight z :=
              mul_le_mul_of_nonneg_right (hvg z) (presWeight_nonneg z)
          _ = _ := by ring
      refine hmono.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hint1.const_mul _) (Eventually.of_forall hnn)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      have hv : ∫ z, presWeight z * Pκ z = ∫ y, η' y * κ' y := hval
      rw [hv]
      have hI0 : 0 ≤ ∫ y, η' y * κ' y := integral_nonneg fun y => mul_nonneg (hη'0 y) (hκ0 y)
      have h1 : 8 * cs * ∫ y, η' y * κ' y ≤
          8 * ((t - s) * K0) * (Kc * (CI * Real.log (2 / a))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcsK (by norm_num)) hI hI0 (by positivity)
      refine h1.trans ?_
      have e : 8 * ((t - s) * K0) * (Kc * (CI * Real.log (2 / a))) =
          Cg * CI * (t - s) * Real.log (2 / a) := by
        simp only [hCg, hKc]; ring
      rw [e]
      have hle : Cg * CI ≤ Cg * (1 + CI) + C3 := by nlinarith
      have hq : 0 ≤ (t - s) * Real.log (2 / a) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hle hq]
  · -- `∫ |u(0)|² f₀ ≤ C / a`
    have ht0 : 0 ≤ t := ht.1
    obtain ⟨η, hηm, hη0, hηC, hηi, hη1, -, hηb⟩ :=
      hη hf₀ hcf hRf P Bm hBm ν hν E DE hE hM 0 t le_rfl ht0 ht.2
    obtain ⟨⟨-, -⟩, ⟨hi2, hv2⟩, -⟩ := hC3 a ha ha1 x ℓ η hηi hη0 hη1.le (Eventually.of_forall hηC)
    have hf₀i : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
    set u0 := presTransition P Bm ν E 0 t (testH χ a x ℓ) with hu0
    have hh2m : Measurable (fun y => |g y| ^ 2) := (hgc.abs.pow 2).measurable
    have hh2b : ∀ y, |(|g y| ^ 2)| ≤ (Ch * (a ^ 2)⁻¹) ^ 2 := fun y => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb y) 2
    have hηh : Integrable (fun y => η y * |g y| ^ 2) := by
      refine hi2.congr (Eventually.of_forall fun y => ?_)
      simp only [hgdef]; ring
    obtain ⟨hi3, hv3⟩ := (hηb (fun y => |g y| ^ 2) _ hh2m hh2b)
    -- Jensen
    have hjen : ∀ z, |u0 z| ^ 2 ≤ presTransition P Bm ν E 0 t (fun z => |g z.pos| ^ 2) z := by
      intro z
      have hint : Integrable (fun ω => testH χ a x ℓ (presFlow E (noisePath Bm ν ω) 0 z t)) P :=
        Integrable.mono' (integrable_const (Ch * (a ^ 2)⁻¹))
          (aestronglyMeasurable_presFlow hEL hBm.1 hBm.ae_continuous
            (hgc.comp continuous_pos) 0 t z)
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb _)
      have hint2 : Integrable (fun ω => testH χ a x ℓ (presFlow E (noisePath Bm ν ω) 0 z t) ^ 2) P :=
        Integrable.mono' (integrable_const ((Ch * (a ^ 2)⁻¹) ^ 2))
          ((aestronglyMeasurable_presFlow hEL hBm.1 hBm.ae_continuous
            (hgc.comp continuous_pos) 0 t z).pow 2)
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hgb _) 2)
      have := sq_integral_le_integral_sq' hint hint2
      rw [← sq_abs] at this
      simpa [hu0, presTransition, sq_abs, testH, hgdef] using this
    have hu0c : Continuous u0 := by
      rw [continuous_iff_continuousAt]
      intro z
      obtain ⟨D, hD⟩ := hDex 0 z ht0
      exact hD.continuousAt
    have hu0b : ∀ z, |u0 z| ≤ Ch * (a ^ 2)⁻¹ := fun z => by
      have := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun ω => testH χ a x ℓ (presFlow E (noisePath Bm ν ω) 0 z t))
        (C := Ch * (a ^ 2)⁻¹)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb _)
      simpa [hu0, presTransition] using this
    have hint0 : Integrable (fun z => |u0 z| ^ 2 * f₀ z) := by
      refine Integrable.mono' (hf₀i.norm.const_mul ((Ch * (a ^ 2)⁻¹) ^ 2))
        ((hu0c.abs.pow 2).mul hf₀.2.1.continuous).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hu0b z) 2)
        (norm_nonneg _) |>.trans_eq (by ring)
    refine ⟨hint0, ?_⟩
    calc ∫ z, |u0 z| ^ 2 * f₀ z ≤
          ∫ z, f₀ z * presTransition P Bm ν E 0 t (fun z => |g z.pos| ^ 2) z := by
          refine integral_mono hint0 hi3 fun z => ?_
          have := mul_le_mul_of_nonneg_right (hjen z) (hf₀.1 z)
          linarith
      _ = ∫ y, η y * |g y| ^ 2 := hv3
      _ = ∫ y, |g y| ^ 2 * η y := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_); ring
      _ ≤ C3 / a := hv2
      _ ≤ (Cg * (1 + CI) + C3) / a := by
          gcongr
          have : 0 ≤ Cg * (1 + CI) := by positivity
          linarith

set_option maxHeartbeats 1600000 in
/-- **Weighted `L^{q'}(σ)` bounds for the cube test, f₀-uniform** (the corresponding source passage): `C` depends only on
`T, R, c, χ, M, B` and is the same for every `q > 1`. -/
theorem cube_prescribed_flow_lq_bounds_unif {T : ℝ} (R c : ℝ)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3), ∀ s ∈ Icc 0 t,
        ∀ q : ℝ, 1 < q →
          (∫⁻ z, ENNReal.ofReal (velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z ^
              (q / (q - 1)) * presWeight z)) ^ (1 / (q / (q - 1))) ≤
            ENNReal.ofReal (C * (t - s) * a ^ (-3 / q) * Real.log (2 / a)) ∧
          (∫⁻ z, ENNReal.ofReal ((velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) z ^ 2) ^
              (q / (q - 1)) * presWeight z)) ^ (1 / (q / (q - 1))) ≤
            ENNReal.ofReal (C * (t - s) ^ 2 * a ^ (-3 - 3 / q) * Real.log (2 / a)) := by
  obtain ⟨C0, hC00, hC0⟩ := cube_prescribed_flow_bounds_unif.{u} (T := T) R c hχ M B hB
  refine ⟨2 * C0 + 2 * C0 ^ 2, by positivity, ?_⟩
  intro f₀ hf₀ hcf hRf Ω _ P _ Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ s hs q hq
  obtain ⟨hs', -⟩ := hC0 hf₀ hcf hRf P Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ
  obtain ⟨hsup, hnn, hL1⟩ := hs' s hs
  set F := velGrad (presTransition P Bm ν E s t (testH χ a x ℓ)) with hF
  have hts : 0 ≤ t - s := by linarith [hs.2]
  have hlog : (1 : ℝ) / 2 ≤ Real.log (2 / a) := by
    have h2 : Real.log 2 ≤ Real.log (2 / a) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ha]; linarith)
    have := Real.log_two_gt_d9
    linarith
  have hlog0 : 0 ≤ Real.log (2 / a) := by linarith
  have hq0 : 0 < q - 1 := by linarith
  set p : ℝ := q / (q - 1) with hpdef
  have hp : 1 ≤ p := by rw [hpdef, one_le_div hq0]; linarith
  have hp0 : 0 < p := by linarith
  have hpinv : 1 / p = 1 - 1 / q := by rw [hpdef]; field_simp
  have hq : 0 ≤ t - s := hts
  have hu : 0 ≤ (a ^ 3)⁻¹ := by positivity
  have hθ0 : 0 ≤ 1 / p := by positivity
  have hθ1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hLθ := rpow_le_two_mul_of_half_le hlog hθ0 hθ1
  have hS0 : 0 ≤ C0 * (t - s) * (a ^ 3)⁻¹ := by positivity
  have hI0 : 0 ≤ C0 * (t - s) * Real.log (2 / a) := by positivity
  have hra : 0 ≤ a ^ (-3 * (1 - 1 / p)) := Real.rpow_nonneg ha.le _
  have hexp1 : -3 * (1 - 1 / p) = -3 / q := by rw [hpinv]; ring
  have hexp2 : -3 * (2 - 1 / p) = -3 - 3 / q := by rw [hpinv]; ring
  constructor
  · have h1 := lp_of_sup_of_l1 (F := F) (σ := presWeight) hnn (fun z => presWeight_nonneg z)
      (S := C0 * (t - s) * (a ^ 3)⁻¹) (I := C0 * (t - s) * Real.log (2 / a)) hsup hI0 hL1 hp
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e := interp_value (c := C0) (q := t - s) (u := (a ^ 3)⁻¹) (L := Real.log (2 / a))
      hC00 hq hu hlog0 hp
    rw [show C0 * (t - s) * (a ^ 3)⁻¹ = C0 * (t - s) * (a ^ 3)⁻¹ by ring, e,
      inv_pow_three_rpow ha, hexp1]
    have hcq : 0 ≤ C0 * (t - s) := mul_nonneg hC00 hq
    have hr : 0 ≤ C0 * (t - s) * a ^ (-3 / q) := by rw [← hexp1]; positivity
    calc C0 * (t - s) * a ^ (-3 / q) * Real.log (2 / a) ^ (1 / p)
        ≤ C0 * (t - s) * a ^ (-3 / q) * (2 * Real.log (2 / a)) :=
          mul_le_mul_of_nonneg_left hLθ hr
      _ = (2 * C0) * (t - s) * a ^ (-3 / q) * Real.log (2 / a) := by ring
      _ ≤ (2 * C0 + 2 * C0 ^ 2) * (t - s) * a ^ (-3 / q) * Real.log (2 / a) := by
          have : 0 ≤ (t - s) * a ^ (-3 / q) * Real.log (2 / a) := by
            rw [← hexp1]; positivity
          nlinarith [mul_nonneg (sq_nonneg C0) this]
  · -- `F² ≤ S²` and `∫ F² σ ≤ S ∫ F σ`
    set S := C0 * (t - s) * (a ^ 3)⁻¹ with hSdef
    set I := C0 * (t - s) * Real.log (2 / a) with hIdef
    have hF2nn : ∀ z, 0 ≤ F z ^ 2 := fun z => sq_nonneg _
    have hF2S : ∀ z, F z ^ 2 ≤ S ^ 2 := fun z =>
      pow_le_pow_left₀ (hnn z) (hsup z) 2
    have hI2 : ∫⁻ z, ENNReal.ofReal (F z ^ 2 * presWeight z) ≤ ENNReal.ofReal (S * I) := by
      rw [ENNReal.ofReal_mul hS0]
      calc ∫⁻ z, ENNReal.ofReal (F z ^ 2 * presWeight z)
          ≤ ∫⁻ z, ENNReal.ofReal S * ENNReal.ofReal (F z * presWeight z) := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_mul hS0]
            refine ENNReal.ofReal_le_ofReal ?_
            have := presWeight_nonneg z
            calc F z ^ 2 * presWeight z = F z * (F z * presWeight z) := by ring
              _ ≤ S * (F z * presWeight z) :=
                mul_le_mul_of_nonneg_right (hsup z) (mul_nonneg (hnn z) this)
        _ = ENNReal.ofReal S * ∫⁻ z, ENNReal.ofReal (F z * presWeight z) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal S * ENNReal.ofReal I := mul_le_mul_right hL1 _
    have h1 := lp_of_sup_of_l1 (F := fun z => F z ^ 2) (σ := presWeight) hF2nn
      (fun z => presWeight_nonneg z) (S := S ^ 2) (I := S * I) hF2S (by positivity) hI2 hp
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e := interp_value_sq (c := C0) (q := t - s) (u := (a ^ 3)⁻¹) (L := Real.log (2 / a))
      hC00 hq hu hlog0 hp
    have e' : ((S ^ 2) ^ (p - 1) * (S * I)) ^ (1 / p) =
        (C0 * (t - s)) ^ 2 * (a ^ 3)⁻¹ ^ (2 - 1 / p) * Real.log (2 / a) ^ (1 / p) := by
      rw [← e]
    rw [e', inv_pow_three_rpow ha, hexp2]
    have hr : 0 ≤ a ^ (-3 - 3 / q) := Real.rpow_nonneg ha.le _
    have hr0 : 0 ≤ (t - s) ^ 2 * a ^ (-3 - 3 / q) := by positivity
    calc (C0 * (t - s)) ^ 2 * a ^ (-3 - 3 / q) * Real.log (2 / a) ^ (1 / p)
        = C0 ^ 2 * ((t - s) ^ 2 * a ^ (-3 - 3 / q)) * Real.log (2 / a) ^ (1 / p) := by ring
      _ ≤ C0 ^ 2 * ((t - s) ^ 2 * a ^ (-3 - 3 / q)) * (2 * Real.log (2 / a)) :=
          mul_le_mul_of_nonneg_left hLθ (by positivity)
      _ ≤ (2 * C0 + 2 * C0 ^ 2) * (t - s) ^ 2 * a ^ (-3 - 3 / q) * Real.log (2 / a) := by
          nlinarith [mul_nonneg (mul_nonneg hC00 hr0) hlog0, mul_nonneg (sq_nonneg C0) (mul_nonneg hr0 hlog0)]

end TerminalFieldCoulomb.Cube
