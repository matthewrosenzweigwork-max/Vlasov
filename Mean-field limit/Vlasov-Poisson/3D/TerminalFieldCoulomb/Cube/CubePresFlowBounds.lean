import Mathlib
import TerminalFieldCoulomb.Prescribed.PresProp

/-!
# Prescribed-flow bounds for the cube test `u(s) = P_{s,t} h` (A79 step 5a; the corresponding source passage)

For `h(y) = K_a^ℓ(x - y)` (`testH`) and `u(s) = presTransition P Bm ν E s t (testH χ a x ℓ)`,
`τ = t - s`: `‖∇_v u(s)‖_∞ ≤ C τ a⁻³`, `∫ |∇_v u(s)| σ ≤ C τ log(2/a)` and
`∫ |u(0)|² f₀ ≤ C/a`, with `C` chosen before `Ω, P, Bm, ν, E, a, t, x, ℓ, s`
(it depends on `T`, `f₀`, the mollifier and the field bounds `M`, `B` only).
The field `E` is any `C¹`-in-space field with `‖E‖ ≤ M`, `‖DE‖ ≤ B`; hence the statement applies
both to the limit field `clampField 1 f T` and to every spatial mollification `E_ρ`
(`vpField_mollify_C2`), with the same `C`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- Jensen for a probability measure: `(∫ g)² ≤ ∫ g²`. -/
theorem sq_integral_le_integral_sq' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Integrable g P) (hg2 : Integrable (fun ω => g ω ^ 2) P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
  set m := ∫ ω, g ω ∂P with hm
  have h1 : Integrable (fun ω => (g ω - m) ^ 2) P := by
    have : (fun ω => (g ω - m) ^ 2) = fun ω => g ω ^ 2 - 2 * m * g ω + m ^ 2 := by
      funext ω; ring
    rw [this]
    exact (hg2.sub (hg.const_mul _)).add (integrable_const _)
  have h2 : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h3 : ∫ ω, (g ω - m) ^ 2 ∂P = ∫ ω, g ω ^ 2 ∂P - m ^ 2 := by
    have : (fun ω => (g ω - m) ^ 2) = fun ω => g ω ^ 2 - 2 * m * g ω + m ^ 2 := by
      funext ω; ring
    rw [this, integral_add (f := fun ω => g ω ^ 2 - 2 * m * g ω) (g := fun _ => m ^ 2)
      (hg2.sub (hg.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => g ω ^ 2) (g := fun ω => 2 * m * g ω) hg2 (hg.const_mul _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hm]; ring
  linarith

set_option maxHeartbeats 1600000 in
/-- **Prescribed-flow bounds for the cube test** (the corresponding source passage, first display): `C` depends only on
`T`, `f₀`, `χ`, `M`, `B`. -/
theorem cube_prescribed_flow_bounds {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
  obtain ⟨Cη, hCη0, hη⟩ := pres_flow_volume_initial_bochner.{u} hf₀ T M
  obtain ⟨Cσ, hCσ0, hσ⟩ := pres_flow_volume_weight_bochner.{u} T M
  obtain ⟨CI, hCI0, hCI⟩ := integral_gradMajorant_le (∫ z : Phase, presWeight z) Cσ
  obtain ⟨C3, hC30, hC3⟩ := hχ.pres_kernel_integrals 1 Cη
  set K0 : ℝ := Real.exp ((1 + B) * T) with hK0
  have hK00 : 0 < K0 := Real.exp_pos _
  set Cg : ℝ := 8 * K0 * Ck with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨Cg * (1 + CI) + C3, by positivity, ?_⟩
  intro Ω _ P _ Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ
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
      hη P Bm hBm ν hν E DE hE hM 0 t le_rfl ht0 ht.2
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

end TerminalFieldCoulomb.Cube
