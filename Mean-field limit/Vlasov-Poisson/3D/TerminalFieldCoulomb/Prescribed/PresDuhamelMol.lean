import Mathlib
import TerminalFieldCoulomb.Prescribed.DuhamelDeriv
import TerminalFieldCoulomb.Prescribed.DuhamelHasDeriv
import TerminalFieldCoulomb.Prescribed.GradMajorant
import TerminalFieldCoulomb.Prescribed.PresBochner
import TerminalFieldCoulomb.Prescribed.MollifyVP
import TerminalFieldCoulomb.Prescribed.TestC2

/-! # `pres_duhamel` at a fixed mollification (the corresponding source passage): `|∫ f_t h - ∫ f₀ P^ρ_{0,t} h| ≤ C (ε + ν) log(2/a)`. -/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

universe u

/-- At `s = t` the transition operator is the identity. -/
theorem presTransition_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Bm : ℝ≥0 → Ω → Space} (hB : IsBrownian3 P Bm) (ν : ℝ)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) (t : ℝ) (φ : Phase → ℝ) (z : Phase) :
    presTransition P Bm ν E t t φ z = φ z := by
  unfold presTransition
  have : ∀ᵐ ω ∂P, φ (presFlow E (noisePath Bm ν ω) t z t) = φ z := by
    filter_upwards [hB.ae_continuous] with ω hω
    have hwc : Continuous (noisePath Bm ν ω) := by
      unfold noisePath
      exact (continuous_const (y := Real.sqrt (2 * ν))).smul (hω.comp continuous_real_toNNReal)
    rw [presFlow_self hE hwc]
  rw [integral_congr_ae this]
  simp

set_option maxHeartbeats 1600000 in
/-- **Duhamel bound at a fixed mollification** (the corresponding source passage): `C` depends only on `T`, `f` and the
mollifier `χ`; for every Brownian motion, `ν ∈ [0,1]`, `a ∈ (0,1)`, `t ∈ [0,T]`, centre, component
and every `C¹` compactly supported probability mollifier `ρ` of the field with
`sup |E - E_ρ| ≤ ε`,
`|∫ f_t h - ∫ f₀ P^ρ_{0,t} h| ≤ C (ε + ν) log(2/a)`. -/
theorem duhamel_bound_mollified {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, 0 < a → a < 1 →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (ρ : Space → ℝ), ContDiff ℝ 1 ρ →
        HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 → ∀ ε : ℝ, 0 ≤ ε →
        (∀ r y, ‖clampField 1 f T r y - spaceMollify ρ (clampField 1 f T) r y‖ ≤ ε) →
        |(∫ z, f t z * testH χ a x ℓ z) -
          ∫ z, f₀ z * presTransition P Bm ν (spaceMollify ρ (clampField 1 f T)) 0 t
            (testH χ a x ℓ) z| ≤ C * (ε + ν) * Real.log (2 / a) := by
  obtain ⟨DE, M, B, hM0, hB0, hE0, hM, hBd, heq, hmol⟩ := vpField_mollify_C2 hT hf hfs
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hχ
  obtain ⟨Ck, hCk0, hCk⟩ := exists_fderiv_le_gradMajorant hχ
  obtain ⟨Cη, hCη0, hη⟩ := pres_flow_volume_majorant_bochner.{u} hf hfs T M
  obtain ⟨CI, hCI0, hCI⟩ := integral_gradMajorant_le Cη Cη
  set K0 : ℝ := T * Real.exp ((1 + B) * T) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨3 * (8 * K0 * (Ck * CI)) * T, by positivity, ?_⟩
  intro Ω _ P _ Bm hBm ν hν a ha ha1 t ht x ℓ ρ hρ hρc hρ0 hρ1 ε hε hεb
  obtain ⟨hρE, hρM, hρB, hD2, hD2c, hD2B⟩ := hmol ρ hρ hρc hρ0 hρ1
  have hlog0 : 0 ≤ Real.log (2 / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have hRHS0 : 0 ≤ 3 * (8 * K0 * (Ck * CI)) * T * (ε + ν) * Real.log (2 / a) := by
    have := hν.1; positivity
  rcases ht.1.eq_or_lt with h0 | hpos
  · -- `t = 0`
    subst h0
    have : ∀ z, presTransition P Bm ν (spaceMollify ρ (clampField 1 f T)) 0 0 (testH χ a x ℓ) z =
        testH χ a x ℓ z := fun z => presTransition_self hBm ν hρE.toIsLipSpaceField 0 _ z
    simp only [this, hf.2.1, sub_self, abs_zero]
    exact hRHS0
  · set E' := spaceMollify ρ (clampField 1 f T) with hE'
    obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
    obtain ⟨Du, D2u, hder, hcont, hhas⟩ := duhamel_hasDerivAt.{u} hT hf hfs (B := B)
      (B₂ := B * ∫ y, ‖fderiv ℝ ρ y‖) (A₀ := Ch * (a ^ 2)⁻¹) (A₁ := Ch * (a ^ 3)⁻¹)
      (A₂ := Ch * (a ^ 4)⁻¹) (M := M) hB0 P Bm hBm ν hν.1 hρE hD2 hD2c hρM hρB hD2B
      (testH χ a x ℓ) hCh2 hb0 hb1 hb2 t hpos ht.2
    set Fn : ℝ → ℝ := fun r => ∫ z, f r z * presTransition P Bm ν E' r t (testH χ a x ℓ) z
      with hFn
    set G : ℝ → ℝ := fun r => (∫ z, f r z * Du r z (phase 0 (coulombField f r z.pos - E' r z.pos))) +
      ν * ∑ i, ∫ z, fderiv ℝ (f r) z (velE i) * Du r z (velE i) with hG
    obtain ⟨c, hc, hcG⟩ := exists_hasDerivAt_eq_slope Fn G hpos hcont hhas
    have hFt : Fn t = ∫ z, f t z * testH χ a x ℓ z := by
      simp only [hFn, presTransition_self hBm ν hρE.toIsLipSpaceField]
    have hF0 : Fn 0 = ∫ z, f₀ z * presTransition P Bm ν E' 0 t (testH χ a x ℓ) z := by
      simp only [hFn, hf.2.1]
    have hbound : ∀ r ∈ Ioo 0 t, |G r| ≤ (ε + 3 * ν) * (8 * K0 * (Ck * CI) * Real.log (2 / a)) := by
      intro r hr
      have hrI : r ∈ Icc 0 t := Ioo_subset_Icc_self hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans ht.2⟩
      obtain ⟨η, hηm, hη0, hηC, hηi, hηmass, hηid, -⟩ :=
        hη P Bm hBm ν hν E' (spaceMollifyDeriv ρ DE) hρE hρM r t hr.1.le hr.2.le ht.2
      obtain ⟨hκi, hκb⟩ := hCI a ha ha1 x η hηi hη0 hηmass (Eventually.of_forall hηC)
      set κ' : Space → ℝ := fun y => Ck * gradMajorant a x y with hκ'
      have hκc : Continuous κ' := continuous_const.mul (continuous_gradMajorant ha x)
      have hκ0 : ∀ y, 0 ≤ κ' y := fun y => mul_nonneg hCk0 (gradMajorant_nonneg ha x y)
      obtain ⟨hint, hval⟩ := hηid κ' hκc.measurable hκ0
        (by simpa [hκ', mul_comm, mul_left_comm] using hκi.const_mul Ck)
      set Pκ : Phase → ℝ := fun z => presTransition P Bm ν E' r t (fun z => κ' z.pos) z with hPκ
      have hPκ0 : ∀ z, 0 ≤ Pκ z := fun z => integral_nonneg fun ω => hκ0 _
      have hIval : ∫ y, η y * κ' y ≤ Ck * (CI * Real.log (2 / a)) := by
        have : ∫ y, η y * κ' y = Ck * ∫ y, gradMajorant a x y * η y := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hκ']; ring)
        rw [this]
        exact mul_le_mul_of_nonneg_left hκb hCk0
      -- velocity derivative bound
      have hcr : (t - r) * Real.exp ((1 + B) * (t - r)) ≤ K0 := by
        have h1 : t - r ≤ T := by linarith [hr.1, ht.2]
        have h2 : Real.exp ((1 + B) * (t - r)) ≤ Real.exp ((1 + B) * T) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 (by linarith))
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith [ht.2, hT])
      have hDu : ∀ (z : Phase) (w : Space), |Du r z (velIn w)| ≤ 8 * K0 * ‖w‖ * Pκ z := by
        intro z w
        have hd := (hder r hrI z).1
        have key := norm_fderiv_velIn_le (g := kernelComponent χ a x ℓ) hBm ν hρE hB0 hρB
          (A := Ch * (a ^ 2)⁻¹) (hχ.contDiff_kernelComponent ha x ℓ |>.of_le (by simp))
          (fun y => hb0 (phase y 0)) (κ := κ') (K := Ck * (a ^ 3)⁻¹) hκc hκ0
          (fun y => mul_le_mul_of_nonneg_left (gradMajorant_le ha x y) hCk0)
          (fun y => hCk a ha x ℓ y) (r := a / 2) (Λ := 8) (by positivity) (by norm_num)
          (fun y y' h => by
            have := gradMajorant_doubling ha x h
            simp only [hκ']
            nlinarith [mul_le_mul_of_nonneg_left this hCk0])
          hr.2.le z hd w
        refine key.trans ?_
        have h8 : 8 * ((t - r) * Real.exp ((1 + B) * (t - r))) ≤ 8 * K0 := by linarith
        calc 8 * ((t - r) * Real.exp ((1 + B) * (t - r))) * ‖w‖ * Pκ z ≤ 8 * K0 * ‖w‖ * Pκ z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (norm_nonneg _))
                (hPκ0 z)
          _ = _ := rfl
      -- the majorant
      have hvm1 : ∀ z, |f r z| ≤ velMajorant f r z := fun z => by
        unfold velMajorant; linarith [norm_nonneg (fderiv ℝ (fun v => f r (phase z.pos v)) z.vel)]
      have hfC1 : ContDiff ℝ 1 (f r) := Analytic.contDiff_slice hf.1 hr.1.le
      have hvm2 : ∀ (z : Phase) (i : Fin 3), |fderiv ℝ (f r) z (velE i)| ≤ velMajorant f r z := by
        intro z i
        have hz : phase z.pos z.vel = z := rfl
        have hfd : HasFDerivAt (f r) (fderiv ℝ (f r) z) (phase z.pos z.vel) := by
          rw [hz]; exact ((hfC1.differentiable one_ne_zero) z).hasFDerivAt
        have h1 := hfd.comp z.vel (Analytic.hasFDerivAt_phase_snd z.pos z.vel)
        have h2 : fderiv ℝ (fun v => f r (phase z.pos v)) z.vel =
            (fderiv ℝ (f r) z).comp Analytic.phaseDv := by
          exact h1.fderiv
        have h3 : fderiv ℝ (f r) z (velE i) =
            fderiv ℝ (fun v => f r (phase z.pos v)) z.vel (EuclideanSpace.single i (1 : ℝ)) := by
          rw [h2]; rfl
        rw [h3, ← Real.norm_eq_abs]
        refine ((fderiv ℝ (fun v => f r (phase z.pos v)) z.vel).le_opNorm _).trans ?_
        have hs : ‖(EuclideanSpace.single i (1 : ℝ) : Space)‖ = 1 := by simp
        unfold velMajorant
        rw [hs, mul_one]
        linarith [abs_nonneg (f r z)]
      have hIint : Integrable (fun z => velMajorant f r z * Pκ z) := hint
      set Iv : ℝ := ∫ z, velMajorant f r z * Pκ z with hIv
      have hI0 : 0 ≤ Iv := by
        refine integral_nonneg fun z => mul_nonneg ?_ (hPκ0 z)
        exact (abs_nonneg _).trans (hvm1 z)
      have hI : Iv ≤ Ck * (CI * Real.log (2 / a)) := by
        rw [hval]; exact hIval
      -- term 1
      have hT1 : |∫ z, f r z * Du r z (phase 0 (coulombField f r z.pos - E' r z.pos))| ≤
          ε * (8 * K0) * Iv := by
        have hle : ∀ z, ‖f r z * Du r z (phase 0 (coulombField f r z.pos - E' r z.pos))‖ ≤
            ε * (8 * K0) * (velMajorant f r z * Pκ z) := fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have hw : ‖coulombField f r z.pos - E' r z.pos‖ ≤ ε := by
            have := hεb r z.pos
            rwa [clampField_of_mem hrT, one_smul] at this
          have h1 := hDu z (coulombField f r z.pos - E' r z.pos)
          have h2 : 8 * K0 * ‖coulombField f r z.pos - E' r z.pos‖ * Pκ z ≤ 8 * K0 * ε * Pκ z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (hPκ0 z)
          have h3 : |f r z| ≤ velMajorant f r z := hvm1 z
          calc |f r z| * |Du r z (phase 0 (coulombField f r z.pos - E' r z.pos))|
              ≤ velMajorant f r z * (8 * K0 * ε * Pκ z) :=
                mul_le_mul h3 (h1.trans h2) (abs_nonneg _) ((abs_nonneg _).trans h3)
            _ = ε * (8 * K0) * (velMajorant f r z * Pκ z) := by ring
        have := norm_integral_le_of_norm_le (hIint.const_mul (ε * (8 * K0)))
          (Eventually.of_forall hle)
        rw [integral_const_mul] at this
        simpa [Real.norm_eq_abs] using this
      -- term 2
      have hT2 : ∀ i : Fin 3, |∫ z, fderiv ℝ (f r) z (velE i) * Du r z (velE i)| ≤
          8 * K0 * Iv := fun i => by
        have hle : ∀ z, ‖fderiv ℝ (f r) z (velE i) * Du r z (velE i)‖ ≤
            (8 * K0) * (velMajorant f r z * Pκ z) := fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := hDu z (EuclideanSpace.single i (1 : ℝ))
          have hs : ‖(EuclideanSpace.single i (1 : ℝ) : Space)‖ = 1 := by simp
          rw [hs, mul_one] at h1
          have h3 := hvm2 z i
          calc |fderiv ℝ (f r) z (velE i)| * |Du r z (velE i)|
              ≤ velMajorant f r z * (8 * K0 * Pκ z) :=
                mul_le_mul h3 h1 (abs_nonneg _) ((abs_nonneg _).trans h3)
            _ = (8 * K0) * (velMajorant f r z * Pκ z) := by ring
        have := norm_integral_le_of_norm_le (hIint.const_mul (8 * K0)) (Eventually.of_forall hle)
        rw [integral_const_mul] at this
        simpa [Real.norm_eq_abs] using this
      have hsum : |ν * ∑ i, ∫ z, fderiv ℝ (f r) z (velE i) * Du r z (velE i)| ≤
          ν * (3 * (8 * K0 * Iv)) := by
        rw [abs_mul, abs_of_nonneg hν.1]
        refine mul_le_mul_of_nonneg_left ?_ hν.1
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin 3, |∫ z, fderiv ℝ (f r) z (velE i) * Du r z (velE i)|
            ≤ ∑ _i : Fin 3, 8 * K0 * Iv :=
              Finset.sum_le_sum fun i _ => hT2 i
          _ = 3 * (8 * K0 * Iv) := by simp
      have hfin : |G r| ≤ ε * (8 * K0) * Iv +
          ν * (3 * (8 * K0 * Iv)) :=
        (abs_add_le _ _).trans (add_le_add hT1 hsum)
      refine hfin.trans ?_
      have hK8 : 0 ≤ 8 * K0 := by positivity
      calc ε * (8 * K0) * Iv +
            ν * (3 * (8 * K0 * Iv))
          = (ε + 3 * ν) * (8 * K0 * Iv) := by ring
        _ ≤ (ε + 3 * ν) * (8 * K0 * (Ck * (CI * Real.log (2 / a)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hK8)
              (by linarith [hν.1])
        _ = _ := by ring
    have hGc := hbound c hc
    have hdiff : Fn t - Fn 0 = G c * t := by
      rw [hcG]; field_simp; ring
    rw [← hFt, ← hF0, hdiff, abs_mul, abs_of_pos hpos]
    set Q := 8 * K0 * (Ck * CI) * Real.log (2 / a) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hT' : t ≤ T := ht.2
    have h1 : |G c| * t ≤ ((ε + 3 * ν) * Q) * T :=
      mul_le_mul hGc hT' hpos.le (by have := hν.1; positivity)
    have h2 : ((ε + 3 * ν) * Q) * T ≤ (3 * (ε + ν) * Q) * T := by
      have := hν.1
      have : (ε + 3 * ν) * Q ≤ 3 * (ε + ν) * Q :=
        mul_le_mul_of_nonneg_right (by linarith) hQ0
      exact mul_le_mul_of_nonneg_right this (by linarith [hpos.le, ht.2, hT])
    calc |G c| * t ≤ (3 * (ε + ν) * Q) * T := h1.trans h2
      _ = 3 * (8 * K0 * (Ck * CI)) * T * (ε + ν) * Real.log (2 / a) := by rw [hQ]; ring

end TerminalFieldCoulomb.Prescribed
