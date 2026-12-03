import Mathlib
import TerminalFieldCoulomb.Prescribed.PresGradient
import TerminalFieldCoulomb.Prescribed.PresNormalizer
import TerminalFieldCoulomb.Prescribed.DuhamelDeriv
import TerminalFieldCoulomb.Prescribed.GradMajorant

/-!
# `prop_prescribed`, second half: bounds on `w` and `∇_v w` (the corresponding source passage, the corresponding source passage)

For fields `E` that are `C¹` in space with `‖E‖ ≤ M`, `‖DE‖ ≤ B` (the prescribed field
`clampField 1 f T` and every spatial mollification of it, with `M, B` independent of the
mollification: `vpField_mollify_C2`), the normalized test `w = P_{s,t} e^{d h} / Z` satisfies
`C⁻¹ ≤ w ≤ C`, `‖∇_v w(s)‖_∞ ≤ C |d| (t - s) a⁻³` and
`∫ ‖∇_v w(s)‖ σ ≤ C |d| (t - s) log(2/a)` (the `p = 1` case of `reference:gradient`), with `C`
chosen before `(Ω, P, B, ν, a, t, x, ℓ, d, E)`, and `σ = presWeight = (1 + |z|²)⁻⁸`.
The first-variation estimate `norm_fderiv_velIn_le` with `φ = e^{dh}` supplies the pointwise bound.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

universe u

/-- The velocity gradient norm `|∇_v F|(z)`, `z = (y, v)`: the norm of the derivative of
`v ↦ F(y, v)` at `v`. -/
noncomputable def velGrad (F : Phase → ℝ) (z : Phase) : ℝ :=
  ‖fderiv ℝ (fun v => F (phase z.pos v)) z.vel‖

set_option maxHeartbeats 1600000 in
theorem pres_w_estimates {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ),
      |d| * (a ^ 2)⁻¹ ≤ 1 → ∀ s ∈ Icc 0 t,
        (∀ z, C⁻¹ ≤ testW P Bm ν E f₀ χ a x ℓ d t s z ∧ testW P Bm ν E f₀ χ a x ℓ d t s z ≤ C) ∧
        (∀ z, velGrad (testW P Bm ν E f₀ χ a x ℓ d t s) z ≤ C * |d| * (t - s) * (a ^ 3)⁻¹) ∧
        (∀ z, 0 ≤ velGrad (testW P Bm ν E f₀ χ a x ℓ d t s) z) ∧
        ∫⁻ z, ENNReal.ofReal (velGrad (testW P Bm ν E f₀ χ a x ℓ d t s) z * presWeight z) ≤
          ENNReal.ofReal (C * |d| * (t - s) * Real.log (2 / a)) := by
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hχ
  obtain ⟨Ce, hCe0, hCe⟩ := expTestH_C2 hχ
  obtain ⟨Ck, hCk0, hCk⟩ := exists_fderiv_le_gradMajorant hχ
  obtain ⟨Cη, hCη0, hη⟩ := pres_flow_volume_initial_bochner.{u} hf₀ T M
  obtain ⟨Cσ, hCσ0, hσ⟩ := pres_flow_volume_weight_bochner.{u} T M
  obtain ⟨CI, hCI0, hCI⟩ := integral_gradMajorant_le (∫ z : Phase, presWeight z) Cσ
  set K0 : ℝ := Real.exp ((1 + B) * T) with hK0
  have hK00 : 0 < K0 := Real.exp_pos _
  set Cg : ℝ := 8 * Real.exp (2 * Ch) * K0 * Ck with hCg
  have hCg0 : 0 ≤ Cg := by have := Real.exp_pos (2 * Ch); positivity
  refine ⟨Real.exp (2 * Ch) + Cg * (1 + CI), ?_, ?_⟩
  · have := Real.one_le_exp (by positivity : 0 ≤ 2 * Ch)
    have : 0 ≤ Cg * (1 + CI) := by positivity
    linarith
  intro Ω _ P _ Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht x ℓ d hd s hs
  have hEL := hE.toIsLipSpaceField
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  set h := kernelComponent χ a x ℓ with hh
  have hhc : Continuous h := (hχ.contDiff_kernelComponent ha x ℓ).continuous
  have hdc : |d| * (Ch * (a ^ 2)⁻¹) ≤ Ch := by
    calc |d| * (Ch * (a ^ 2)⁻¹) = Ch * (|d| * (a ^ 2)⁻¹) := by ring
      _ ≤ Ch * 1 := mul_le_mul_of_nonneg_left hd hCh0
      _ = Ch := mul_one _
  have hbd : ∀ y, |h y| ≤ Ch * (a ^ 2)⁻¹ := fun y => hb0 (phase y 0)
  set g : Space → ℝ := fun y => Real.exp (d * h y) with hg
  have hgc : Continuous g := Real.continuous_exp.comp (continuous_const.mul hhc)
  have hgb : ∀ y, |g y| ≤ Real.exp Ch := fun y => by
    simp only [hg]
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    calc d * h y ≤ |d * h y| := le_abs_self _
      _ = |d| * |h y| := abs_mul _ _
      _ ≤ |d| * (Ch * (a ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (hbd y) (abs_nonneg d)
      _ ≤ Ch := hdc
  have hglo : ∀ y, Real.exp (-Ch) ≤ g y := fun y => by
    simp only [hg]
    refine Real.exp_le_exp.2 ?_
    have h1 : |d| * |h y| ≤ Ch := (mul_le_mul_of_nonneg_left (hbd y) (abs_nonneg d)).trans hdc
    have := abs_mul d (h y)
    linarith [neg_abs_le (d * h y)]
  set φ : Phase → ℝ := fun z => g z.pos with hφ
  have hφc : Continuous φ := hgc.comp continuous_pos
  -- the transition function is pinched between `e^{-Ch}` and `e^{Ch}`
  have hint : ∀ s' z, Integrable (fun ω => φ (presFlow E (noisePath Bm ν ω) s' z t)) P :=
    fun s' z => Integrable.mono' (integrable_const (Real.exp Ch))
      (aestronglyMeasurable_presFlow hEL hBm.1 hBm.ae_continuous hφc s' t z)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb _)
  have hPlo : ∀ s' z, Real.exp (-Ch) ≤ presTransition P Bm ν E s' t φ z := fun s' z => by
    have := integral_mono (integrable_const (Real.exp (-Ch))) (hint s' z) fun ω => hglo _
    simpa [presTransition] using this
  have hPhi : ∀ s' z, presTransition P Bm ν E s' t φ z ≤ Real.exp Ch := fun s' z => by
    have := integral_mono (hint s' z) (integrable_const (Real.exp Ch)) fun ω =>
      (le_abs_self _).trans (hgb _)
    simpa [presTransition] using this
  -- the normalizer
  obtain ⟨η, hηm, hη0, hηC, hηi, hη1, -, hηb⟩ := hη P Bm hBm ν hν E DE hE hM 0 t le_rfl ht.1 ht.2
  obtain ⟨hZint, -⟩ := hηb g (Real.exp Ch) hgc.measurable hgb
  have hf₀i : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  have hZ : testZ P Bm ν E f₀ χ a x ℓ d t = ∫ z, f₀ z * presTransition P Bm ν E 0 t φ z := rfl
  have hZlo : Real.exp (-Ch) ≤ testZ P Bm ν E f₀ χ a x ℓ d t := by
    rw [hZ]
    have := integral_mono (hf₀i.const_mul (Real.exp (-Ch))) hZint fun z => by
      nlinarith [mul_le_mul_of_nonneg_left (hPlo 0 z) (hf₀.1 z)]
    rwa [integral_const_mul, hf₀.2.2.2, mul_one] at this
  have hZhi : testZ P Bm ν E f₀ χ a x ℓ d t ≤ Real.exp Ch := by
    rw [hZ]
    have := integral_mono hZint (hf₀i.const_mul (Real.exp Ch)) fun z => by
      nlinarith [mul_le_mul_of_nonneg_left (hPhi 0 z) (hf₀.1 z)]
    rwa [integral_const_mul, hf₀.2.2.2, mul_one] at this
  set Z := testZ P Bm ν E f₀ χ a x ℓ d t with hZdef
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hZlo
  have hwdef : ∀ z, testW P Bm ν E f₀ χ a x ℓ d t s z = presTransition P Bm ν E s t φ z / Z :=
    fun z => rfl
  set C : ℝ := Real.exp (2 * Ch) + Cg * (1 + CI) with hC
  have hCpos : 0 < C := by
    have := Real.exp_pos (2 * Ch); have : 0 ≤ Cg * (1 + CI) := by positivity
    linarith
  have hC1 : Real.exp (2 * Ch) ≤ C := by
    have : 0 ≤ Cg * (1 + CI) := by positivity
    linarith
  have hlog0 : 0 ≤ Real.log (2 / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have hst : s ≤ t := hs.2
  have hs0 : 0 ≤ s := hs.1
  have hts : 0 ≤ t - s := by linarith
  have hd0 := abs_nonneg d
  -- two-sided bound
  have hwlo : ∀ z, Real.exp (-(2 * Ch)) ≤ presTransition P Bm ν E s t φ z / Z := fun z => by
    rw [le_div_iff₀ hZpos]
    calc Real.exp (-(2 * Ch)) * Z ≤ Real.exp (-(2 * Ch)) * Real.exp Ch :=
          mul_le_mul_of_nonneg_left hZhi (Real.exp_pos _).le
      _ = Real.exp (-Ch) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := hPlo s z
  have hwhi : ∀ z, presTransition P Bm ν E s t φ z / Z ≤ Real.exp (2 * Ch) := fun z => by
    rw [div_le_iff₀ hZpos]
    calc presTransition P Bm ν E s t φ z ≤ Real.exp Ch := hPhi s z
      _ = Real.exp (2 * Ch) * Real.exp (-Ch) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * Ch) * Z := mul_le_mul_of_nonneg_left hZlo (Real.exp_pos _).le
  -- the majorant `κ'` of `|∇ e^{dh}|`
  set Kc : ℝ := |d| * Real.exp Ch * Ck with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set κ' : Space → ℝ := fun y => Kc * gradMajorant a x y with hκ'
  have hκc : Continuous κ' := continuous_const.mul (continuous_gradMajorant ha x)
  have hκ0 : ∀ y, 0 ≤ κ' y := fun y => mul_nonneg hKc0 (gradMajorant_nonneg ha x y)
  have hκb : ∀ y, κ' y ≤ Kc * (a ^ 3)⁻¹ := fun y =>
    mul_le_mul_of_nonneg_left (gradMajorant_le ha x y) hKc0
  have hgd : ∀ y, HasFDerivAt g (Real.exp (d * h y) • (d • fderiv ℝ h y)) y := fun y => by
    have hhd : HasFDerivAt h (fderiv ℝ h y) y :=
      (((hχ.contDiff_kernelComponent ha x ℓ).differentiable (by simp)) y).hasFDerivAt
    exact (hhd.const_mul d).exp
  have hgκ : ∀ y, ‖fderiv ℝ g y‖ ≤ κ' y := fun y => by
    rw [(hgd y).fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (d * h y) ≤ Real.exp Ch := by
      have := hgb y
      simpa [hg, abs_of_pos (Real.exp_pos _)] using this
    have h2 := hCk a ha x ℓ y
    calc Real.exp (d * h y) * (|d| * ‖fderiv ℝ h y‖) ≤ Real.exp Ch * (|d| * (Ck * gradMajorant a x y)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hd0) (by positivity) (Real.exp_pos _).le
      _ = κ' y := by simp only [hκ', hKc]; ring
  have hh1 : ContDiff ℝ 1 h := (hχ.contDiff_kernelComponent ha x ℓ).of_le (by simp)
  have hgC1 : ContDiff ℝ 1 g := (contDiff_const.mul hh1).exp
  set cs : ℝ := (t - s) * Real.exp ((1 + B) * (t - s)) with hcs
  have hcs0 : 0 ≤ cs := mul_nonneg hts (Real.exp_pos _).le
  have hcsK : cs ≤ (t - s) * K0 := by
    have h1 : t - s ≤ T := by linarith [ht.2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left h1 (by linarith))) hts
  set Pκ : Phase → ℝ := fun z => presTransition P Bm ν E s t (fun z => κ' z.pos) z with hPκ
  have hPκ0 : ∀ z, 0 ≤ Pκ z := fun z => integral_nonneg fun ω => hκ0 _
  have hPκb : ∀ z, Pκ z ≤ Kc * (a ^ 3)⁻¹ := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => κ' (presFlow E (noisePath Bm ν ω) s z t).pos) (C := Kc * (a ^ 3)⁻¹)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hκ0 _)]; exact hκb _)
    rw [Real.norm_eq_abs] at this
    have h2 := (le_abs_self _).trans this
    simpa [hPκ, presTransition] using h2
  -- differentiability and the velocity derivative bound
  obtain ⟨hφ2, hA0, hA1, -⟩ := hCe a ha x ℓ d
  have hDex : ∀ z, ∃ D : Phase →L[ℝ] ℝ,
      HasFDerivAt (presTransition P Bm ν E s t φ) D z := fun z =>
    hasFDerivAt_presTransition P Bm hBm ν hE hB hDE (φ := φ) (hφ2.of_le (by norm_num)) hA0 hA1 hst z
  have hDu : ∀ (z : Phase) (D : Phase →L[ℝ] ℝ),
      HasFDerivAt (presTransition P Bm ν E s t φ) D z → ∀ w : Space,
      |D (velIn w)| ≤ 8 * cs * ‖w‖ * Pκ z := fun z D hD w =>
    norm_fderiv_velIn_le (g := g) hBm ν hE hB hDE (A := Real.exp Ch) hgC1 hgb (κ := κ')
      (K := Kc * (a ^ 3)⁻¹) hκc hκ0 hκb hgκ (r := a / 2) (Λ := 8) (by positivity) (by norm_num)
      (fun y y' h => by
        have := gradMajorant_doubling ha x h
        simp only [hκ']
        nlinarith [mul_le_mul_of_nonneg_left this hKc0]) hst z hD w
  have hvg : ∀ z, velGrad (testW P Bm ν E f₀ χ a x ℓ d t s) z ≤ Z⁻¹ * (8 * cs * Pκ z) := by
    intro z
    obtain ⟨D, hD⟩ := hDex z
    have h1 : HasFDerivAt (fun v => presTransition P Bm ν E s t φ (phase z.pos v) / Z)
        (Z⁻¹ • D.comp Analytic.phaseDv) z.vel := by
      have hz : phase z.pos z.vel = z := rfl
      have hD' : HasFDerivAt (presTransition P Bm ν E s t φ) D (phase z.pos z.vel) := by
        rw [hz]; exact hD
      have e : (fun v => presTransition P Bm ν E s t φ (phase z.pos v) / Z) =
          fun v => Z⁻¹ • presTransition P Bm ν E s t φ (phase z.pos v) :=
        funext fun v => by simp [div_eq_inv_mul]
      rw [e]
      exact (hD'.comp z.vel (Analytic.hasFDerivAt_phase_snd z.pos z.vel)).const_smul Z⁻¹
    unfold velGrad
    show ‖fderiv ℝ (fun v => presTransition P Bm ν E s t φ (phase z.pos v) / Z) z.vel‖ ≤ _
    rw [h1.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hPκ0 z; positivity) fun w => ?_
    have hw := hDu z D hD w
    have e : (Z⁻¹ • D.comp Analytic.phaseDv) w = Z⁻¹ * D (velIn w) := rfl
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hZpos)]
    calc Z⁻¹ * |D (velIn w)| ≤ Z⁻¹ * (8 * cs * ‖w‖ * Pκ z) :=
          mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hZpos.le)
      _ = Z⁻¹ * (8 * cs * Pκ z) * ‖w‖ := by ring
  have hZinv : Z⁻¹ ≤ Real.exp Ch := by
    rw [inv_le_comm₀ hZpos (Real.exp_pos _), ← Real.exp_neg]; exact hZlo
  have hZinv0 : 0 ≤ Z⁻¹ := inv_nonneg.2 hZpos.le
  refine ⟨fun z => ⟨?_, ?_⟩, fun z => ?_, fun z => norm_nonneg _, ?_⟩
  · have h1 : (Real.exp (2 * Ch))⁻¹ ≤ presTransition P Bm ν E s t φ z / Z := by
      rw [← Real.exp_neg]; exact hwlo z
    exact (inv_anti₀ (Real.exp_pos _) hC1).trans h1
  · exact (hwhi z).trans hC1
  · refine (hvg z).trans ?_
    have h1 : Z⁻¹ * (8 * cs * Pκ z) ≤ Real.exp Ch * (8 * ((t - s) * K0) * (Kc * (a ^ 3)⁻¹)) := by
      refine mul_le_mul hZinv (mul_le_mul (mul_le_mul_of_nonneg_left hcsK (by norm_num)) (hPκb z)
        (hPκ0 z) (by positivity)) (by have := hPκ0 z; positivity) (Real.exp_pos _).le
    refine h1.trans ?_
    have e : Real.exp Ch * (8 * ((t - s) * K0) * (Kc * (a ^ 3)⁻¹)) =
        Cg * |d| * (t - s) * (a ^ 3)⁻¹ := by
      simp only [hCg, hKc]
      rw [show Real.exp (2 * Ch) = Real.exp Ch * Real.exp Ch by rw [← Real.exp_add]; ring_nf]
      ring
    rw [e]
    have : Cg ≤ C := by
      have := Real.exp_pos (2 * Ch); have : 0 ≤ Cg * CI := by positivity
      simp only [hC]; nlinarith
    have hq : 0 ≤ |d| * (t - s) * (a ^ 3)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hq]
  · -- the `p = 1` bound
    obtain ⟨η', hη'm, hη'0, hη'C, hη'i, hη'mass, hη'id, -⟩ :=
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
      rw [e]; exact mul_le_mul_of_nonneg_left hκI hKc0
    have hnn : ∀ z, 0 ≤ Z⁻¹ * (8 * cs) * (presWeight z * Pκ z) := fun z => by
      have := presWeight_nonneg z; have := hPκ0 z; positivity
    have hmono : ∫⁻ z, ENNReal.ofReal (velGrad (testW P Bm ν E f₀ χ a x ℓ d t s) z * presWeight z)
        ≤ ∫⁻ z, ENNReal.ofReal (Z⁻¹ * (8 * cs) * (presWeight z * Pκ z)) := by
      refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
      calc velGrad (testW P Bm ν E f₀ χ a x ℓ d t s) z * presWeight z
          ≤ Z⁻¹ * (8 * cs * Pκ z) * presWeight z :=
            mul_le_mul_of_nonneg_right (hvg z) (presWeight_nonneg z)
        _ = _ := by ring
    refine hmono.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint1.const_mul _) (Eventually.of_forall hnn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul]
    have hv : ∫ z, presWeight z * Pκ z = ∫ y, η' y * κ' y := hval
    rw [hv]
    have h1 : Z⁻¹ * (8 * cs) * ∫ y, η' y * κ' y ≤
        Real.exp Ch * (8 * ((t - s) * K0)) * (Kc * (CI * Real.log (2 / a))) := by
      have hI0 : 0 ≤ ∫ y, η' y * κ' y := integral_nonneg fun y => mul_nonneg (hη'0 y) (hκ0 y)
      refine mul_le_mul (mul_le_mul hZinv (mul_le_mul_of_nonneg_left hcsK (by norm_num))
        (by positivity) (Real.exp_pos _).le) hI hI0 (by positivity)
    refine h1.trans ?_
    have e : Real.exp Ch * (8 * ((t - s) * K0)) * (Kc * (CI * Real.log (2 / a))) =
        Cg * CI * |d| * (t - s) * Real.log (2 / a) := by
      simp only [hCg, hKc]
      rw [show Real.exp (2 * Ch) = Real.exp Ch * Real.exp Ch by rw [← Real.exp_add]; ring_nf]
      ring
    rw [e]
    have : Cg * CI ≤ C := by
      have := Real.exp_pos (2 * Ch)
      simp only [hC]; nlinarith [mul_nonneg hCg0 hCI0]
    have hq : 0 ≤ |d| * (t - s) * Real.log (2 / a) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hq]

end TerminalFieldCoulomb.Prescribed
