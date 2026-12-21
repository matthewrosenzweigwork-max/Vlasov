module

public import KineticRiesz.Impl.LaneE.CriterionTV
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.prodDensity
public import KineticRiesz.Frozen.Shared.prodLaw
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# prop:criterion #hellinger (l.1090-1098), Lane F for Lane E

H1 `hellinger_prodDensity_le`: `‖√g^{⊗N} - √h^{⊗N}‖₂² = 2(1 - (∫√(gh))^N) ≤ N ‖√g - √h‖₂²`.
H2 `etvDist_prodLaw_le`: `‖g^{⊗N} - h^{⊗N}‖_TV ≤ 2 √N ‖√g - √h‖₂` (unhalved TV), by
`|H - G| = |√H - √G| (√H + √G)` and an AM-GM split in place of Cauchy-Schwarz.
Interface: Workers/F/shared/criterion_hellinger_normalization.lean.txt (sha ca51e499…).
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

/-- `|ab| ≤ (λ/2) a² + (2λ)⁻¹ b²`. -/
theorem hell_abs_mul_le (a b : ℝ) {l : ℝ} (hl : 0 < l) :
    |a * b| ≤ l / 2 * a ^ 2 + (2 * l)⁻¹ * b ^ 2 := by
  set m := (2 * l)⁻¹ with hm
  have hm0 : 0 < m := by positivity
  have hlm : l * m = 1 / 2 := by rw [hm]; field_simp
  rw [abs_mul]
  have h1 := mul_nonneg hm0.le (sq_nonneg (l * |a| - |b|))
  have e : m * (l * |a| - |b|) ^ 2 =
      (l * m) * (l * a ^ 2) - 2 * (l * m) * (|a| * |b|) + m * b ^ 2 := by
    rw [← sq_abs a, ← sq_abs b]; ring
  rw [e, hlm] at h1
  nlinarith [abs_nonneg a, abs_nonneg b]

theorem hell_sq_sub_le {G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H) :
    (Real.sqrt G - Real.sqrt H) ^ 2 ≤ 2 * (G + H) := by
  nlinarith [Real.sq_sqrt hG, Real.sq_sqrt hH, sq_nonneg (Real.sqrt G + Real.sqrt H)]

theorem hell_sq_add_le {G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H) :
    (Real.sqrt H + Real.sqrt G) ^ 2 ≤ 2 * (G + H) := by
  nlinarith [Real.sq_sqrt hG, Real.sq_sqrt hH, sq_nonneg (Real.sqrt G - Real.sqrt H)]

variable {α : Type*} [MeasurableSpace α]

theorem hell_isProb_withDensity (μ : Measure α) {G : α → ℝ} (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G μ) (hG1 : ∫ x, G x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (G x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall hG0), hG1,
    ENNReal.ofReal_one]

/-- Generic form of l.1096-1098: `‖G - H‖_TV ≤ 2 ‖√G - √H‖₂` for probability densities. -/
theorem etvDist_withDensity_le_hellinger (μ : Measure α) {G H : α → ℝ} (hG0 : ∀ x, 0 ≤ G x)
    (hH0 : ∀ x, 0 ≤ H x) (hGi : Integrable G μ) (hHi : Integrable H μ)
    (hG1 : ∫ x, G x ∂μ = 1) (hH1 : ∫ x, H x ∂μ = 1) :
    etvDist (μ.withDensity fun x => ENNReal.ofReal (G x))
        (μ.withDensity fun x => ENNReal.ofReal (H x)) ≤
      ENNReal.ofReal (2 * Real.sqrt (∫ x, (Real.sqrt (G x) - Real.sqrt (H x)) ^ 2 ∂μ)) := by
  have := hell_isProb_withDensity μ hG0 hGi hG1
  have := hell_isProb_withDensity μ hH0 hHi hH1
  have hsG : AEStronglyMeasurable (fun x => Real.sqrt (G x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hGi.1
  have hsH : AEStronglyMeasurable (fun x => Real.sqrt (H x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hHi.1
  have hsum : Integrable (fun x => 2 * (G x + H x)) μ := (hGi.add hHi).const_mul 2
  have hD : Integrable (fun x => (Real.sqrt (G x) - Real.sqrt (H x)) ^ 2) μ := by
    refine hsum.mono' ((hsG.sub hsH).pow 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hell_sq_sub_le (hG0 x) (hH0 x)
  have hS : Integrable (fun x => (Real.sqrt (H x) + Real.sqrt (G x)) ^ 2) μ := by
    refine hsum.mono' ((hsH.add hsG).pow 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hell_sq_add_le (hG0 x) (hH0 x)
  set D2 := ∫ x, (Real.sqrt (G x) - Real.sqrt (H x)) ^ 2 ∂μ with hD2
  set I := ∫ x, |H x - G x| ∂μ with hI
  have hD20 : 0 ≤ D2 := integral_nonneg fun x => sq_nonneg _
  have hSle : ∫ x, (Real.sqrt (H x) + Real.sqrt (G x)) ^ 2 ∂μ ≤ 4 := by
    calc ∫ x, (Real.sqrt (H x) + Real.sqrt (G x)) ^ 2 ∂μ ≤ ∫ x, 2 * (G x + H x) ∂μ :=
          integral_mono hS hsum fun x => hell_sq_add_le (hG0 x) (hH0 x)
      _ = 4 := by rw [integral_const_mul, integral_add hGi hHi, hG1, hH1]; norm_num
  have hAM : ∀ l : ℝ, 0 < l → I ≤ l / 2 * D2 + (2 * l)⁻¹ * 4 := by
    intro l hl
    have hpt : ∀ x, |H x - G x| ≤ l / 2 * (Real.sqrt (G x) - Real.sqrt (H x)) ^ 2 +
        (2 * l)⁻¹ * (Real.sqrt (H x) + Real.sqrt (G x)) ^ 2 := by
      intro x
      have hHa := Real.sq_sqrt (hH0 x)
      have hGb := Real.sq_sqrt (hG0 x)
      have e : H x - G x = (Real.sqrt (H x) - Real.sqrt (G x)) * (Real.sqrt (H x) + Real.sqrt (G x)) := by
        linear_combination (-1 : ℝ) * hHa + hGb
      rw [e]
      calc _ ≤ l / 2 * (Real.sqrt (H x) - Real.sqrt (G x)) ^ 2 +
            (2 * l)⁻¹ * (Real.sqrt (H x) + Real.sqrt (G x)) ^ 2 := hell_abs_mul_le _ _ hl
        _ = _ := by ring
    calc I ≤ ∫ x, (l / 2 * (Real.sqrt (G x) - Real.sqrt (H x)) ^ 2 +
          (2 * l)⁻¹ * (Real.sqrt (H x) + Real.sqrt (G x)) ^ 2) ∂μ :=
        integral_mono (hHi.sub hGi).abs ((hD.const_mul _).add (hS.const_mul _)) hpt
      _ = l / 2 * D2 + (2 * l)⁻¹ * ∫ x, (Real.sqrt (H x) + Real.sqrt (G x)) ^ 2 ∂μ := by
        rw [integral_add (hD.const_mul _) (hS.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ l / 2 * D2 + (2 * l)⁻¹ * 4 := by gcongr
  have hI2 : I ≤ 2 * Real.sqrt D2 := by
    rcases hD20.eq_or_lt with h0 | hpos
    · by_contra hc
      push Not at hc
      rw [← h0, Real.sqrt_zero, mul_zero] at hc
      have := hAM (4 / I) (by positivity)
      rw [← h0] at this
      have e2 : (2 * (4 / I))⁻¹ * 4 = I / 2 := by field_simp
      linarith
    · have hs : 0 < Real.sqrt D2 := Real.sqrt_pos.2 hpos
      have := hAM (2 / Real.sqrt D2) (by positivity)
      have hsq : D2 = Real.sqrt D2 ^ 2 := (Real.sq_sqrt hD20).symm
      have e3 : 2 / Real.sqrt D2 / 2 * D2 = Real.sqrt D2 := by
        rw [show 2 / Real.sqrt D2 / 2 * D2 = D2 / Real.sqrt D2 by ring, Real.div_sqrt]
      have e4 : (2 * (2 / Real.sqrt D2))⁻¹ * 4 = Real.sqrt D2 := by field_simp; ring
      linarith
  have hmaxeq : ∀ x, max (H x - G x) 0 = (|H x - G x| + (H x - G x)) / 2 := by
    intro x
    rcases le_total 0 (H x - G x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hpos_int : Integrable (fun x => max (H x - G x) 0) μ := (hHi.sub hGi).pos_part
  have hposI : ∫⁻ x, ENNReal.ofReal (max (H x - G x) 0) ∂μ = ENNReal.ofReal (I / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpos_int
      (Filter.Eventually.of_forall fun x => le_max_right _ _)]
    congr 1
    have ea := integral_add (μ := μ) (f := fun x => |H x - G x|) (g := fun x => H x - G x)
      (hHi.sub hGi).abs (hHi.sub hGi)
    have es := integral_sub (μ := μ) (f := H) (g := G) hHi hGi
    rw [integral_congr_ae (Filter.Eventually.of_forall hmaxeq), integral_div, ea, es, hG1, hH1]
    ring
  have hGm : AEMeasurable (fun x => ENNReal.ofReal (G x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hGi.1.aemeasurable
  refine (etvDist_le_two_mul (δ := ENNReal.ofReal (I / 2)) fun A hA => ?_).trans ?_
  · rw [withDensity_apply _ hA, withDensity_apply _ hA]
    calc ∫⁻ x in A, ENNReal.ofReal (H x) ∂μ
        ≤ ∫⁻ x in A, (ENNReal.ofReal (G x) + ENNReal.ofReal (max (H x - G x) 0)) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_add (hG0 x) (le_max_right _ _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (H x - G x) 0])
      _ = ∫⁻ x in A, ENNReal.ofReal (G x) ∂μ +
            ∫⁻ x in A, ENNReal.ofReal (max (H x - G x) 0) ∂μ := lintegral_add_left' hGm.restrict _
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (G x) ∂μ + ENNReal.ofReal (I / 2) := by
          rw [← hposI]; gcongr; exact Measure.restrict_le_self
  · calc 2 * ENNReal.ofReal (I / 2) = ENNReal.ofReal (2 * (I / 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

variable {d : ℕ}

theorem hell_sqrt_prod {N : ℕ} {g : Phase d → ℝ} (hg0 : ∀ z, 0 ≤ g z) (Z : Config d N) :
    Real.sqrt (∏ i, g (Z i)) = ∏ i, Real.sqrt (g (Z i)) := by
  have : ∀ s : Finset (Fin N), Real.sqrt (∏ i ∈ s, g (Z i)) = ∏ i ∈ s, Real.sqrt (g (Z i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.sqrt_mul (hg0 _), ih]
  exact this _

theorem hell_densMeas_isProb {g : Phase d → ℝ} (hg : IsProbDensity g) :
    IsProbabilityMeasure (densMeas g) := by
  unfold densMeas; exact hell_isProb_withDensity volume hg.1 hg.2.1 hg.2.2

/-- `f^{⊗N} dz = (∏ f(z_i)) dz`. -/
theorem prodLaw_eq_withDensity {g : Phase d → ℝ} (hg : IsProbDensity g) (N : ℕ) :
    prodLaw g N = volume.withDensity fun Z => ENNReal.ofReal (prodDensity g Z) := by
  have := hell_densMeas_isProb hg
  unfold prodLaw
  refine Measure.pi_eq (μ := fun _ : Fin N => densMeas g) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  unfold prodDensity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ => g) fun i => hg.2.1.restrict)
    (Filter.Eventually.of_forall fun Z => Finset.prod_nonneg fun i _ => hg.1 _),
    integral_fintype_prod_eq_prod (f := fun _ => g), ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun z => hg.1 z)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [densMeas, withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal hg.2.1.restrict
    (Filter.Eventually.of_forall fun z => hg.1 z)]

theorem hell_integral_prodDensity {g : Phase d → ℝ} (hg : IsProbDensity g) (N : ℕ) :
    Integrable (fun Z : Config d N => prodDensity g Z) ∧ ∫ Z : Config d N, prodDensity g Z = 1 := by
  unfold prodDensity
  refine ⟨?_, ?_⟩
  · rw [volume_pi]; exact Integrable.fintype_prod (f := fun _ => g) fun _ => hg.2.1
  · rw [volume_pi, integral_fintype_prod_eq_pow (f := g), hg.2.2, one_pow]

/-- H1 (l.1091-1095): Hellinger tensorization `‖√g^{⊗N} - √h^{⊗N}‖₂² ≤ N ‖√g - √h‖₂²`. -/
theorem hellinger_prodDensity_le {g h : Phase d → ℝ} (hg : IsProbDensity g) (hh : IsProbDensity h)
    (N : ℕ) :
    ∫ Z : Config d N, (Real.sqrt (prodDensity g Z) - Real.sqrt (prodDensity h Z)) ^ 2 ≤
      N * ∫ z, (Real.sqrt (g z) - Real.sqrt (h z)) ^ 2 := by
  set q : Phase d → ℝ := fun z => Real.sqrt (g z) * Real.sqrt (h z) with hq
  have hqi : Integrable q := by
    refine ((hg.2.1.add hh.2.1).div_const 2).mono'
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hg.2.1.1).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hh.2.1.1))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Pi.add_apply]
    nlinarith [Real.sq_sqrt (hg.1 z), Real.sq_sqrt (hh.1 z),
      sq_nonneg (Real.sqrt (g z) - Real.sqrt (h z))]
  set ρ := ∫ z, q z with hρ
  have hρ0 : 0 ≤ ρ := integral_nonneg fun z => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpt1 : ∀ z, (Real.sqrt (g z) - Real.sqrt (h z)) ^ 2 = g z + h z - 2 * q z := by
    intro z; rw [hq]; nlinarith [Real.sq_sqrt (hg.1 z), Real.sq_sqrt (hh.1 z)]
  have hpt2 : ∀ Z : Config d N, (Real.sqrt (prodDensity g Z) - Real.sqrt (prodDensity h Z)) ^ 2 =
      prodDensity g Z + prodDensity h Z - 2 * ∏ i, q (Z i) := by
    intro Z
    unfold prodDensity
    rw [hell_sqrt_prod hg.1, hell_sqrt_prod hh.1, hq]
    simp only
    rw [Finset.prod_mul_distrib]
    have a1 : (∏ i, Real.sqrt (g (Z i))) ^ 2 = ∏ i, g (Z i) := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hg.1 _)
    have a2 : (∏ i, Real.sqrt (h (Z i))) ^ 2 = ∏ i, h (Z i) := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hh.1 _)
    nlinarith [a1, a2]
  obtain ⟨hgi, hg1⟩ := hell_integral_prodDensity hg N
  obtain ⟨hhi, hh1⟩ := hell_integral_prodDensity hh N
  have hqNi : Integrable (fun Z : Config d N => ∏ i, q (Z i)) := by
    rw [volume_pi]; exact Integrable.fintype_prod (f := fun _ => q) fun _ => hqi
  have hqN : ∫ Z : Config d N, ∏ i, q (Z i) = ρ ^ N := by
    rw [volume_pi, integral_fintype_prod_eq_pow (f := q), Fintype.card_fin]
  have L : ∫ Z : Config d N, (prodDensity g Z + prodDensity h Z - 2 * ∏ i, q (Z i)) =
      2 - 2 * ρ ^ N := by
    rw [integral_sub (f := fun Z => prodDensity g Z + prodDensity h Z)
      (g := fun Z => 2 * ∏ i, q (Z i)) (hgi.add hhi) (hqNi.const_mul 2),
      integral_add (f := fun Z => prodDensity g Z) (g := fun Z => prodDensity h Z) hgi hhi,
      integral_const_mul,
      hg1, hh1, hqN]; ring
  have R1 : ∫ z, (g z + h z - 2 * q z) = 2 - 2 * ρ := by
    rw [integral_sub (f := fun z => g z + h z) (g := fun z => 2 * q z) (hg.2.1.add hh.2.1)
      (hqi.const_mul 2), integral_add (f := g) (g := h) hg.2.1 hh.2.1,
      integral_const_mul, hg.2.2, hh.2.2]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), integral_congr_ae
    (Filter.Eventually.of_forall hpt1), L, R1]
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ ρ - 1 by linarith) N
  rw [add_sub_cancel] at hb
  nlinarith

/-- H2 (l.1096-1098): `‖g^{⊗N} - h^{⊗N}‖_TV ≤ 2 √N ‖√g - √h‖₂` (unhalved TV). -/
theorem etvDist_prodLaw_le {g h : Phase d → ℝ} (hg : IsProbDensity g) (hh : IsProbDensity h)
    (N : ℕ) :
    etvDist (prodLaw g N) (prodLaw h N) ≤
      ENNReal.ofReal (2 * Real.sqrt N * Real.sqrt (∫ z, (Real.sqrt (g z) - Real.sqrt (h z)) ^ 2)) := by
  obtain ⟨hgi, hg1⟩ := hell_integral_prodDensity hg N
  obtain ⟨hhi, hh1⟩ := hell_integral_prodDensity hh N
  rw [prodLaw_eq_withDensity hg, prodLaw_eq_withDensity hh]
  refine (etvDist_withDensity_le_hellinger volume
    (fun Z => Finset.prod_nonneg fun i _ => hg.1 _) (fun Z => Finset.prod_nonneg fun i _ => hh.1 _)
    hgi hhi hg1 hh1).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  gcongr
  exact hellinger_prodDensity_le hg hh N

end KineticRiesz.Impl.LaneE.Criterion
