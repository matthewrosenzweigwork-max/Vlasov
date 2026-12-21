module

public import KineticRiesz.Impl.LaneH.GavgMeas
public import KineticRiesz.Impl.LaneH.Pinsker
public import KineticRiesz.Frozen.Shared.kineticPart
public import KineticRiesz.Frozen.Shared.prodLaw

/-! # Lane H checked helpers: lem:gavg chain, node G9 (kinetic energy in mean), abstract part
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
Source l.7863-7873: with `b_R = min(|v|², R)`, Pinsker on the two-particle block average gives
`E(∫ b_R (g - f°))² → 0`; the truncation error is controlled by the mean bound eq:avgupper.
* `integral_bind_of_bdd`, `isProbabilityMeasure_bind`: bounded test functions against `P.bind κ`;
* `kin_mean_le`: `E|K(g) - K(f°)| ≤ a + (1 + δ' + 1) T_R(f°)` from the block-2 KL bound and the mean bound;
* `tendsto_tail`: `T_R(f°) → 0` as `R → ∞`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology InformationTheory
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

/-- The truncated kinetic weight `b_R(v) = min(|v|², R)`. -/
@[expose] noncomputable def bR (R : ℝ) (z : Phase d) : ℝ := min (‖z.2‖ ^ 2) R

/-- The kinetic tail weight `|v|² - b_R(v)`. -/
@[expose] noncomputable def tR (R : ℝ) (z : Phase d) : ℝ := ‖z.2‖ ^ 2 - bR R z

theorem measurable_bR (R : ℝ) : Measurable (bR (d := d) R) :=
  ((continuous_norm.comp continuous_snd).pow 2).measurable.min measurable_const

theorem measurable_tR (R : ℝ) : Measurable (tR (d := d) R) :=
  (((continuous_norm.comp continuous_snd).pow 2).measurable).sub (measurable_bR R)

theorem bR_mem {R : ℝ} (hR : 0 ≤ R) (z : Phase d) : bR R z ∈ Icc 0 R :=
  ⟨le_min (by positivity) hR, min_le_right _ _⟩

theorem tR_nonneg (R : ℝ) (z : Phase d) : 0 ≤ tR R z := by
  simp only [tR, bR]; linarith [min_le_left (‖z.2‖ ^ 2) R]

theorem isProbabilityMeasure_bind {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Ω → Measure β} (hκ : Measurable κ)
    (h1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (κ ω)) : IsProbabilityMeasure (P.bind κ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
  rw [lintegral_congr_ae (g := fun _ => (1 : ℝ≥0∞)) (h1.mono fun ω hω => measure_univ)]
  simp

theorem integral_bind_of_bdd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Ω → Measure β} (hκ : Measurable κ)
    (h1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (κ ω)) {φ : β → ℝ} (hφ : Measurable φ) {C : ℝ}
    (h0 : ∀ x, 0 ≤ φ x) (hC : ∀ x, φ x ≤ C) :
    ∫ x, φ x ∂(P.bind κ) = ∫ ω, (∫ x, φ x ∂(κ ω)) ∂P := by
  have hin : ∀ ω, ∫ x, φ x ∂(κ ω) = (∫⁻ x, ENNReal.ofReal (φ x) ∂(κ ω)).toReal := fun ω =>
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hφ.aestronglyMeasurable
  have hm : Measurable fun ω => ∫⁻ x, ENNReal.ofReal (φ x) ∂(κ ω) :=
    (Measure.measurable_lintegral hφ.ennreal_ofReal).comp hκ
  have hfin : ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (φ x) ∂(κ ω) ≤ ENNReal.ofReal C :=
    h1.mono fun ω hω => by
      calc _ ≤ ∫⁻ _, ENNReal.ofReal C ∂(κ ω) :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hC x)
        _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hφ.aestronglyMeasurable,
    Measure.lintegral_bind hκ.aemeasurable hφ.ennreal_ofReal.aemeasurable]
  simp_rw [hin]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => ENNReal.toReal_nonneg)
    hm.ennreal_toReal.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (hfin.mono fun ω hω => ?_)
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω)).symm

theorem integral_pi_two_mul {μ : Measure (Phase d)} [IsProbabilityMeasure μ] (b : Phase d → ℝ) :
    ∫ Z, b (Z 0) * b (Z 1) ∂(Measure.pi fun _ : Fin 2 => μ) = (∫ z, b z ∂μ) ^ 2 := by
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin 2) => b) (μ := fun _ => μ)
  simp only [Fin.prod_univ_two] at this
  rw [this, sq]

theorem integral_pi_two_fst {μ : Measure (Phase d)} [IsProbabilityMeasure μ] (b : Phase d → ℝ) :
    ∫ Z, b (Z 0) ∂(Measure.pi fun _ : Fin 2 => μ) = ∫ z, b z ∂μ := by
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun (i : Fin 2) => if i = 0 then b else fun _ => (1 : ℝ)) (μ := fun _ => μ)
  simp only [Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one,
    integral_const, probReal_univ, smul_eq_mul] at this
  rw [this]

theorem measurable_lintegral_densMeas {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Phase d → ℝ}
    (hg : Measurable (Function.uncurry g)) {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω => ∫⁻ z, F z ∂densMeas (g ω) := by
  have : SigmaFinite (volume : Measure (Phase d)) := by
    show SigmaFinite ((volume : Measure (Pos d)).prod volume); infer_instance
  have e : ∀ ω, ∫⁻ z, F z ∂densMeas (g ω) = ∫⁻ z, ENNReal.ofReal (g ω z) * F z := fun ω => by
    unfold densMeas
    exact lintegral_withDensity_eq_lintegral_mul _
      (hg.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal hF
  simp_rw [e]
  exact Measurable.lintegral_prod_right' (f := fun q : Ω × Phase d => ENNReal.ofReal (g q.1 q.2) * F q.2)
    (hg.ennreal_ofReal.mul (hF.comp measurable_snd))

/-- The kinetic part splits into its truncated and tail parts. -/
theorem kineticPart_split {R : ℝ} (hR : 0 ≤ R) (h : Phase d → ℝ) (hm : Measurable h) :
    kineticPart h = (∫⁻ z, ENNReal.ofReal (bR R z) ∂densMeas h) +
      ∫⁻ z, ENNReal.ofReal (tR R z) ∂densMeas h := by
  have hw : ∀ F : Phase d → ℝ, Measurable F → ∫⁻ z, ENNReal.ofReal (F z) ∂densMeas h =
      ∫⁻ z, ENNReal.ofReal (h z) * ENNReal.ofReal (F z) := fun F hF => by
    unfold densMeas
    exact lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hF.ennreal_ofReal
  rw [hw _ (measurable_bR R), hw _ (measurable_tR R),
    ← lintegral_add_left (f := fun z => ENNReal.ofReal (h z) * ENNReal.ofReal (bR R z))
      (hm.ennreal_ofReal.mul (measurable_bR R).ennreal_ofReal)]
  unfold kineticPart
  refine lintegral_congr fun z => ?_
  rw [← mul_add, ← ENNReal.ofReal_add (bR_mem hR z).1 (tR_nonneg R z),
    ENNReal.ofReal_mul (by positivity), mul_comm]
  congr 2
  simp only [tR]; ring

theorem enorm_toReal_add_sub_le {x y x' y' : ℝ≥0∞} (hx : x ≠ ⊤) (hx' : x' ≠ ⊤) :
    ‖(x + y).toReal - (x' + y').toReal‖ₑ ≤ ‖x.toReal - x'.toReal‖ₑ + y + y' := by
  by_cases hy : y = ⊤
  · simp [hy]
  by_cases hy' : y' = ⊤
  · simp [hy']
  rw [ENNReal.toReal_add hx hy, ENNReal.toReal_add hx' hy', Real.enorm_eq_ofReal_abs,
    Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_toReal hy',
    ← ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have h1 := le_abs_self (x.toReal - x'.toReal)
  have h2 := neg_abs_le (x.toReal - x'.toReal)
  have h3 : (0 : ℝ) ≤ y.toReal := ENNReal.toReal_nonneg
  have h4 : (0 : ℝ) ≤ y'.toReal := ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> linarith

theorem lintegral_densMeas_le {h : Phase d → ℝ} [IsProbabilityMeasure (densMeas h)] {F : Phase d → ℝ}
    {C : ℝ} (hC : ∀ z, F z ≤ C) : ∫⁻ z, ENNReal.ofReal (F z) ∂densMeas h ≤ ENNReal.ofReal C := by
  calc _ ≤ ∫⁻ _, ENNReal.ofReal C ∂densMeas h := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hC z)
    _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]

theorem integral_bR_eq {h : Phase d → ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∫ z, bR R z ∂densMeas h = (∫⁻ z, ENNReal.ofReal (bR R z) ∂densMeas h).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (bR_mem hR z).1)
    (measurable_bR R).aestronglyMeasurable

theorem kin_mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → Phase d → ℝ} (hg : Measurable (Function.uncurry g))
    (hgP : ∀ᵐ ω ∂P, IsProbabilityMeasure (densMeas (g ω)))
    {f : Phase d → ℝ} (hfm : Measurable f) [hfP : IsProbabilityMeasure (densMeas f)]
    {R a δ δ' : ℝ} (hR : 0 < R) (ha : 0 < a) (hδ0 : 0 ≤ δ) (hδ : R ^ 4 * δ ≤ a ^ 4 / 8)
    (hδ' : 0 ≤ δ')
    (hmean : ∀ z, ∫⁻ ω, ENNReal.ofReal (g ω z) ∂P ≤ ENNReal.ofReal ((1 + δ') * f z))
    (hkl : klDiv (P.bind fun ω => Measure.pi fun _ : Fin 2 => densMeas (g ω)) (prodLaw f 2) ≤
      ENNReal.ofReal δ) :
    ∫⁻ ω, ‖(kineticPart (g ω)).toReal - (kineticPart f).toReal‖ₑ ∂P ≤
      ENNReal.ofReal a + (ENNReal.ofReal (1 + δ') + 1) *
        ∫⁻ z, ENNReal.ofReal (tR R z) ∂densMeas f := by
  have : SigmaFinite (volume : Measure (Phase d)) := by
    show SigmaFinite ((volume : Measure (Pos d)).prod volume); infer_instance
  have hgω : ∀ ω, Measurable (g ω) := fun ω => hg.comp (measurable_const.prodMk measurable_id)
  set Bg : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, ENNReal.ofReal (bR R z) ∂densMeas (g ω)
  set Tg : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, ENNReal.ofReal (tR R z) ∂densMeas (g ω)
  set Bf : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (bR R z) ∂densMeas f
  set Tf : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (tR R z) ∂densMeas f
  set X : Ω → ℝ := fun ω => (Bg ω).toReal
  set Y : ℝ := Bf.toReal
  have hBgm : Measurable Bg := measurable_lintegral_densMeas hg (measurable_bR R).ennreal_ofReal
  have hTgm : Measurable Tg := measurable_lintegral_densMeas hg (measurable_tR R).ennreal_ofReal
  have hXm : Measurable X := hBgm.ennreal_toReal
  have hBgR : ∀ᵐ ω ∂P, Bg ω ≤ ENNReal.ofReal R := hgP.mono fun ω hω =>
    lintegral_densMeas_le (h := g ω) fun z => (bR_mem hR.le z).2
  have hBfR : Bf ≤ ENNReal.ofReal R := lintegral_densMeas_le fun z => (bR_mem hR.le z).2
  have hXI : ∀ᵐ ω ∂P, X ω ∈ Icc 0 R := hBgR.mono fun ω hω =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hR.le hω⟩
  have hYI : Y ∈ Icc 0 R := ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hR.le hBfR⟩
  -- step 1: pointwise split
  have hpt : ∀ᵐ ω ∂P, ‖(kineticPart (g ω)).toReal - (kineticPart f).toReal‖ₑ ≤
      ‖X ω - Y‖ₑ + Tg ω + Tf := hBgR.mono fun ω hω => by
    rw [kineticPart_split hR.le _ (hgω ω), kineticPart_split hR.le _ hfm]
    exact enorm_toReal_add_sub_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBfR)
  -- step 3: the tail in mean
  have htail : ∫⁻ ω, Tg ω ∂P ≤ ENNReal.ofReal (1 + δ') * Tf := by
    have e : ∀ h : Phase d → ℝ, Measurable h → ∫⁻ z, ENNReal.ofReal (tR R z) ∂densMeas h =
        ∫⁻ z, ENNReal.ofReal (h z) * ENNReal.ofReal (tR R z) := fun h hm => by
      unfold densMeas
      exact lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (measurable_tR R).ennreal_ofReal
    simp only [Tg, Tf]
    simp_rw [e _ (hgω _), e _ hfm]
    rw [lintegral_lintegral_swap ((hg.ennreal_ofReal.mul
      ((measurable_tR R).ennreal_ofReal.comp measurable_snd)).aemeasurable)]
    rw [← lintegral_const_mul _ (f := fun z => ENNReal.ofReal (f z) * ENNReal.ofReal (tR R z))
      (hfm.ennreal_ofReal.mul (measurable_tR R).ennreal_ofReal)]
    refine lintegral_mono fun z => ?_
    rw [lintegral_mul_const (ENNReal.ofReal (tR R z)) (show Measurable fun x => ENNReal.ofReal (g x z)
        from (hg.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal),
      ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul_left (hmean z) _
  -- step 4: the truncated part in mean
  set κ : Ω → Measure (Fin 2 → Phase d) := fun ω => Measure.pi fun _ : Fin 2 => densMeas (g ω)
  have hκm : Measurable κ := measurable_pi_densMeas hg 2
  have hκP : ∀ᵐ ω ∂P, IsProbabilityMeasure (κ ω) := hgP.mono fun ω hω => by
    simp only [κ]; infer_instance
  have : IsProbabilityMeasure (P.bind κ) := isProbabilityMeasure_bind hκm hκP
  have : IsProbabilityMeasure (prodLaw f 2) := by unfold prodLaw; infer_instance
  set φ₂ : (Fin 2 → Phase d) → ℝ := fun Z => bR R (Z 0) * bR R (Z 1)
  set φ₁ : (Fin 2 → Phase d) → ℝ := fun Z => bR R (Z 0)
  have hφ₂m : Measurable φ₂ := Measurable.mul (f := fun Z : Fin 2 → Phase d => bR R (Z 0))
    (g := fun Z : Fin 2 → Phase d => bR R (Z 1))
    ((measurable_bR R).comp (measurable_pi_apply 0)) ((measurable_bR R).comp (measurable_pi_apply 1))
  have hφ₁m : Measurable φ₁ := (measurable_bR R).comp (measurable_pi_apply 0)
  have hφ₂I : ∀ Z, φ₂ Z ∈ Icc 0 (R ^ 2) := fun Z =>
    ⟨mul_nonneg (bR_mem hR.le _).1 (bR_mem hR.le _).1, by
      rw [sq]; exact mul_le_mul (bR_mem hR.le _).2 (bR_mem hR.le _).2 (bR_mem hR.le _).1 hR.le⟩
  have hφ₁I : ∀ Z, φ₁ Z ∈ Icc 0 R := fun Z => bR_mem hR.le _
  have hE2 : ∫ Z, φ₂ Z ∂(P.bind κ) = ∫ ω, X ω ^ 2 ∂P := by
    rw [integral_bind_of_bdd hκm hκP hφ₂m (fun Z => (hφ₂I Z).1) (fun Z => (hφ₂I Z).2)]
    refine integral_congr_ae (hgP.mono fun ω hω => ?_)
    simp only [κ, φ₂, X, Bg]
    rw [integral_pi_two_mul, integral_bR_eq hR.le]
  have hE1 : ∫ Z, φ₁ Z ∂(P.bind κ) = ∫ ω, X ω ∂P := by
    rw [integral_bind_of_bdd hκm hκP hφ₁m (fun Z => (hφ₁I Z).1) (fun Z => (hφ₁I Z).2)]
    refine integral_congr_ae (hgP.mono fun ω hω => ?_)
    simp only [κ, φ₁, X, Bg]
    rw [integral_pi_two_fst, integral_bR_eq hR.le]
  have hF2 : ∫ Z, φ₂ Z ∂(prodLaw f 2) = Y ^ 2 := by
    unfold prodLaw; simp only [φ₂, Y, Bf]; rw [integral_pi_two_mul, integral_bR_eq hR.le]
  have hF1 : ∫ Z, φ₁ Z ∂(prodLaw f 2) = Y := by
    unfold prodLaw; simp only [φ₁, Y, Bf]; rw [integral_pi_two_fst, integral_bR_eq hR.le]
  have hP2 := sq_integral_sub_le_klDiv (μ := P.bind κ) (ν := prodLaw f 2) hφ₂m hφ₂I
  have hP1 := sq_integral_sub_le_klDiv (μ := P.bind κ) (ν := prodLaw f 2) hφ₁m hφ₁I
  have hkl' : klDiv (P.bind κ) (prodLaw f 2) ≤ ENNReal.ofReal δ := hkl
  replace hP2 := hP2.trans (mul_le_mul_right hkl' _)
  replace hP1 := hP1.trans (mul_le_mul_right hkl' _)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    hE2, hF2] at hP2
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    hE1, hF1] at hP1
  have hD2 : |∫ ω, X ω ^ 2 ∂P - Y ^ 2| ≤ a ^ 2 / 4 := by
    refine abs_le_of_sq_le_sq (hP2.trans ?_) (by positivity)
    nlinarith
  have hD1 : |∫ ω, X ω ∂P - Y| ≤ a ^ 2 / (4 * R) := by
    refine abs_le_of_sq_le_sq (hP1.trans ?_) (by positivity)
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hXint : Integrable X P := Integrable.of_mem_Icc 0 R hXm.aemeasurable hXI
  have hX2int : Integrable (fun ω => X ω ^ 2) P :=
    Integrable.of_mem_Icc 0 (R ^ 2) (hXm.pow_const 2).aemeasurable (hXI.mono fun ω hω =>
      ⟨sq_nonneg _, pow_le_pow_left₀ hω.1 hω.2 2⟩)
  have hvar : ∫ ω, (X ω - Y) ^ 2 ∂P ≤ 3 * a ^ 2 / 4 := by
    have e : ∫ ω, (X ω - Y) ^ 2 ∂P = (∫ ω, X ω ^ 2 ∂P - Y ^ 2) - 2 * Y * (∫ ω, X ω ∂P - Y) := by
      have : (fun ω => (X ω - Y) ^ 2) = fun ω => (X ω ^ 2 - 2 * Y * X ω) + Y ^ 2 := by
        funext ω; ring
      rw [this, integral_add (f := fun ω => X ω ^ 2 - 2 * Y * X ω)
          (hX2int.sub (hXint.const_mul _)) (integrable_const _),
        integral_sub (f := fun ω => X ω ^ 2) (g := fun ω => 2 * Y * X ω) hX2int
          (hXint.const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      ring
    rw [e]
    have h1 := (abs_le.1 hD2).2
    have h2 : -(a ^ 2 / (4 * R)) ≤ ∫ ω, X ω ∂P - Y := (abs_le.1 hD1).1
    have h3 : 2 * Y * (a ^ 2 / (4 * R)) ≤ a ^ 2 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hYI.2, sq_nonneg a]
    nlinarith [hYI.1]
  have hamgm : ∀ ω, ‖X ω - Y‖ₑ ≤ ENNReal.ofReal (a / 2 + (X ω - Y) ^ 2 / (2 * a)) := fun ω => by
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|X ω - Y| - a), sq_abs (X ω - Y), abs_nonneg (X ω - Y)]
  have hq : Integrable (fun ω => (X ω - Y) ^ 2) P :=
    Integrable.of_mem_Icc 0 (R ^ 2) ((hXm.sub measurable_const).pow_const 2).aemeasurable
      (hXI.mono fun ω hω => ⟨sq_nonneg _, by
        have h1 : 0 ≤ R - (X ω - Y) := by linarith [hYI.1, hω.2]
        have h2 : 0 ≤ R + (X ω - Y) := by linarith [hYI.2, hω.1]
        nlinarith [mul_nonneg h1 h2]⟩)
  have hsq : Integrable (fun ω => a / 2 + (X ω - Y) ^ 2 / (2 * a)) P :=
    (integrable_const _).add (hq.div_const _)
  have hXY : ∫⁻ ω, ‖X ω - Y‖ₑ ∂P ≤ ENNReal.ofReal a := by
    calc ∫⁻ ω, ‖X ω - Y‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (a / 2 + (X ω - Y) ^ 2 / (2 * a)) ∂P :=
          lintegral_mono hamgm
      _ = ENNReal.ofReal (∫ ω, a / 2 + (X ω - Y) ^ 2 / (2 * a) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun ω => by positivity)).symm
      _ ≤ ENNReal.ofReal a := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add (integrable_const _) (hq.div_const _), integral_const, probReal_univ,
            one_smul, integral_div]
          have : (∫ ω, (X ω - Y) ^ 2 ∂P) / (2 * a) ≤ a / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
  -- assembly
  calc ∫⁻ ω, ‖(kineticPart (g ω)).toReal - (kineticPart f).toReal‖ₑ ∂P
      ≤ ∫⁻ ω, ‖X ω - Y‖ₑ + Tg ω + Tf ∂P := lintegral_mono_ae hpt
    _ = ∫⁻ ω, ‖X ω - Y‖ₑ ∂P + ∫⁻ ω, Tg ω ∂P + Tf := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left (f := fun ω => ‖X ω - Y‖ₑ)
          (hXm.sub measurable_const).enorm,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal (1 + δ') * Tf + Tf := by gcongr
    _ = ENNReal.ofReal a + (ENNReal.ofReal (1 + δ') + 1) * Tf := by rw [add_mul, one_mul, add_assoc]

theorem tendsto_tail {f : Phase d → ℝ} (hfm : Measurable f) (hK : kineticPart f < ⊤) :
    Tendsto (fun R : ℝ => ∫⁻ z, ENNReal.ofReal (tR R z) ∂densMeas f) atTop (𝓝 0) := by
  have hb : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂densMeas f = kineticPart f := by
    unfold densMeas kineticPart
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal
      (show Measurable fun z : Phase d => ENNReal.ofReal (‖z.2‖ ^ 2) from
        ((continuous_norm.comp continuous_snd).pow 2).measurable.ennreal_ofReal)]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul' (by positivity), mul_comm]
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := densMeas f) (l := atTop)
    (F := fun R : ℝ => fun z => ENNReal.ofReal (tR R z)) (f := fun _ => 0)
    (fun z => ENNReal.ofReal (‖z.2‖ ^ 2))
    (Eventually.of_forall fun R => (measurable_tR R).ennreal_ofReal)
    ((eventually_ge_atTop 0).mono fun R hR => ae_of_all _ fun z => ENNReal.ofReal_le_ofReal (by
      simp only [tR]; linarith [(bR_mem hR z).1]))
    (by rw [hb]; exact hK.ne)
    (ae_of_all _ fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (‖z.2‖ ^ 2)] with R hR
      simp only [tR, bR, min_eq_left hR, sub_self, ENNReal.ofReal_zero])
  simpa using this

end KineticRiesz.Impl.LaneH
