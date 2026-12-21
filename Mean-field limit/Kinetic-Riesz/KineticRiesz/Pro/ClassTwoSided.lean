module
public import KineticRiesz.Pro.ClassForceBoth
/-! Row and column control of the centered force on the comparison support. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass
variable {E : Type*} [MeasurableSpace E] {d : ℕ}

lemma centered_one {m : Measure E} [IsProbabilityMeasure m] {A W : ℝ≥0∞}
    {J G : E → Pos d} {w : ℝ} (hw : ‖w‖ₑ ≤ W)
    (hJ : ∫⁻ x, ‖J x‖ₑ ∂m ≤ A) (hG : ∀ᵐ x ∂m, ‖G x‖ₑ ≤ A) :
    ∫⁻ x, ‖w • (J x - G x)‖ₑ ∂m ≤ W * (A + A) := by
  calc
    _ ≤ ∫⁻ x, ‖w‖ₑ * (‖J x‖ₑ + A) ∂m := by
      refine lintegral_mono_ae (hG.mono fun x hx => ?_)
      rw [enorm_smul]
      exact mul_le_mul_right (enorm_sub_le.trans (add_le_add le_rfl hx)) _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_add_right _ measurable_const,
        lintegral_const,measure_univ,mul_one]
      exact mul_le_mul' hw (add_le_add hJ le_rfl)

lemma centered_schur {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A W : ℝ≥0∞} (J : E → E → Pos d) (w : ℝ) (hw : ‖w‖ₑ ≤ W)
    (hx : ∀ᵐ x ∂μ, ∫⁻ y, ‖J x y‖ₑ ∂ν ≤ A)
    (hy : ∀ᵐ y ∂ν, ∫⁻ x, ‖J x y‖ₑ ∂μ ≤ A) :
    let K := fun x y => w • (J x y - ∫ z, J x z ∂ν)
    (∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ W * (A + A)) ∧
    (∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ W * (A + A)) := by
  have hc := hx.mono fun x h => (enorm_integral_le_lintegral_enorm (J x)).trans h
  refine ⟨?_,?_⟩
  · filter_upwards [hx,hc] with x hx' hc'
    exact centered_one (J := J x) (G := fun _ => ∫ z, J x z ∂ν) hw hx' (ae_of_all _ fun _ => hc')
  · filter_upwards [hy] with y hy'
    exact centered_one (J := fun x => J x y) (G := fun x => ∫ z, J x z ∂ν) hw hy' hc

theorem force_schur {q : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hq : 2 * q ≤ d)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (R M W : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f g : Phase d → ℝ),
      Measurable f → Measurable g → IsProbabilityMeasure (densMeas f) →
      IsProbabilityMeasure (densMeas g) →
      (∀ z, f z ≤ M) → (∀ z, g z ≤ M) →
      (∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) → (∀ z, g z ≠ 0 → ‖z.2‖ ≤ R) →
      (∀ z, f z ≠ 0 → z.1 ∈ K ∧ ∀ j, δ ≤ planeRadius q hq j z.1) →
      (∀ z, g z ≠ 0 → z.1 ∈ K ∧ ∀ j, δ ≤ planeRadius q hq j z.1) →
      (∀ᵐ z ∂densMeas f, 0 < f z) → (∀ᵐ z ∂densMeas g, 0 < g z) →
      ∀ w : ℝ, 0 ≤ w → w ≤ W →
      let J := fun (x y : Phase d) => angAvgForce s q hq x.1 y.1
      let k := fun x y => w • (J x y - ∫ z, J x z ∂densMeas g)
      (∀ᵐ x ∂densMeas f, ∫⁻ y, ‖k x y‖ₑ ∂densMeas g ≤ C) ∧
      (∀ᵐ y ∂densMeas g, ∫⁻ x, ‖k x y‖ₑ ∂densMeas f ≤ C) := by
  obtain ⟨C,Rr,_,_,h1⟩ := exists_angAvgForce_moment d q s hs0 hq hp K hK δ hδ
  obtain ⟨D,Rd,_,_,h2⟩ := exists_reverse_moment d q s hs0 hq hp K hK δ hδ
  let a := ((d-q : ℕ) : ℝ)/2 + orbitExcess d q s
  let A := kmBound d q C Rr R M a 1 1 + reverseBound d q D Rd R M a 1 1
  have ha : a * 1 < ((d-q : ℕ) : ℝ) := by
    have h : (2:ℝ) ≤ ((d-q : ℕ) : ℝ) := by exact_mod_cast hp
    unfold a; linarith
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨kmBound_ne_top _ _ _ _ _ _ _ le_rfl ENNReal.one_ne_top,
    reverseBound_ne_top _ _ _ _ _ _ _ le_rfl ENNReal.one_ne_top⟩
  refine ⟨ENNReal.ofReal W * (A+A), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hA,hA⟩),?_⟩
  intro f g hf hg hf' hg' hfM hgM hfR hgR hfK hgK hfa hga w hw hw' J
  refine centered_schur J w ?_ ?_ ?_
  · rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hw]
    exact ENNReal.ofReal_le_ofReal hw'
  · filter_upwards [hfa] with x hx
    obtain ⟨hx1,hx2⟩ := hfK x hx.ne'
    apply le_trans _ (le_add_right le_rfl)
    simpa only [J,Real.rpow_one,ofReal_norm,measure_univ] using
      h1 x.1 hx1 hx2 R M 1 g hM hg hgM hgR hgK le_rfl ha
  · filter_upwards [hga] with y hy
    obtain ⟨hy1,hy2⟩ := hgK y hy.ne'
    apply le_trans _ (le_add_left le_rfl)
    simpa only [J,Real.rpow_one,ofReal_norm,measure_univ] using
      h2 y.1 hy1 hy2 R M 1 f hM hf hfM hfR hfK le_rfl ha

#print axioms force_schur
end KineticRiesz.Pro.Class.Triple
