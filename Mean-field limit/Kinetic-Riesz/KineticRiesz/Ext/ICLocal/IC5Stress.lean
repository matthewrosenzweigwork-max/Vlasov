module

public import KineticRiesz.Ext.ICProof.Statement
public import KineticRiesz.Impl.LaneI.X7gIC5a
public import KineticRiesz.Impl.LaneI.X7gPsdDet
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.IC.Applications

open MeasureTheory Metric Set KineticRiesz KineticRiesz.Impl.LaneI
open X7gIC2 X7gIC3 X7gIC5 X7gIC5a X7gPsdDet
open scoped ENNReal

variable {d : ℕ}

open X7gIC5Int X7gIC5Meas

/-- The slab can have arbitrary measurable initial labels. All entrywise
integrability, support, and positivity checks are for the discontinuous matrix. -/
theorem labelField_regular {f₀ : Phase d → ℝ} (hf0c : Continuous f₀)
    (hf0 : ∀ z, 0 ≤ f₀ z) {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d)
    {b T : ℝ} (hTb : T ≤ b) {Yi Yc : ℝ → Phase d → Phase d}
    (hYcc : Continuous fun p : ℝ × Phase d => Yc p.1 p.2)
    (hYYc : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Yi t w = Yc t w) {R C : ℝ} (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, labelDensity H f₀ Yi ν t w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, |labelDensity H f₀ Yi ν t w| ≤ C) :
    (∀ i j, Integrable (fun p => labelField H f₀ Yi ν T p i j)) ∧
      HasCompactSupport (labelField H f₀ Yi ν T) ∧ (∀ p, (labelField H f₀ Yi ν T p).PosSemidef) ∧
        ∀ {E : ℝ × Pos d → ℝ}, Continuous E →
          IntegrableOn (fun q => spatialDensity (labelDensity H f₀ Yi ν q.1) q.2 * E q)
            (Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))) := by

  have hmem : ∀ t ∈ Ioo (0 : ℝ) T, t ∈ Icc (0 : ℝ) b := fun t ht => ⟨ht.1.le, ht.2.le.trans hTb⟩
  have hjoint := measurable_hl hf0c hH ν hYcc
  have hent : ∀ i j, Measurable fun p : ℝ × Pos d => labelField H f₀ Yi ν T p i j := fun i j => by
    have e : ∀ p : ℝ × Pos d, labelField H f₀ Yi ν T p i j =
        if p.1 ∈ Ioo (0 : ℝ) T then phaseMat (fun u => labelDensity H f₀ Yc ν p.1 (p.2, u)) i j
        else 0 := fun p => by
      by_cases hp : p.1 ∈ Ioo (0 : ℝ) T
      · simp only [labelField, ite_eq_left hp]
        rw [labelDensity_congr (f₀ := f₀) H ν (hYYc p.1 (hmem _ hp))]
      · simp [labelField, hp]
    simp_rw [e]
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
      (measurable_entry (K := labelDensity H f₀ Yc ν) hjoint i j) measurable_const
  let KA := ((1 + R) ^ 2 * C) * (volume : Measure (Pos d)).real (closedBall 0 R)
  have hKA0 : 0 ≤ KA := by positivity
  have hAb : ∀ p : ℝ × Pos d, ∀ i j, |labelField H f₀ Yi ν T p i j| ≤ KA := fun p i j => by
    by_cases hp : p.1 ∈ Ioo (0 : ℝ) T
    · simp only [labelField, ite_eq_left hp]
      exact KineticRiesz.Impl.LaneI.X7gIC3Bnd.phase_bound (R := R) (C := C)
        (fun v hv => (norm_snd_le (p.2, v)).trans (hR p.1 (hmem _ hp) (p.2, v) hv))
        (fun v => hC p.1 (hmem _ hp) (p.2, v)) i j
    · simp [labelField, hp, hKA0]

  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : Pos d) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hzero : ∀ p ∉ Icc (0 : ℝ) T ×ˢ closedBall (0 : Pos d) R, labelField H f₀ Yi ν T p = 0 := by
    intro p hp
    by_cases ht : p.1 ∈ Ioo (0 : ℝ) T
    · have hx : R < ‖p.2‖ := lt_of_not_ge (fun h =>
        hp ⟨Ioo_subset_Icc_self ht, mem_closedBall_zero_iff.mpr h⟩)
      rw [labelField, ite_eq_left ht]
      exact X7gIC3Bnd.phase_zero (hR p.1 (hmem _ ht)) hx
    · simp [labelField, ht]
  refine ⟨fun i j => integrable_of_cs (hent i j) hK (fun p hp => by rw [hzero p hp]; rfl)
    (fun p _ => hAb p i j), HasCompactSupport.intro hK hzero, fun p => ?_, ?_⟩
  · by_cases ht : p.1 ∈ Ioo 0 T
    · have ht' := hmem _ ht
      rw [labelField, ite_eq_left ht]
      have hml : Measurable (labelDensity H f₀ Yi ν p.1) := by
        rw [labelDensity_congr H ν (hYYc p.1 ht')]
        exact hjoint.comp (measurable_const.prodMk measurable_id)
      have hm : Measurable (fun v => labelDensity H f₀ Yi ν p.1 (p.2,v)) :=
        hml.comp measurable_prodMk_left
      have hRv : ∀ v, labelDensity H f₀ Yi ν p.1 (p.2,v) ≠ 0 → ‖v‖ ≤ R :=
        fun v hv => (norm_snd_le (p.2,v)).trans (hR p.1 ht' _ hv)
      have hCv := fun v => hC p.1 ht' (p.2,v)
      apply phaseMat_posSemidef (fun _ => indicator_nonneg (fun z _ => hf0 z) _)
        (integrable_of_bdd hm hRv hCv)
      simp_rw [mul_comm (‖_‖ ^ 2)]
      exact integrable_mul_cont hm hRv hCv (continuous_id.norm.pow 2)
    · simp only [labelField, ht, ↓reduceIte]
      exact Matrix.PosSemidef.zero
  · intro E hE
    obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
    have hi : Integrable (fun p => labelField H f₀ Yi ν T p 0 0 * E p) :=
      integrable_mul_cont (hent 0 0) (R := L)
        (fun p hp => hL p (by by_contra h; exact hp (by rw [hzero p h]; rfl)))
        (fun p => hAb p 0 0) hE
    refine hi.integrableOn.congr_fun (fun p hp => ?_) (measurableSet_Ioo.prod MeasurableSet.univ)
    simp only [labelField, ite_eq_left hp.1, X7gIC5M.spatialDensity_eq_phaseMat]

#print axioms labelField_regular
end KineticRiesz.Pro.IC.Applications
