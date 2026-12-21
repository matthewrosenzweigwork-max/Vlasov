module

public import KineticRiesz.Ext.ICLocal.Rescale
public import KineticRiesz.Ext.ICLocal.IC5Stress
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

/-- A pointwise-in-time bound for the dilated boundary flux. Only the mass
carries the dilation factor. -/
theorem label_boundary_le {a : ℝ} (ha : 0 < a) {h : Phase d → ℝ}
    (hm : Measurable h) (h0 : ∀ w, 0 ≤ h w) {R C : ℝ} (hR : ∀ w, h w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ w, |h w| ≤ C) {Ψ : ℝ × Pos d → Fin (d+1) → ℝ}
    (hΨ : ∀ i, Continuous (fun p => Ψ p i)) {K : ℝ}
    (hK : ∀ p i, |Ψ p i| ≤ K) (t : ℝ) :
    |∫ x, ∑ i, phaseMat (fun v => h (x,v)) 0 i * dilateTest a ha Ψ (t,x) i| ≤
      (∫ w, h w * (a + (d : ℝ) * ‖w.2‖)) * K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0)
  have hc : ∀ i, Continuous fun x => dilateTest a ha Ψ (t,x) i :=
    fun i => continuous_const.mul ((hΨ i).comp
      ((timeChange a ha).continuous.comp (continuous_const.prodMk continuous_id)))
  rw [← X7gIC5Meas.boundary_meas hm hR hC hc]
  have hi : Integrable fun w : Phase d => h w * (a + (d : ℝ) * ‖w.2‖) :=
    X7gIC5Meas.integrable_mul_cont hm hR hC
      (continuous_const.add (continuous_const.mul continuous_snd.norm))
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const K) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 w), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h0 w)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [augVec, Fin.cons_zero, Fin.cons_succ, dilateTest, timeCoeff,
    Fin.cases_zero, Fin.cases_succ, one_mul, abs_mul, abs_of_pos ha]
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hK _ _) ha.le) ?_
  calc
    _ ≤ ∑ _ : Fin d, ‖w.2‖ * K := Finset.sum_le_sum fun k _ =>
      mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w.2 k)
        (hK _ _) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem label_interior_le {a : ℝ} (ha : 0 < a) {h : ℝ → Phase d → ℝ}
    (h0 : ∀ t w, 0 ≤ h t w) {T : ℝ} {E : ℝ × Pos d → Pos d}
    (hi : IntegrableOn (fun p => spatialDensity (h p.1) p.2 * ‖E p‖)
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d)))) {Ψ : ℝ × Pos d → Fin (d+1) → ℝ}
    {K : ℝ} (hK : ∀ p i, |Ψ p i| ≤ K) :
    |∫ p in Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d)),
      ∑ k, spatialDensity (h p.1) p.2 * E p k * dilateTest a ha Ψ p k.succ| ≤
      ((d : ℝ) * ∫ p in Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d)),
        spatialDensity (h p.1) p.2 * ‖E p‖) * K := by
  rw [← integral_const_mul, ← integral_mul_const, ← Real.norm_eq_abs]
  unfold IntegrableOn at hi
  refine norm_integral_le_of_norm_le ((hi.const_mul _).mul_const K)
    (Filter.Eventually.of_forall fun p => ?_)
  have hρ : 0 ≤ spatialDensity (h p.1) p.2 := integral_nonneg fun v => h0 _ _
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, spatialDensity (h p.1) p.2 * ‖E p‖ * K := by
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [dilateTest, timeCoeff, Fin.cases_succ, one_mul, abs_mul, abs_of_nonneg hρ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (E p) k) hρ)
        (hK _ _) (abs_nonneg _) (mul_nonneg hρ (norm_nonneg _))
    _ = _ := by simp [mul_assoc]

#print axioms label_boundary_le
#print axioms label_interior_le


/-- The total variation cost after time dilation. The last term is the
interior divergence and does not have a time-scale prefactor. -/
def labelCost (a : ℝ) (s : ℝ) (f : ℝ → Phase d → ℝ) (h : ℝ → Phase d → ℝ)
    (ν : Pos d) (T : ℝ) : ℝ :=
  (∫ w, h T w * (a + (d : ℝ) * ‖w.2‖)) +
  (∫ w, h 0 w * (a + (d : ℝ) * ‖w.2‖)) +
  (d : ℝ) * ∫ p in Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d)),
    spatialDensity (h p.1) p.2 * ‖rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν)‖

/-- IC.5's application of IC.1. For every measurable set of initial labels,
with no regularity imposed on its boundary, dilate the actual Galilean
stress, estimate the two endpoint terms and the interior source separately,
and pull the determinant integral back to the original time. -/
theorem label_determinant_bound (hIC : Crosswalk.IC1Probe.serreIC1Stmt) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ}
      (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
      {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
      {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
      {Yi : ℝ → Phase d → Phase d}
      (hYi : ∀ t ∈ Set.Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
      {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d)
      {T : ℝ} (hT0 : 0 < T) (hTb : T ≤ b) {a : ℝ} (ha : 0 < a),
      ENNReal.ofReal (a ^ (1 / (d : ℝ))) *
        (∫⁻ p, ENNReal.ofReal ((labelField H f₀ Yi ν T p).det ^ (1 / (d : ℝ)))) ≤
          ENNReal.ofReal (C * (labelCost a s f (labelDensity H f₀ Yi ν) ν T) ^ (1 + 1 / (d : ℝ))) := by
  obtain ⟨C, hC, hIC1⟩ := hIC hd
  refine ⟨C, hC, ?_⟩
  intro s hs0 hsd f₀ hf0 hc₀ b hb f hf Φ hΦ Yi hYi H hH ν T hT0 hTb a ha

  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hf0c : Continuous f₀ := by
    have h0 := (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf'.smooth).continuous
    rwa [hf'.initial] at h0
  obtain ⟨Yc, R, B, hYcc, hYYc, hR0, hC0, hRC⟩ :=
    KineticRiesz.Impl.LaneI.X7gIC5Push.label_data hs hf0 hc₀ hb hf hΦ hYi
  have hlb := KineticRiesz.Impl.LaneI.X7gIC5M.label_bounds hf0 H ν hRC
  have hRlab : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, labelDensity H f₀ Yi ν t w ≠ 0 →
      ‖w‖ ≤ R + b * ‖ν‖ + ‖ν‖ := fun t ht => (hlb t ht).1
  have hClab : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, |labelDensity H f₀ Yi ν t w| ≤ B := fun t ht =>
    (hlb t ht).2
  have hR0' : 0 ≤ R + b * ‖ν‖ + ‖ν‖ := by positivity
  have hT : T ∈ Icc (0 : ℝ) b := ⟨hT0.le, hTb⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hmlab : ∀ t ∈ Icc (0 : ℝ) b, Measurable (labelDensity H f₀ Yi ν t) := fun t ht => by
    rw [KineticRiesz.Impl.LaneI.X7gIC5Int.labelDensity_congr (f₀ := f₀) H ν (hYYc t ht)]
    exact (KineticRiesz.Impl.LaneI.X7gIC5Int.measurable_hl hf0c hH ν hYcc).comp
      (measurable_const.prodMk measurable_id)
  have hnn : ∀ t w, 0 ≤ labelDensity H f₀ Yi ν t w :=
    fun _ _ => indicator_nonneg (fun z _ => hf0 z) _
  obtain ⟨hi, hc, hpsd, hinter⟩ :=
    labelField_regular hf0c hf0 hH ν hTb hYcc hYYc hR0' hC0 hRlab hClab
  obtain ⟨hi', hc', hpsd'⟩ := dilateStress_regular ha hi hc hpsd
  rw [← dilate_integral ha hd hpsd]
  refine hIC1 _ _ hi' hc' hpsd' ?_
  intro Ψ K hΨ hΨc hK
  have hΨ1 : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i) := fun i => (hΨ i).of_le (by simp)
  obtain ⟨hD, hDc⟩ := dilateTest_regular ha hΨ1 hΨc
  rw [dilate_rowDivPair ha _ hΨ1, label_slab_identity hs0 hsd hf0 hc₀ hb hf hΦ hYi hH ν hT0 hTb hD hDc]
  have hcΨ : ∀ i, Continuous (fun p => Ψ p i) := fun i => (hΨ i).continuous
  have hlast := label_boundary_le ha (hmlab T hT) (hnn T) (hRlab T hT) (hClab T hT) hcΨ hK T
  have hfirst := label_boundary_le ha (hmlab 0 h0) (hnn 0) (hRlab 0 h0) (hClab 0 h0) hcΨ hK 0
  let E := fun p : ℝ × Pos d => rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν)
  let E' := fun p : ℝ × Pos d =>
    rieszFieldSmooth s (f (projIcc 0 b hb.le p.1 : ℝ)) (p.2 + p.1 • ν)
  have hEc : Continuous E' := (X7gIC3Flow.continuous_ext_field hs hb hf).comp
    (continuous_fst.prodMk (continuous_snd.add (continuous_fst.smul continuous_const)))
  have hintE : IntegrableOn (fun p => spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 * ‖E p‖)
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))) := by
    refine (hinter hEc.norm).congr_fun (fun p hp => ?_) (measurableSet_Ioo.prod MeasurableSet.univ)
    have ht : p.1 ∈ Icc (0 : ℝ) b := ⟨hp.1.1.le, hp.1.2.le.trans hTb⟩
    simp only [E', E, projIcc_of_mem _ ht]
  have hinterior := label_interior_le ha hnn hintE hK
  unfold labelCost
  rw [add_mul, add_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add hlast hfirst)) hinterior)

#print axioms label_determinant_bound
end KineticRiesz.Pro.IC.Applications
