module

public import KineticRiesz.Pro.LE20Tonelli
public import KineticRiesz.Impl.LaneA.ThClassKernelMoment
public import KineticRiesz.Impl.LaneP.LemEst.LE20Pt

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

noncomputable section

open KineticRiesz.Impl.LaneA.ThClass
variable {d q : ℕ}

/-- For product Lebesgue almost every pair in the positive-density sets the
orbit distance is positive. No measurability of the target gradient is needed. -/
theorem le20_ae (q : ℕ) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    {f g : Phase d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Rr M R : ℝ} (hRr : 0 ≤ Rr) (hfr : ∀ z, 0 < f z → ∀ l, planeRadius q hq l z.1 ≤ Rr)
    (hM : 0 ≤ M) (hgM : ∀ z, g z ≤ M) (hgR : ∀ z, g z ≠ 0 → ‖z.2‖ ≤ R) :
    ∀ᵐ p ∂((volume : Measure (Phase d)).prod (volume : Measure (Phase d))),
      ¬(0 < f p.1 ∧ gridDist q hq p.1.1 p.2.1 = 0 ∧ 0 < g p.2) := by
  have hD : Measurable (fun x : Phase d × Phase d => gridDist q hq x.1.1 x.2.1) :=
    by
      have hpair : Continuous (fun x : Phase d × Phase d => (x.1.1, x.2.1)) := by fun_prop
      have hcomp := (continuous_gridDist q hq).comp hpair
      simpa only [Function.comp_def] using hcomp.measurable
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const (hf.comp measurable_fst)).inter
    ((measurableSet_eq_fun hD measurable_const).inter
      (measurableSet_lt measurable_const (hg.comp measurable_snd)))).compl).mpr
  apply ae_of_all
  intro z
  by_cases hz : 0 < f z
  · have hD' : Measurable (fun y : Phase d => gridDist q hq z.1 y.1) :=
      (continuous_gridDist_left q hq z.1).measurable
    have hnull := volume_pos_inter_null hg (measurableSet_eq_fun hD' measurable_const)
      (densMeas_gridDist_eq_zero q hq hp z.1 hRr (hfr z hz) hM hg hgM hgR)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
    exact fun h => hy h.2
  · exact ae_of_all _ (fun _ h => hz h.1)

/-- Uniform envelope for the full centered force away from the null set.
The centering integral costs just the first moment. -/
theorem le20_kernel (q : ℕ) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) {s : ℝ} (hs : 0 ≤ s)
    {K : Set (Pos d)} (hK : IsCompact K) {δ R M W : ℝ} (hδ : 0 < δ)
    (hr : ∀ x ∈ K, ∀ l, δ ≤ planeRadius q hq l x)
    (hap : ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s < ((d - q : ℕ) : ℝ)) (hM : 0 ≤ M) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ {n : ℕ} (f₀ : Phase d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
      (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (j : Fin n) (t : ℝ),
      (n : ℝ) * gridWeight N side j ≤ W →
      Measurable (compDens f₀ Ψ j t) → IsProbabilityMeasure (densMeas (compDens f₀ Ψ j t)) →
      (∀ z, compDens f₀ Ψ j t z ≤ M) →
      (∀ z, compDens f₀ Ψ j t z ≠ 0 → z.1 ∈ K ∧ ‖z‖ ≤ R) →
      ∀ z z' : Phase d, z.1 ∈ K → z'.1 ∈ K → 0 < gridDist q hq z.1 z'.1 →
        ‖centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t z z'‖ ≤
          Ck * (1 + gridDist q hq z.1 z'.1 ^ (-(((d-q : ℕ) : ℝ)/2 + orbitExcess d q s))) := by
  obtain ⟨CJ, hJ⟩ := gridJ_bound d q s hs hq hp K hK δ hδ
  obtain ⟨C, Rr, _, _, hmom⟩ := exists_angAvgForce_moment d q s hs hq hp K hK δ hδ
  set a := ((d-q : ℕ) : ℝ)/2 + orbitExcess d q s
  set B := kmBound d q C Rr R M a 1 1
  have hB : B ≠ ⊤ := kmBound_ne_top d q C Rr R M a le_rfl ENNReal.one_ne_top
  have hB0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  refine ⟨|W| * (|CJ| + B.toReal), by positivity, ?_⟩
  intro n f₀ N side Ψ j t hW hf hprob hfM hfK z z' hz hz' hD
  have hzero : 0 ≤ (n : ℝ) * gridWeight N side j :=
    mul_nonneg (Nat.cast_nonneg _) (KineticRiesz.Impl.LaneA.LemEst.gridWeight_nonneg N side j)
  have hJ' := (hJ z.1 hz z'.1 hz' (hr _ hz) (hr _ hz') hD).2.2.1
  have hmom' := hmom z.1 hz (hr _ hz) R M 1 (compDens f₀ Ψ j t) hM hf hfM
    (fun y hy => (norm_snd_le y).trans (hfK y hy).2)
    (fun y hy => ⟨(hfK y hy).1, hr _ (hfK y hy).1⟩) le_rfl (by simpa using hap)
  rw [measure_univ] at hmom'
  simp only [Real.rpow_one, ofReal_norm] at hmom'
  have hm : ‖∫ y, angAvgForce s q hq z.1 y.1 ∂(densMeas (compDens f₀ Ψ j t))‖ ≤ B.toReal := by
    have h := (enorm_integral_le_lintegral_enorm _).trans hmom'
    simpa using (ENNReal.toReal_mono hB h)
  have hpos := Real.rpow_nonneg hD.le (-a)
  unfold centeredKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hzero, mul_assoc |W|]
  refine mul_le_mul (hW.trans (le_abs_self W)) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (abs_nonneg _)
  refine (add_le_add hJ' hm).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self CJ) hpos, mul_nonneg hB0 hpos, abs_nonneg CJ]

end

end KineticRiesz.Impl.LaneP.LemEst
