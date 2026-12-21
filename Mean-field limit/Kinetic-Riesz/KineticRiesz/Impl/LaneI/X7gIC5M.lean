module

public import KineticRiesz.Impl.LaneI.X7gIC5Basic
public import KineticRiesz.Impl.LaneI.X7gIC5Meas
public import KineticRiesz.Impl.LaneI.X7gIC5Int
public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Impl.LaneI.X7gIC3Bnd
public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# X7g IC.5a, bounds of the label density and integrability of the force term on the slab
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC5M

open Set MeasureTheory Metric KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Alg KineticRiesz.Impl.LaneI.X7gIC5

variable {d : ℕ}

theorem label_bounds {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) (H : Set (Phase d)) (ν : Pos d)
    {Yi : ℝ → Phase d → Phase d} {b R C : ℝ}
    (hRC : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, (f₀ (Yi t w) ≠ 0 → ‖w‖ ≤ R) ∧ f₀ (Yi t w) ≤ C) :
    ∀ t ∈ Icc (0 : ℝ) b, (∀ w, labelDensity H f₀ Yi ν t w ≠ 0 → ‖w‖ ≤ R + b * ‖ν‖ + ‖ν‖) ∧
      ∀ w, |labelDensity H f₀ Yi ν t w| ≤ C := fun t ht => by
  refine ⟨fun w hw => ?_, fun w => ?_⟩
  · have hmem : Yi t (galShift ν t w) ∈ H := by
      by_contra hn
      exact hw (by simp only [labelDensity, indicator_of_notMem hn])
    have hne : f₀ (Yi t (galShift ν t w)) ≠ 0 := by
      intro h0
      exact hw (by simp only [labelDensity, indicator_of_mem hmem, h0])
    have h1 := ((hRC t ht) (galShift ν t w)).1 hne
    have h2 : w = galShift ν t w - (t • ν, ν) := by
      simp [galShift]
    have h3 : ‖(t • ν, ν)‖ ≤ b * ‖ν‖ + ‖ν‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ (le_add_of_nonneg_left (mul_nonneg (ht.1.trans ht.2) (norm_nonneg _)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
    calc ‖w‖ = ‖galShift ν t w - (t • ν, ν)‖ := by rw [← h2]
      _ ≤ ‖galShift ν t w‖ + ‖(t • ν, ν)‖ := norm_sub_le _ _
      _ ≤ R + b * ‖ν‖ + ‖ν‖ := by linarith
  · have h1 := ((hRC t ht) (galShift ν t w)).2
    by_cases hmem : Yi t (galShift ν t w) ∈ H
    · simp only [labelDensity, indicator_of_mem hmem]
      rw [abs_of_nonneg (hf0 _)]
      exact h1
    · simp only [labelDensity, indicator_of_notMem hmem, abs_zero]
      exact (hf0 _).trans h1

theorem spatialDensity_eq_phaseMat (h : Phase d → ℝ) (x : Pos d) :
    spatialDensity h x = phaseMat (fun v => h (x, v)) 0 0 := by
  unfold spatialDensity phaseMat
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp [augVec]

theorem density_bound {h : Phase d → ℝ} {R C : ℝ} (hR : ∀ w, h w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ w, |h w| ≤ C) (x : Pos d) :
    |spatialDensity h x| ≤ ((1 + R) ^ 2 * C) * (volume : Measure (Pos d)).real (closedBall 0 R) := by
  rw [spatialDensity_eq_phaseMat]
  exact KineticRiesz.Impl.LaneI.X7gIC3Bnd.phase_bound
    (fun v hv => (norm_snd_le (x, v)).trans (hR (x, v) hv)) (fun v => hC (x, v)) 0 0

theorem M_integrable {s : ℝ} {f : ℝ → Phase d → ℝ} {f₀ : Phase d → ℝ} (hf0c : Continuous f₀)
    {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d) {b T : ℝ} (hTb : T ≤ b)
    {Yi Yc : ℝ → Phase d → Phase d} (hYcc : Continuous fun p : ℝ × Phase d => Yc p.1 p.2)
    (hYYc : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Yi t w = Yc t w) {R C : ℝ} (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, labelDensity H f₀ Yi ν t w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, |labelDensity H f₀ Yi ν t w| ≤ C)
    {E : ℝ → Pos d → Pos d} (hEc : Continuous fun p : ℝ × Pos d => E p.1 p.2)
    (hE : ∀ t ∈ Icc (0 : ℝ) b, E t = rieszFieldSmooth s (f t))
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i)) :
    Integrable ((Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))).indicator fun p : ℝ × Pos d =>
      ∑ k, spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 *
        rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν) k * Ψ p k.succ) := by
  have hmem : ∀ t ∈ Ioo (0 : ℝ) T, t ∈ Icc (0 : ℝ) b := fun t ht => ⟨ht.1.le, ht.2.le.trans hTb⟩
  have hjoint := KineticRiesz.Impl.LaneI.X7gIC5Int.measurable_hl hf0c hH ν hYcc
  have hE' : Continuous fun p : ℝ × Pos d => E p.1 (p.2 + p.1 • ν) :=
    hEc.comp (continuous_fst.prodMk (continuous_snd.add (continuous_fst.smul continuous_const)))
  have hEk : ∀ k : Fin d, Continuous fun p : ℝ × Pos d => E p.1 (p.2 + p.1 • ν) k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hE'
  have hΨk : ∀ k : Fin d, Continuous fun p : ℝ × Pos d => Ψ p k.succ := fun k =>
    (hΨ k.succ).continuous
  have hind : (Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))).indicator (fun p : ℝ × Pos d =>
      ∑ k, spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 *
        rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν) k * Ψ p k.succ) =
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))).indicator (fun p : ℝ × Pos d =>
      ∑ k, spatialDensity (labelDensity H f₀ Yc ν p.1) p.2 *
        E p.1 (p.2 + p.1 • ν) k * Ψ p k.succ) := by
    funext p
    by_cases hp : p ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      have h1 := hmem p.1 hp.1
      rw [KineticRiesz.Impl.LaneI.X7gIC5Int.labelDensity_congr (f₀ := f₀) H ν (hYYc p.1 h1),
        hE p.1 h1]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  rw [hind]
  have hmeas : Measurable ((Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))).indicator fun p : ℝ × Pos d =>
      ∑ k, spatialDensity (labelDensity H f₀ Yc ν p.1) p.2 *
        E p.1 (p.2 + p.1 • ν) k * Ψ p k.succ) := by
    refine Measurable.indicator ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (((KineticRiesz.Impl.LaneI.X7gIC5Int.measurable_density
      (K := labelDensity H f₀ Yc ν) hjoint)).mul (hEk k).measurable).mul (hΨk k).measurable
  set KA : ℝ := ((1 + R) ^ 2 * C) * (volume : Measure (Pos d)).real (closedBall 0 R) with hKA
  have hKA0 : 0 ≤ KA := by positivity
  have hKc : IsCompact (⋃ k : Fin d, tsupport fun p : ℝ × Pos d => Ψ p k.succ) :=
    isCompact_iUnion fun k => (hΨc k.succ).isCompact
  have hEb : ∀ k : Fin d, ∃ B : ℝ, ∀ p ∈ (⋃ k : Fin d, tsupport fun p : ℝ × Pos d => Ψ p k.succ),
      ‖E p.1 (p.2 + p.1 • ν) k‖ ≤ B := fun k =>
    hKc.exists_bound_of_continuousOn (hEk k).continuousOn
  have hΨb : ∀ k : Fin d, ∃ B : ℝ, ∀ p, ‖Ψ p k.succ‖ ≤ B := fun k =>
    (hΨk k).bounded_above_of_compact_support (hΨc k.succ)
  choose BE hBE using hEb
  choose BΨ hBΨ using hΨb
  refine KineticRiesz.Impl.LaneI.X7gIC5Int.integrable_of_cs hmeas hKc (fun p hp => ?_)
    (B := ∑ k, KA * |BE k| * |BΨ k|) (fun p hpK => ?_)
  · by_cases hpS : p ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))
    · rw [indicator_of_mem hpS]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : Ψ p k.succ = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Pos d => Ψ p k.succ)
        (fun h => hp (mem_iUnion.2 ⟨k, h⟩))
      rw [this, mul_zero]
    · exact indicator_of_notMem hpS _
  · by_cases hpS : p ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (Pos d))
    · rw [indicator_of_mem hpS]
      have h1 := hmem p.1 hpS.1
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_mul]
      have hd := density_bound (h := labelDensity H f₀ Yi ν p.1) (hR p.1 h1) (hC p.1 h1) p.2
      rw [KineticRiesz.Impl.LaneI.X7gIC5Int.labelDensity_congr (f₀ := f₀) H ν (hYYc p.1 h1)] at hd
      have hE1 := hBE k p hpK
      have hΨ1 := hBΨ k p
      rw [Real.norm_eq_abs] at hE1 hΨ1
      exact mul_le_mul (mul_le_mul hd (hE1.trans (le_abs_self _)) (abs_nonneg _) hKA0)
        (hΨ1.trans (le_abs_self _)) (abs_nonneg _) (mul_nonneg hKA0 (abs_nonneg _))
    · rw [indicator_of_notMem hpS, abs_zero]
      exact Finset.sum_nonneg fun k _ => by positivity

end KineticRiesz.Impl.LaneI.X7gIC5M
