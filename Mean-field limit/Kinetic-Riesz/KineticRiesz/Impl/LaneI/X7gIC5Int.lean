module

public import KineticRiesz.Impl.LaneI.X7gIC5Basic
public import KineticRiesz.Impl.LaneI.X7gIC5Meas
public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Impl.LaneI.X7gIC3Bnd
public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# X7g IC.5a, measurability and integrability on the slab

The label density is only measurable (it carries `1_H`), so its joint measurability in `(t, x, u)` is obtained from a jointly
continuous version `Yc` of the inverse flow; the slab integrands are then measurable, bounded and compactly supported.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC5Int

open Set MeasureTheory Metric KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Alg KineticRiesz.Impl.LaneI.X7gIC5

variable {d : ℕ}

theorem integrable_of_cs {F : ℝ × Pos d → ℝ} (hm : Measurable F) {K : Set (ℝ × Pos d)} (hK : IsCompact K)
    (hF0 : ∀ p ∉ K, F p = 0) {B : ℝ} (hB : ∀ p ∈ K, |F p| ≤ B) : Integrable F := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine KineticRiesz.Impl.LaneI.X7gIC5Meas.integrable_of_bdd hm (R := R) (C := max B 0)
    (fun p hp => hR p (by by_contra h; exact hp (hF0 p h))) (fun p => ?_)
  by_cases hp : p ∈ K
  · exact (hB p hp).trans (le_max_left _ _)
  · rw [hF0 p hp, abs_zero]
    exact le_max_right _ _

theorem measurable_hl {f₀ : Phase d → ℝ} (hf0c : Continuous f₀) {H : Set (Phase d)}
    (hH : MeasurableSet H) (ν : Pos d) {Yc : ℝ → Phase d → Phase d}
    (hYcc : Continuous fun p : ℝ × Phase d => Yc p.1 p.2) :
    Measurable (fun q : ℝ × Phase d => labelDensity H f₀ Yc ν q.1 q.2) := by
  have hgs : Continuous fun q : ℝ × Phase d => galShift ν q.1 q.2 :=
    ((continuous_fst.comp continuous_snd).add (continuous_fst.smul continuous_const)).prodMk
      ((continuous_snd.comp continuous_snd).add continuous_const)
  have h1 : Continuous fun q : ℝ × Phase d => Yc q.1 (galShift ν q.1 q.2) :=
    hYcc.comp (continuous_fst.prodMk hgs)
  exact (hf0c.measurable.indicator hH).comp h1.measurable

theorem measurable_entry {K : ℝ → Phase d → ℝ} (hK : Measurable fun q : ℝ × Phase d => K q.1 q.2)
    (i j : Fin (d + 1)) :
    Measurable fun p : ℝ × Pos d => phaseMat (fun u => K p.1 (p.2, u)) i j := by
  have hf : Measurable fun r : (ℝ × Pos d) × Pos d =>
      augVec r.2 i * augVec r.2 j * K r.1.1 (r.1.2, r.2) :=
    ((((continuous_augVec i).comp continuous_snd).measurable.mul
      ((continuous_augVec j).comp continuous_snd).measurable).mul
      (hK.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable

theorem measurable_density {K : ℝ → Phase d → ℝ} (hK : Measurable fun q : ℝ × Phase d => K q.1 q.2) :
    Measurable fun p : ℝ × Pos d => spatialDensity (K p.1) p.2 := by
  have hf : Measurable fun r : (ℝ × Pos d) × Pos d => K r.1.1 (r.1.2, r.2) :=
    hK.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable

theorem labelDensity_congr {f₀ : Phase d → ℝ} (H : Set (Phase d)) (ν : Pos d) {Yi Yc : ℝ → Phase d → Phase d}
    {t : ℝ} (h : ∀ w, Yi t w = Yc t w) :
    labelDensity H f₀ Yi ν t = labelDensity H f₀ Yc ν t := by
  funext w
  simp only [labelDensity, h]

theorem A_integrable {f₀ : Phase d → ℝ} (hf0c : Continuous f₀) {H : Set (Phase d)} (hH : MeasurableSet H)
    (ν : Pos d) {b T : ℝ} (hTb : T ≤ b) {Yi Yc : ℝ → Phase d → Phase d}
    (hYcc : Continuous fun p : ℝ × Phase d => Yc p.1 p.2)
    (hYYc : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Yi t w = Yc t w) {R C : ℝ} (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, labelDensity H f₀ Yi ν t w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, |labelDensity H f₀ Yi ν t w| ≤ C)
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i)) :
    Integrable (fun p : ℝ × Pos d => ∑ i, ∑ j, labelField H f₀ Yi ν T p i j *
      fderiv ℝ (fun q => Ψ q i) p (dirST j)) := by
  have hmem : ∀ t ∈ Ioo (0 : ℝ) T, t ∈ Icc (0 : ℝ) b := fun t ht => ⟨ht.1.le, ht.2.le.trans hTb⟩
  have hjoint := measurable_hl hf0c hH ν hYcc
  have hent : ∀ i j, Measurable fun p : ℝ × Pos d => labelField H f₀ Yi ν T p i j := fun i j => by
    have e : ∀ p : ℝ × Pos d, labelField H f₀ Yi ν T p i j =
        if p.1 ∈ Ioo (0 : ℝ) T then phaseMat (fun u => labelDensity H f₀ Yc ν p.1 (p.2, u)) i j
        else 0 := fun p => by
      by_cases hp : p.1 ∈ Ioo (0 : ℝ) T
      · simp only [labelField, if_pos hp]
        rw [labelDensity_congr (f₀ := f₀) H ν (hYYc p.1 (hmem _ hp))]
      · simp [labelField, hp]
    simp_rw [e]
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
      (measurable_entry (K := labelDensity H f₀ Yc ν) hjoint i j) measurable_const
  have hD : ∀ i j, Continuous fun p : ℝ × Pos d => fderiv ℝ (fun q => Ψ q i) p (dirST j) := fun i j =>
    ((hΨ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDc : ∀ i j, HasCompactSupport fun p : ℝ × Pos d => fderiv ℝ (fun q => Ψ q i) p (dirST j) :=
    fun i j => (hΨc i).fderiv_apply ℝ (dirST j)
  have hDb : ∀ i j, ∃ B : ℝ, ∀ p, ‖fderiv ℝ (fun q => Ψ q i) p (dirST j)‖ ≤ B := fun i j =>
    (hD i j).bounded_above_of_compact_support (hDc i j)
  choose B hB using hDb
  set KA : ℝ := ((1 + R) ^ 2 * C) * (volume : Measure (Pos d)).real (closedBall 0 R) with hKA
  have hKA0 : 0 ≤ KA := by positivity
  have hAb : ∀ p : ℝ × Pos d, ∀ i j, |labelField H f₀ Yi ν T p i j| ≤ KA := fun p i j => by
    by_cases hp : p.1 ∈ Ioo (0 : ℝ) T
    · simp only [labelField, if_pos hp]
      exact KineticRiesz.Impl.LaneI.X7gIC3Bnd.phase_bound (R := R) (C := C)
        (fun v hv => (norm_snd_le (p.2, v)).trans (hR p.1 (hmem _ hp) (p.2, v) hv))
        (fun v => hC p.1 (hmem _ hp) (p.2, v)) i j
    · simp [labelField, hp, hKA0]
  have hmeas : Measurable fun p : ℝ × Pos d => ∑ i, ∑ j, labelField H f₀ Yi ν T p i j *
      fderiv ℝ (fun q => Ψ q i) p (dirST j) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hent i j).mul (hD i j).measurable
  refine integrable_of_cs hmeas (K := ⋃ i, tsupport fun p : ℝ × Pos d => Ψ p i)
    (isCompact_iUnion fun i => (hΨc i).isCompact) (fun p hp => ?_)
    (B := ∑ i, ∑ j, KA * |B i j|) (fun p _ => ?_)
  · have h0 : ∀ i j, fderiv ℝ (fun q => Ψ q i) p (dirST j) = 0 := fun i j => by
      have : fderiv ℝ (fun q => Ψ q i) p = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hp (mem_iUnion.2 ⟨i, h⟩))
      rw [this]
      rfl
    simp [h0]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (hAb p i j) ?_ (abs_nonneg _) hKA0
    have := hB i j p
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)

end KineticRiesz.Impl.LaneI.X7gIC5Int
