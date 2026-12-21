module

public import KineticRiesz.Impl.LaneH.GavgPotBranch

/-! # Lane H checked helpers: lem:gavg chain, node G10 (potential energy), limits and averaging
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `branch_pot_le`: from the per-sample bound `|T - U| ≤ γU + σ` to the mean error against `I`;
* `selfSigma_split`, `tendsto_selfSigma_zero`, `tendsto_gammaS`, `tendsto_theta`, `ell_rpow_neg`:
  the parameter limits (`σ(A,0) = O((1+A)^{-s})`, `γ(θ) → 0`, `ℓ/B → 0`, `ℓ^{-s} = L`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

theorem branch_pot_le {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    {T U : Ω → ℝ} (hUm : Measurable U) {γ σ Iη I : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hTU : ∀ᵐ ω ∂π, |T ω - U ω| ≤ γ * U ω + σ) :
    ∫⁻ ω, ‖T ω - I‖ₑ ∂π ≤ ENNReal.ofReal γ * (ENNReal.ofReal |Iη| + ∫⁻ ω, ‖U ω - Iη‖ₑ ∂π) +
      ENNReal.ofReal σ + ∫⁻ ω, ‖U ω - Iη‖ₑ ∂π + ENNReal.ofReal |Iη - I| := by
  set e : Ω → ℝ≥0∞ := fun ω => ‖U ω - Iη‖ₑ
  have he : Measurable e := (hUm.sub measurable_const).enorm
  have hpt : ∀ᵐ ω ∂π, ‖T ω - I‖ₑ ≤
      ((ENNReal.ofReal γ * (ENNReal.ofReal |Iη| + e ω) + ENNReal.ofReal σ) + e ω) +
        ENNReal.ofReal |Iη - I| := hTU.mono fun ω hω => by
    simp only [e, Real.enorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← ENNReal.ofReal_mul hγ, ← ENNReal.ofReal_add (by positivity) hσ,
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |T ω - I| ≤ |T ω - U ω| + |U ω - Iη| + |Iη - I| := by
      calc |T ω - I| = |(T ω - U ω) + (U ω - Iη) + (Iη - I)| := by ring_nf
        _ ≤ |(T ω - U ω) + (U ω - Iη)| + |Iη - I| := abs_add_le _ _
        _ ≤ _ := by linarith [abs_add_le (T ω - U ω) (U ω - Iη)]
    have h2 : U ω ≤ |Iη| + |U ω - Iη| := by
      linarith [le_abs_self Iη, le_abs_self (U ω - Iη)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hγ]
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const,
    lintegral_add_left (f := fun ω => ENNReal.ofReal γ * (ENNReal.ofReal |Iη| + e ω) +
      ENNReal.ofReal σ) ((measurable_const.mul (measurable_const.add he)).add measurable_const),
    lintegral_add_right _ measurable_const,
    lintegral_const_mul _ (f := fun ω => ENNReal.ofReal |Iη| + e ω) (measurable_const.add he),
    lintegral_add_left (f := fun _ => ENNReal.ofReal |Iη|) measurable_const, lintegral_const,
    lintegral_const, lintegral_const, measure_univ, mul_one, mul_one, mul_one]

theorem selfSigma_split (s C A e R : ℝ) :
    selfSigma d s C A e R = (1 / s) * (C * (1 + A) ^ (-(d : ℝ)) *
        ((1 + A) ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) + (1 + A) ^ (-s)) +
      e * ((1 / s) * ((volume (Metric.closedBall (0 : Pos d) R)).toReal *
        ((1 + A) ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) +
        (1 + A) ^ (-s) * (volume (Metric.closedBall (0 : Phase d) R)).toReal)) := by
  unfold selfSigma; ring

theorem tendsto_selfSigma_zero {s : ℝ} (hs : 0 < s) (C : ℝ) :
    Tendsto (fun A : ℝ => (1 / s) * (C * (1 + A) ^ (-(d : ℝ)) *
        ((1 + A) ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) + (1 + A) ^ (-s)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun A : ℝ => (1 + A) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := (h1.const_mul ((1 / s) * (C * KineticRiesz.LaneA.nearConst d (s - 1) + 1)))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
  have hpos : 0 < 1 + A := by linarith
  have e : (1 + A) ^ (-(d : ℝ)) * (1 + A) ^ ((d : ℝ) - s) = (1 + A) ^ (-s) := by
    rw [← Real.rpow_add hpos]; ring_nf
  have e2 : C * (1 + A) ^ (-(d : ℝ)) * ((1 + A) ^ ((d : ℝ) - s) *
      KineticRiesz.LaneA.nearConst d (s - 1)) =
      C * KineticRiesz.LaneA.nearConst d (s - 1) * ((1 + A) ^ (-(d : ℝ)) * (1 + A) ^ ((d : ℝ) - s)) := by
    ring
  rw [e2, e]; ring

theorem tendsto_gammaS (s : ℝ) : Tendsto (gammaS s) (𝓝 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun θ : ℝ => (1 - θ) ^ (-s)) 0 :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
  have h2 : ContinuousAt (fun θ : ℝ => (1 + θ) ^ (-s)) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
  have h := ((h1.sub (continuousAt_const (y := (1 : ℝ)))).add
    ((continuousAt_const (y := (1 : ℝ))).sub h2)).tendsto
  have h' : Tendsto (fun θ : ℝ => ((1 - θ) ^ (-s) - 1) + (1 - (1 + θ) ^ (-s))) (𝓝 0)
      (𝓝 (((1 - (0 : ℝ)) ^ (-s) - 1) + (1 - (1 + (0 : ℝ)) ^ (-s)))) := h
  have hv : ((1 - (0 : ℝ)) ^ (-s) - 1) + (1 - (1 + (0 : ℝ)) ^ (-s)) = 0 := by norm_num
  rw [hv] at h'
  exact h'

theorem tendsto_theta {s D : ℝ} (hDs : D < 1 / s) (κ : ℝ) :
    Tendsto (fun L : ℕ => κ * (L : ℝ) ^ (-1 / s) / (4 * (L : ℝ) ^ (-D))) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℕ => (L : ℝ) ^ (D - 1 / s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / s - D))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have e : D - 1 / s = -(1 / s - D) := by ring
    rw [e]; exact h1.comp tendsto_natCast_atTop_atTop
  have h2 := ht.const_mul (κ / 4)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have e : (L : ℝ) ^ (-1 / s) = (L : ℝ) ^ (D - 1 / s) * (L : ℝ) ^ (-D) := by
    rw [← Real.rpow_add hLpos]; ring_nf
  rw [e]
  field_simp [(Real.rpow_pos_of_pos hLpos (-D)).ne']

theorem ell_rpow_neg {s : ℝ} (hs : 0 < s) (L : ℕ) : ((L : ℝ) ^ (-1 / s)) ^ (-s) = L := by
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  have : -1 / s * -s = 1 := by field_simp
  rw [this, Real.rpow_one]

end KineticRiesz.Impl.LaneH
