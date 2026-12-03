import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Frozen.CoulombField
import TerminalFieldCoulomb.Frozen.SpatialDensity
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Glassey.Analytic.RadialKernel

/-!
# Glassey's sup bound on the field, eq. (4.22) (supporting estimate `g_field_bound`)

For `ρ ∈ L^∞ ∩ L^{5/3}(ℝ³)`: `‖(K * ρ)(x)‖ ≤ c ‖ρ‖_∞^{4/9} ‖ρ‖_{5/3}^{5/9}` with an absolute
constant `c` (`field_bound_const`), hence the same for `E = (4π)⁻¹ K * ρ`.
No sign or integrability hypothesis on `ρ` is needed beyond `L^∞ ∩ L^{5/3}`.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

theorem ennreal_ofReal_five_thirds : ENNReal.ofReal (5 / 3 : ℝ) = (5 / 3 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- Hölder-plus-truncation estimate: for every `R > 0`,
`‖(K * h)(x)‖ ≤ 4π R ‖h‖_∞ + (2π)^{2/5} R^{-4/5} ‖h‖_{5/3}`. -/
theorem field_bound_radius (h : Space → ℝ) (hbd : MemLp h ∞ volume)
    (h53 : MemLp h (ENNReal.ofReal (5 / 3)) volume) (x : Space) {R : ℝ} (hR : 0 < R) :
    Integrable (fun y => h y • coulombForce (x - y)) ∧
      ‖∫ y, h y • coulombForce (x - y)‖ ≤
        4 * Real.pi * R * (eLpNorm h ∞ volume).toReal +
          (2 * Real.pi) ^ (2 / 5 : ℝ) * R ^ (-4 / 5 : ℝ) *
            (∫ y, ‖h y‖ ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) := by
  set M : ℝ := (eLpNorm h ∞ volume).toReal with hM
  have hMae : ∀ᵐ y, ‖h y‖ ≤ M := by
    have hfin : eLpNorm h ∞ volume ≠ ∞ := hbd.eLpNorm_lt_top.ne
    filter_upwards [enorm_ae_le_eLpNormEssSup h volume] with y hy
    rw [eLpNorm_exponent_top hbd.aestronglyMeasurable] at hfin hM
    have := ENNReal.toReal_mono hfin hy
    simpa [hM, ← ofReal_norm] using this
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set Nn : Space → ℝ := fun y => nearTrunc R (x - y) with hNn
  set A : Space → ℝ := fun y => farTrunc R (x - y) with hA
  have hNnint : Integrable Nn := (integrable_nearTrunc R).comp_sub_left x
  have hNnm : Measurable Nn := (measurable_nearTrunc R).comp (measurable_const.sub measurable_id)
  have hAm : Measurable A := (measurable_farTrunc R).comp (measurable_const.sub measurable_id)
  -- the far factor lies in `L^{5/2}`
  have hconj : (5 / 3 : ℝ).HolderConjugate (5 / 2 : ℝ) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hAmem : MemLp A (ENNReal.ofReal (5 / 2)) volume := by
    have hp0 : ENNReal.ofReal (5 / 2 : ℝ) ≠ 0 := by simp
    have hptop : ENNReal.ofReal (5 / 2 : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
    refine (integrable_norm_rpow_iff hAm.aestronglyMeasurable hp0 hptop).mp ?_
    have hint : Integrable (fun y => farPow R (x - y)) :=
      (integrable_farPow hR).comp_sub_left x
    refine hint.congr (Filter.Eventually.of_forall (fun y => ?_))
    dsimp only
    rw [ENNReal.toReal_ofReal (by norm_num), Real.norm_of_nonneg (farTrunc_nonneg _ _)]
    exact (farTrunc_rpow hR (x - y)).symm
  have hgmem : MemLp (fun y => ‖h y‖) (ENNReal.ofReal (5 / 3)) volume := h53.norm
  have := hconj.ennrealOfReal
  have hgA : Integrable (fun y => ‖h y‖ * A y) := MemLp.integrable_mul hgmem hAmem
  have hgN : Integrable (fun y => ‖h y‖ * Nn y) := by
    refine (hNnint.const_mul M).mono' ?_ ?_
    · exact hbd.aestronglyMeasurable.norm.mul hNnm.aestronglyMeasurable
    · filter_upwards [hMae] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (nearTrunc_nonneg _ _))]
      exact mul_le_mul_of_nonneg_right hy (nearTrunc_nonneg _ _)
  have hnorm : ∀ y, ‖h y • coulombForce (x - y)‖ = ‖h y‖ * Nn y + ‖h y‖ * A y := by
    intro y
    rw [norm_smul, norm_coulombForce, ← mul_add, hNn, hA]
    simp only
    rw [nearTrunc_add_farTrunc]
  have hmeas : AEStronglyMeasurable (fun y => h y • coulombForce (x - y)) volume :=
    hbd.aestronglyMeasurable.smul
      ((measurable_coulombForce'.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have hint : Integrable (fun y => h y • coulombForce (x - y)) := by
    refine (hgN.add hgA).mono' hmeas (Filter.Eventually.of_forall (fun y => ?_))
    exact le_of_eq (hnorm y)
  refine ⟨hint, ?_⟩
  -- Hölder on the far part
  have hHolder : ∫ y, ‖h y‖ * A y ≤
      (∫ y, ‖h y‖ ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) * (∫ y, A y ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) := by
    have := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Filter.Eventually.of_forall (fun y => norm_nonneg (h y)))
      (Filter.Eventually.of_forall (fun y => farTrunc_nonneg R (x - y))) hgmem hAmem
    have e1 : (1 / (5 / 3 : ℝ)) = 3 / 5 := by norm_num
    have e2 : (1 / (5 / 2 : ℝ)) = 2 / 5 := by norm_num
    rw [e1, e2] at this
    exact this
  have hFar : (∫ y, A y ^ (5 / 2 : ℝ)) = 2 * Real.pi * (R ^ 2)⁻¹ := by
    have : ∀ y, A y ^ (5 / 2 : ℝ) = farPow R (x - y) := fun y => farTrunc_rpow hR (x - y)
    simp_rw [this]
    rw [integral_sub_left_eq_self (fun z => farPow R z) volume x, integral_farPow hR]
  have hNear : ∫ y, ‖h y‖ * Nn y ≤ M * (4 * Real.pi * R) := by
    calc ∫ y, ‖h y‖ * Nn y ≤ ∫ y, M * Nn y := by
          refine integral_mono_ae hgN (hNnint.const_mul M) ?_
          filter_upwards [hMae] with y hy
          exact mul_le_mul_of_nonneg_right hy (nearTrunc_nonneg _ _)
      _ = M * (4 * Real.pi * R) := by
          rw [integral_const_mul, hNn]
          simp only
          rw [integral_sub_left_eq_self (fun z => nearTrunc R z) volume x, integral_nearTrunc hR]
  calc ‖∫ y, h y • coulombForce (x - y)‖ ≤ ∫ y, ‖h y • coulombForce (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ = (∫ y, ‖h y‖ * Nn y) + ∫ y, ‖h y‖ * A y := by
        simp_rw [hnorm]
        exact integral_add hgN hgA
    _ ≤ M * (4 * Real.pi * R) + (∫ y, ‖h y‖ ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) *
          (2 * Real.pi * (R ^ 2)⁻¹) ^ (2 / 5 : ℝ) := by
        rw [hFar] at hHolder
        exact add_le_add hNear hHolder
    _ = _ := by
        have e : (2 * Real.pi * (R ^ 2)⁻¹) ^ (2 / 5 : ℝ) =
            (2 * Real.pi) ^ (2 / 5 : ℝ) * R ^ (-4 / 5 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le]
          norm_num
        rw [e]
        ring

/-- Real-variable optimisation behind (4.22): with `R = (N/M)^{5/9}` the two terms coincide. -/
theorem optimal_radius {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    0 < N ^ (5 / 9 : ℝ) * M ^ (-5 / 9 : ℝ) ∧
    M * (N ^ (5 / 9 : ℝ) * M ^ (-5 / 9 : ℝ)) = M ^ (4 / 9 : ℝ) * N ^ (5 / 9 : ℝ) ∧
    (N ^ (5 / 9 : ℝ) * M ^ (-5 / 9 : ℝ)) ^ (-4 / 5 : ℝ) * N = M ^ (4 / 9 : ℝ) * N ^ (5 / 9 : ℝ) := by
  refine ⟨by positivity, ?_, ?_⟩
  · calc M * (N ^ (5 / 9 : ℝ) * M ^ (-5 / 9 : ℝ)) = (M ^ (1 : ℝ) * M ^ (-5 / 9 : ℝ)) * N ^ (5 / 9 : ℝ) := by
          rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hM]; norm_num
  · rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN.le, ← Real.rpow_mul hM.le]
    have e1 : (5 / 9 : ℝ) * (-4 / 5) = -4 / 9 := by norm_num
    have e2 : (-5 / 9 : ℝ) * (-4 / 5) = 4 / 9 := by norm_num
    rw [e1, e2]
    calc N ^ (-4 / 9 : ℝ) * M ^ (4 / 9 : ℝ) * N = M ^ (4 / 9 : ℝ) * (N ^ (-4 / 9 : ℝ) * N ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hN]; norm_num

/-- The absolute constant in (4.22): `4π + (2π)^{2/5}`. -/
noncomputable def fieldBoundConst : ℝ := 4 * Real.pi + (2 * Real.pi) ^ (2 / 5 : ℝ)

theorem fieldBoundConst_pos : 0 < fieldBoundConst := by
  unfold fieldBoundConst; positivity

theorem eLpNorm_five_thirds_toReal {ρ : Space → ℝ} (h53 : MemLp ρ (ENNReal.ofReal (5 / 3)) volume) :
    (eLpNorm ρ (ENNReal.ofReal (5 / 3)) volume).toReal = (∫ y, ‖ρ y‖ ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) := by
  have hp0 : ENNReal.ofReal (5 / 3 : ℝ) ≠ 0 := by simp
  have hptop : ENNReal.ofReal (5 / 3 : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [h53.eLpNorm_eq_integral_rpow_norm hp0 hptop, ENNReal.toReal_ofReal]
  · rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · refine Real.rpow_nonneg (integral_nonneg (fun y => by positivity)) _

/-- **(4.22), node `g_field_bound`.** For `ρ ∈ L^∞ ∩ L^{5/3}(ℝ³)` the field `K * ρ` is given by an
absolutely convergent integral at every point and
`‖(K * ρ)(x)‖ ≤ c ‖ρ‖_∞^{4/9} ‖ρ‖_{5/3}^{5/9}` with the absolute constant
`c = 4π + (2π)^{2/5}` (`fieldBoundConst`). -/
theorem field_bound (ρ : Space → ℝ) (hbd : MemLp ρ ∞ volume)
    (h53 : MemLp ρ (5 / 3 : ℝ≥0∞) volume) (x : Space) :
    Integrable (fun y => ρ y • coulombForce (x - y)) ∧
      ‖∫ y, ρ y • coulombForce (x - y)‖ ≤
        fieldBoundConst * (eLpNorm ρ ∞ volume).toReal ^ (4 / 9 : ℝ) *
          (eLpNorm ρ (5 / 3 : ℝ≥0∞) volume).toReal ^ (5 / 9 : ℝ) := by
  rw [← ennreal_ofReal_five_thirds] at h53 ⊢
  set M : ℝ := (eLpNorm ρ ∞ volume).toReal with hM
  set N : ℝ := (eLpNorm ρ (ENNReal.ofReal (5 / 3)) volume).toReal with hN
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNeq := eLpNorm_five_thirds_toReal h53
  refine ⟨(field_bound_radius ρ hbd h53 x one_pos).1, ?_⟩
  have hRHS0 : 0 ≤ fieldBoundConst * M ^ (4 / 9 : ℝ) * N ^ (5 / 9 : ℝ) := by
    have := fieldBoundConst_pos
    positivity
  rcases hM0.eq_or_lt with hM00 | hMp
  · -- `ρ = 0` a.e.
    have hz : ∀ᵐ y, ρ y = 0 := by
      have hfin : eLpNorm ρ ∞ volume ≠ ∞ := hbd.eLpNorm_lt_top.ne
      have h0 : eLpNorm ρ ∞ volume = 0 := by
        rcases ENNReal.toReal_eq_zero_iff _ |>.mp hM00.symm with h | h
        · exact h
        · exact absurd h hfin
      exact (eLpNorm_eq_zero_iff (by simp)).mp h0
    have : ∫ y, ρ y • coulombForce (x - y) = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hz] with y hy
      simp [hy]
    rw [this, norm_zero]; exact hRHS0
  rcases hN0.eq_or_lt with hN00 | hNp
  · have hz : ∀ᵐ y, ρ y = 0 := by
      have hfin : eLpNorm ρ (ENNReal.ofReal (5 / 3)) volume ≠ ∞ := h53.eLpNorm_lt_top.ne
      have h0 : eLpNorm ρ (ENNReal.ofReal (5 / 3)) volume = 0 := by
        rcases ENNReal.toReal_eq_zero_iff _ |>.mp hN00.symm with h | h
        · exact h
        · exact absurd h hfin
      exact (eLpNorm_eq_zero_iff (by simp)).mp h0
    have : ∫ y, ρ y • coulombForce (x - y) = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hz] with y hy
      simp [hy]
    rw [this, norm_zero]; exact hRHS0
  obtain ⟨hRpos, hR1, hR2⟩ := optimal_radius hMp hNp
  have key := (field_bound_radius ρ hbd h53 x hRpos).2
  rw [← hM, ← hNeq] at key
  calc ‖∫ y, ρ y • coulombForce (x - y)‖
      ≤ 4 * Real.pi * (N ^ (5 / 9 : ℝ) * M ^ (-5 / 9 : ℝ)) * M +
          (2 * Real.pi) ^ (2 / 5 : ℝ) * (N ^ (5 / 9 : ℝ) * M ^ (-5 / 9 : ℝ)) ^ (-4 / 5 : ℝ) * N := key
    _ = fieldBoundConst * M ^ (4 / 9 : ℝ) * N ^ (5 / 9 : ℝ) := by
        have a1 : 4 * Real.pi * (N ^ (5 / 9 : ℝ) * M ^ (-5 / 9 : ℝ)) * M =
            4 * Real.pi * (M ^ (4 / 9 : ℝ) * N ^ (5 / 9 : ℝ)) := by
          rw [← hR1]; ring
        have a2 : (2 * Real.pi) ^ (2 / 5 : ℝ) * (N ^ (5 / 9 : ℝ) * M ^ (-5 / 9 : ℝ)) ^ (-4 / 5 : ℝ) * N =
            (2 * Real.pi) ^ (2 / 5 : ℝ) * (M ^ (4 / 9 : ℝ) * N ^ (5 / 9 : ℝ)) := by
          rw [mul_assoc, hR2]
        rw [a1, a2, fieldBoundConst]
        ring

/-- **(4.22) in Glassey's normalisation** `E(x) = (4π)⁻¹ ∫ ρ(y) K(x-y) dy`:
`‖E(x)‖ ≤ ((4π)⁻¹ c) ‖ρ‖_∞^{4/9} ‖ρ‖_{5/3}^{5/9}`, with `c = fieldBoundConst` absolute. -/
theorem field_bound_E (ρ : Space → ℝ) (hbd : MemLp ρ ∞ volume)
    (h53 : MemLp ρ (5 / 3 : ℝ≥0∞) volume) (x : Space) :
    ‖(4 * Real.pi)⁻¹ • ∫ y, ρ y • coulombForce (x - y)‖ ≤
      (4 * Real.pi)⁻¹ * fieldBoundConst * (eLpNorm ρ ∞ volume).toReal ^ (4 / 9 : ℝ) *
        (eLpNorm ρ (5 / 3 : ℝ≥0∞) volume).toReal ^ (5 / 9 : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have := (field_bound ρ hbd h53 x).2
  calc (4 * Real.pi)⁻¹ * ‖∫ y, ρ y • coulombForce (x - y)‖
      ≤ (4 * Real.pi)⁻¹ * (fieldBoundConst * (eLpNorm ρ ∞ volume).toReal ^ (4 / 9 : ℝ) *
          (eLpNorm ρ (5 / 3 : ℝ≥0∞) volume).toReal ^ (5 / 9 : ℝ)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- (4.22) for the frozen field `coulombField F t` of the spatial density `ρ(t) = spatialDensity F t`,
in Glassey's normalisation `E = (4π)⁻¹ coulombField`. -/
theorem field_bound_coulombField (F : ℝ → Phase → ℝ) (t : ℝ)
    (hbd : MemLp (spatialDensity F t) ∞ volume)
    (h53 : MemLp (spatialDensity F t) (5 / 3 : ℝ≥0∞) volume) (x : Space) :
    ‖(4 * Real.pi)⁻¹ • coulombField F t x‖ ≤
      (4 * Real.pi)⁻¹ * fieldBoundConst * (eLpNorm (spatialDensity F t) ∞ volume).toReal ^ (4 / 9 : ℝ) *
        (eLpNorm (spatialDensity F t) (5 / 3 : ℝ≥0∞) volume).toReal ^ (5 / 9 : ℝ) :=
  field_bound_E (spatialDensity F t) hbd h53 x

/-- **(4.22), general-density form** (the shape consumed by the classical lane; no sign hypothesis,
so it applies verbatim to `|ρ|` and in particular to Glassey's `0 ≤ ρ`; the proof of `field_bound`
only uses `‖ρ(y)‖`). For measurable `ρ` with `|ρ| ≤ A` and `∫ |ρ|^{5/3} ≤ B`:
`‖(4π)⁻¹ ∫ ρ(y) K(x-y) dy‖ ≤ C A^{4/9} B^{1/3}`, `C` absolute. -/
theorem field_bound_general :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Space → ℝ) (A B : ℝ), Measurable ρ → (∀ y, |ρ y| ≤ A) →
      Integrable (fun y => |ρ y| ^ (5 / 3 : ℝ)) → (∫ y, |ρ y| ^ (5 / 3 : ℝ)) ≤ B →
      ∀ x, ‖(1 / (4 * Real.pi)) • ∫ y, ρ y • coulombForce (x - y)‖ ≤
        C * A ^ (4 / 9 : ℝ) * B ^ (1 / 3 : ℝ) := by
  refine ⟨(4 * Real.pi)⁻¹ * fieldBoundConst, by have := fieldBoundConst_pos; positivity, ?_⟩
  intro ρ A B hm hA hint hB x
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hI0 : 0 ≤ ∫ y, |ρ y| ^ (5 / 3 : ℝ) := integral_nonneg (fun y => by positivity)
  have hB0 : 0 ≤ B := hI0.trans hB
  have hbd : MemLp ρ ∞ volume :=
    memLp_top_of_bound hm.aestronglyMeasurable A (Filter.Eventually.of_forall (fun y => by
      simpa [Real.norm_eq_abs] using hA y))
  have h53 : MemLp ρ (5 / 3 : ℝ≥0∞) volume := by
    rw [← ennreal_ofReal_five_thirds]
    refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by simp) ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal (by norm_num)]
    simpa [Real.norm_eq_abs] using hint
  have hE := field_bound_E ρ hbd h53 x
  have hM : (eLpNorm ρ ∞ volume).toReal ≤ A := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    have := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure Space)) (f := ρ) (C := A)
      (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hA y))
    exact ENNReal.toReal_le_of_le_ofReal hA0 this
  have hN : (eLpNorm ρ (5 / 3 : ℝ≥0∞) volume).toReal ≤ B ^ (3 / 5 : ℝ) := by
    rw [← ennreal_ofReal_five_thirds, eLpNorm_five_thirds_toReal (by rwa [ennreal_ofReal_five_thirds])]
    simp only [Real.norm_eq_abs]
    exact Real.rpow_le_rpow hI0 hB (by norm_num)
  have hM0 : 0 ≤ (eLpNorm ρ ∞ volume).toReal := ENNReal.toReal_nonneg
  have hN0 : 0 ≤ (eLpNorm ρ (5 / 3 : ℝ≥0∞) volume).toReal := ENNReal.toReal_nonneg
  have e1 : (B ^ (3 / 5 : ℝ)) ^ (5 / 9 : ℝ) = B ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul hB0]; norm_num
  have hc : 0 ≤ (4 * Real.pi)⁻¹ * fieldBoundConst := by have := fieldBoundConst_pos; positivity
  rw [one_div]
  refine hE.trans ?_
  calc (4 * Real.pi)⁻¹ * fieldBoundConst * (eLpNorm ρ ∞ volume).toReal ^ (4 / 9 : ℝ) *
        (eLpNorm ρ (5 / 3 : ℝ≥0∞) volume).toReal ^ (5 / 9 : ℝ)
      ≤ (4 * Real.pi)⁻¹ * fieldBoundConst * A ^ (4 / 9 : ℝ) * (B ^ (3 / 5 : ℝ)) ^ (5 / 9 : ℝ) := by
        gcongr
    _ = _ := by rw [e1]

end TerminalFieldCoulomb.Glassey.Analytic
