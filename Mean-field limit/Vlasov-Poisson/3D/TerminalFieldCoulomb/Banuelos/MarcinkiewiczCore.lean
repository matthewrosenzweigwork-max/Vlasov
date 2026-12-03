import TerminalFieldCoulomb.Banuelos.MarcinkiewiczAux

/-!
# Marcinkiewicz interpolation: the integration step (`b_marcinkiewicz_interp`)

If the distribution function `M` of `|Tf|` satisfies, for `t > 0`,
`M t ≤ (2A₁/t) ∫_{|f|>t}|f| + ((2A_r)^r/t^r) ∫_{|f|≤t}|f|^r`,
then `p ∫_0^∞ t^{p-1} M t dt ≤ p (2A₁/(p-1) + (2A_r)^r/(r-p)) ∫ |f|^p`, for `1 < p < r`.
-/

namespace TerminalFieldCoulomb.Banuelos

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem marcinkiewicz_integrate (g : X → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (A₁ Ar p r : ℝ)
    (hA₁ : 0 ≤ A₁) (hAr : 0 ≤ Ar) (hp : 1 < p) (hpr : p < r) (M : ℝ → ℝ≥0∞)
    (hM : ∀ t > 0, M t ≤ ENNReal.ofReal (2 * A₁ * t⁻¹) *
        (∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ) +
      ENNReal.ofReal ((2 * Ar) ^ r * t ^ (-r)) *
        (∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ r)) t ∂μ)) :
    ∫⁻ t in Ioi (0:ℝ), M t * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal (2 * A₁ / (p - 1) + (2 * Ar) ^ r / (r - p)) * ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ := by
  have h1 := lowTail μ g hg hg0 (p - 1) (by linarith)
  have h2 := highTail μ g hg hg0 p (r - p) (by linarith) (by linarith)
  simp only [sub_add_cancel, add_sub_cancel] at h1 h2
  have hL : Measurable (fun t : ℝ => ∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ) := by
    have : Measurable (fun q : ℝ × X => (Iio (g q.2)).indicator (fun _ => ENNReal.ofReal (g q.2)) q.1) := by
      have e : (fun q : ℝ × X => (Iio (g q.2)).indicator (fun _ => ENNReal.ofReal (g q.2)) q.1)
          = fun q => if q.1 < g q.2 then ENNReal.ofReal (g q.2) else 0 := by funext q; simp [indicator]
      rw [e]
      exact Measurable.ite (measurableSet_lt measurable_fst (hg.comp measurable_snd))
        (hg.comp measurable_snd).ennreal_ofReal measurable_const
    exact this.lintegral_prod_right'
  have hH : Measurable (fun t : ℝ => ∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ r)) t ∂μ) := by
    have : Measurable (fun q : ℝ × X => (Ici (g q.2)).indicator (fun _ => ENNReal.ofReal (g q.2 ^ r)) q.1) := by
      have e : (fun q : ℝ × X => (Ici (g q.2)).indicator (fun _ => ENNReal.ofReal (g q.2 ^ r)) q.1)
          = fun q => if g q.2 ≤ q.1 then ENNReal.ofReal (g q.2 ^ r) else 0 := by funext q; simp [indicator]
      rw [e]
      exact Measurable.ite (measurableSet_le (hg.comp measurable_snd) measurable_fst)
        ((hg.comp measurable_snd).pow_const _).ennreal_ofReal measurable_const
    exact this.lintegral_prod_right'
  have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 1 - 1)) *
      ∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul hL
  have hm2 : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(r - p) - 1)) *
      ∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ r)) t ∂μ) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul hH
  have e1 : ∀ t : ℝ, 0 < t → ENNReal.ofReal (2 * A₁ * t⁻¹) * ENNReal.ofReal (t ^ (p - 1))
      = ENNReal.ofReal (2 * A₁) * ENNReal.ofReal (t ^ (p - 1 - 1)) := by
    intro t ht
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_sub ht (p - 1) 1, Real.rpow_one]; field_simp
  have e2 : ∀ t : ℝ, 0 < t → ENNReal.ofReal ((2 * Ar) ^ r * t ^ (-r)) * ENNReal.ofReal (t ^ (p - 1))
      = ENNReal.ofReal ((2 * Ar) ^ r) * ENNReal.ofReal (t ^ (-(r - p) - 1)) := by
    intro t ht
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.rpow_add ht]; congr 2; ring
  calc ∫⁻ t in Ioi (0:ℝ), M t * ENNReal.ofReal (t ^ (p - 1))
      ≤ ∫⁻ t in Ioi (0:ℝ), (ENNReal.ofReal (2 * A₁) * (ENNReal.ofReal (t ^ (p - 1 - 1)) *
            ∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ)
          + ENNReal.ofReal ((2 * Ar) ^ r) * (ENNReal.ofReal (t ^ (-(r - p) - 1)) *
            ∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ r)) t ∂μ)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        refine le_trans (mul_le_mul' (hM t ht0) le_rfl) (le_of_eq ?_)
        rw [add_mul]
        congr 1
        · calc _ = (ENNReal.ofReal (2 * A₁ * t⁻¹) * ENNReal.ofReal (t ^ (p - 1))) *
              ∫⁻ x, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (g x)) t ∂μ := by ring
            _ = _ := by rw [e1 t ht0]; ring
        · calc _ = (ENNReal.ofReal ((2 * Ar) ^ r * t ^ (-r)) * ENNReal.ofReal (t ^ (p - 1))) *
              ∫⁻ x, (Ici (g x)).indicator (fun _ => ENNReal.ofReal (g x ^ r)) t ∂μ := by ring
            _ = _ := by rw [e2 t ht0]; ring
    _ = ENNReal.ofReal (2 * A₁) * (ENNReal.ofReal (1 / (p - 1)) * ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ)
          + ENNReal.ofReal ((2 * Ar) ^ r) * (ENNReal.ofReal (1 / (r - p)) * ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ) := by
        rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1, lintegral_const_mul _ hm2, h1, h2]
    _ = _ := by
        have e3 : ENNReal.ofReal (2 * A₁ / (p - 1) + (2 * Ar) ^ r / (r - p)) =
            ENNReal.ofReal (2 * A₁) * ENNReal.ofReal (1 / (p - 1)) + ENNReal.ofReal ((2 * Ar) ^ r) * ENNReal.ofReal (1 / (r - p)) := by
          have : 0 < p - 1 := by linarith
          have : 0 < r - p := by linarith
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2 <;> ring
        rw [e3]; ring

end TerminalFieldCoulomb.Banuelos
