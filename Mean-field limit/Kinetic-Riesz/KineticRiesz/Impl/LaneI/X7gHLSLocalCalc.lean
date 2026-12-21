module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

/-!
# X7g IC.6.3a: scalar layer-cake integral for the local shell bound

For `3 < D` and `0 < ρ`:

  `∫_{t>0} min(ρ, t^{-1/3})^D dt = D/(D-3) * ρ^(D-3)`.

This is the t-integral in the layer-cake proof of the local bound
`∫_{|z|<ρ} |z|^{-3} g(x-z) dz ≤ C ρ^{d-3} Mg(x)` (IC.6.3), with `D = d`.
The split point is `a = ρ^{-3}`, where `t^{-1/3} = ρ`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set

/-- IC.6.3a: `∫_{t>0} min(ρ, t^{-1/3})^D dt = D/(D-3) ρ^{D-3}` for `3 < D`, `0 < ρ`. -/
theorem local_layer_integral {D ρ : ℝ} (hD : 3 < D) (hρ : 0 < ρ) :
    ∫ t in Ioi (0 : ℝ), min ρ (t ^ (-(1 / 3 : ℝ))) ^ D = D / (D - 3) * ρ ^ (D - 3) := by
  set a : ℝ := ρ ^ (-3 : ℝ) with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos hρ _
  have haval : a ^ (-(1 / 3 : ℝ)) = ρ := by
    rw [ha_def, ← Real.rpow_mul hρ.le]
    norm_num
  -- pointwise: min = ρ on (0, a], min = t^{-1/3} on (a, ∞)
  have hA : ∀ t ∈ Ioc (0 : ℝ) a, min ρ (t ^ (-(1 / 3 : ℝ))) ^ D = ρ ^ D := by
    intro t ht
    have h1 : a ^ (-(1 / 3 : ℝ)) ≤ t ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (by norm_num)
    rw [haval] at h1
    rw [min_eq_left h1]
  have hB : ∀ t ∈ Ioi a, min ρ (t ^ (-(1 / 3 : ℝ))) ^ D = t ^ (-(1 / 3 : ℝ) * D) := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht
    have h1 : t ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha ht.le (by norm_num)
    rw [haval] at h1
    rw [min_eq_right h1, ← Real.rpow_mul ht0.le]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hta : t ≤ a
      · exact Or.inl ⟨h, hta⟩
      · exact Or.inr (lt_of_not_ge hta)
    · rintro (h | h)
      · exact h.1
      · exact lt_trans ha h
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := by
    refine Set.disjoint_left.2 ?_
    intro t h1 h2
    exact absurd h2 (not_lt.2 h1.2)
  have hexp : -(1 / 3 : ℝ) * D < -1 := by linarith
  have hInt1 : IntegrableOn (fun t : ℝ => min ρ (t ^ (-(1 / 3 : ℝ))) ^ D) (Ioc 0 a) := by
    refine IntegrableOn.congr_fun (integrableOn_const (C := ρ ^ D) measure_Ioc_lt_top.ne) ?_ measurableSet_Ioc
    intro t ht
    exact (hA t ht).symm
  have hInt2 : IntegrableOn (fun t : ℝ => min ρ (t ^ (-(1 / 3 : ℝ))) ^ D) (Ioi a) := by
    refine IntegrableOn.congr_fun (integrableOn_Ioi_rpow_of_lt hexp ha) ?_ measurableSet_Ioi
    intro t ht
    exact (hB t ht).symm
  have h1 : ∫ t in Ioc (0 : ℝ) a, min ρ (t ^ (-(1 / 3 : ℝ))) ^ D = a * ρ ^ D := by
    rw [setIntegral_congr_fun measurableSet_Ioc hA, setIntegral_const, Real.volume_real_Ioc_of_le ha.le]
    simp only [sub_zero, smul_eq_mul]
  have h2 : ∫ t in Ioi a, min ρ (t ^ (-(1 / 3 : ℝ))) ^ D
      = -(a ^ (-(1 / 3 : ℝ) * D + 1)) / (-(1 / 3 : ℝ) * D + 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hB, integral_Ioi_rpow_of_lt hexp ha]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hInt1 hInt2, h1, h2]
  -- a = ρ^{-3}: a ρ^D = ρ^{D-3}, a^{e+1} = ρ^{D-3} with e = -(1/3) D
  have e1 : a * ρ ^ D = ρ ^ (D - 3) := by
    rw [ha_def, ← Real.rpow_add hρ]
    congr 1
    ring
  have e2 : a ^ (-(1 / 3 : ℝ) * D + 1) = ρ ^ (D - 3) := by
    rw [ha_def, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [e1, e2]
  have hD3 : D - 3 ≠ 0 := by linarith
  have hD3' : -(1 / 3 : ℝ) * D + 1 = (3 - D) / 3 := by ring
  rw [hD3']
  have hsub : (3 - D) ≠ 0 := by linarith
  field_simp
  ring

end KineticRiesz.Impl.LaneI.X7gHLS
