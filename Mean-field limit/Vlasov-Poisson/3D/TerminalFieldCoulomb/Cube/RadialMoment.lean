import Mathlib
import TerminalFieldCoulomb.Frozen.Space

/-!
# Radial second moments on `ℝ³` (supporting estimate `newton_fundamental_solution`, clause (b), tool)

For a measurable radial weight `m` with `m(‖x‖) ‖x‖²` integrable,
`∫ m(‖x‖) ⟨x,v⟩⟨x,w⟩ dx = (1/3) (∫ m(‖x‖) ‖x‖² dx) ⟨v,w⟩`.
The proof uses only `O(3)`-invariance of the volume (reflections), bilinearity and the trace
`Σ_j ⟨x,e_j⟩² = ‖x‖²`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open TerminalFieldCoulomb

section

variable {m : ℝ → ℝ}

/-- The radial bilinear form `B_m(v,w) = ∫ m(‖x‖) ⟨x,v⟩⟨x,w⟩`. -/
noncomputable def radialBil (m : ℝ → ℝ) (v w : Space) : ℝ :=
  ∫ x : Space, m ‖x‖ * (⟪x, v⟫ * ⟪x, w⟫)

theorem integrable_radial_aux (hmm : Measurable m)
    (hm : Integrable (fun x : Space => m ‖x‖ * ‖x‖ ^ 2)) (v w : Space) :
    Integrable (fun x : Space => m ‖x‖ * (⟪x, v⟫ * ⟪x, w⟫)) := by
  have hmeas : AEStronglyMeasurable (fun x : Space => m ‖x‖ * (⟪x, v⟫ * ⟪x, w⟫)) volume := by
    refine (hmm.comp measurable_norm).aestronglyMeasurable.mul ?_
    exact ((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const)).aestronglyMeasurable
  refine (hm.norm.const_mul (‖v‖ * ‖w‖)).mono' hmeas (Eventually.of_forall fun x => ?_)
  have h1 : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have h2 : |⟪x, w⟫| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
  have h3 : |⟪x, v⟫| * |⟪x, w⟫| ≤ (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm] at *
  calc |m ‖x‖| * (|⟪x, v⟫| * |⟪x, w⟫|) ≤ |m ‖x‖| * ((‖x‖ * ‖v‖) * (‖x‖ * ‖w‖)) := by gcongr
    _ = ‖v‖ * ‖w‖ * (|m ‖x‖| * ‖x‖ ^ 2) := by ring

theorem radialBil_invariant (T : Space ≃ₗᵢ[ℝ] Space) (v w : Space) :
    radialBil m (T v) (T w) = radialBil m v w := by
  unfold radialBil
  have := (T.measurePreserving).integral_comp T.toHomeomorph.measurableEmbedding
    (fun x : Space => m ‖x‖ * (⟪x, T v⟫ * ⟪x, T w⟫))
  rw [← this]
  congr 1
  funext y
  simp [LinearIsometryEquiv.inner_map_map]

theorem radialBil_eq_of_norm_eq (u v : Space) (h : ‖v‖ = ‖u‖) :
    radialBil m v v = radialBil m u u := by
  have h1 := Submodule.reflection_sub h
  rw [← h1, radialBil_invariant]

theorem radialBil_symm (v w : Space) : radialBil m v w = radialBil m w v := by
  unfold radialBil; congr 1; funext x; ring

theorem radialBil_smul (a : ℝ) (v : Space) :
    radialBil m (a • v) (a • v) = a ^ 2 * radialBil m v v := by
  unfold radialBil
  rw [← integral_const_mul]
  congr 1; funext x
  simp only [inner_smul_right]; ring

theorem radialBil_add (hmm : Measurable m)
    (hm : Integrable (fun x : Space => m ‖x‖ * ‖x‖ ^ 2)) (v w : Space) :
    radialBil m (v + w) (v + w) = radialBil m v v + 2 * radialBil m v w + radialBil m w w := by
  unfold radialBil
  have h1 := integrable_radial_aux hmm hm v v
  have h2 := integrable_radial_aux hmm hm v w
  have h3 := integrable_radial_aux hmm hm w w
  have e : (fun x : Space => m ‖x‖ * (⟪x, v + w⟫ * ⟪x, v + w⟫)) =
      fun x => (m ‖x‖ * (⟪x, v⟫ * ⟪x, v⟫) + m ‖x‖ * (⟪x, w⟫ * ⟪x, w⟫)) +
        2 * (m ‖x‖ * (⟪x, v⟫ * ⟪x, w⟫)) := by
    funext x; simp only [inner_add_right]; ring
  have a1 := integral_add (h1.add h3) (h2.const_mul 2)
  have a2 := integral_add h1 h3
  simp only [Pi.add_apply] at a1 a2
  rw [e, a1, a2, integral_const_mul]
  ring

/-- **Radial second moment.** `∫ m(‖x‖)⟨x,v⟩⟨x,w⟩ = (1/3)(∫ m(‖x‖)‖x‖²) ⟨v,w⟩`. -/
theorem radialBil_eq (hmm : Measurable m)
    (hm : Integrable (fun x : Space => m ‖x‖ * ‖x‖ ^ 2)) (v w : Space) :
    radialBil m v w = (1 / 3 * ∫ x : Space, m ‖x‖ * ‖x‖ ^ 2) * ⟪v, w⟫ := by
  set e : Space := EuclideanSpace.single 0 1 with he
  set c : ℝ := radialBil m e e with hc
  have hq : ∀ v : Space, radialBil m v v = ‖v‖ ^ 2 * c := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simp [radialBil]
    · have hn : ‖(‖v‖ • e)‖ = ‖v‖ := by
        simp [norm_smul, he]
      have := radialBil_eq_of_norm_eq (m := m) (‖v‖ • e) v hn.symm
      rw [this, radialBil_smul]
  have hpol := radialBil_add hmm hm v w
  rw [hq, hq, hq, norm_add_sq_real] at hpol
  have hc3 : 3 * c = ∫ x : Space, m ‖x‖ * ‖x‖ ^ 2 := by
    have hj : ∀ j : Fin 3, radialBil m (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = c := by
      intro j
      rw [hq, EuclideanSpace.norm_single]; simp
    have hsum : ∑ j : Fin 3, radialBil m (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        ∫ x : Space, m ‖x‖ * ‖x‖ ^ 2 := by
      unfold radialBil
      rw [← integral_finsetSum _ (fun j _ => integrable_radial_aux hmm hm _ _)]
      congr 1; funext x
      rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      congr 1
      simp [EuclideanSpace.inner_single_right, sq]
    rw [← hsum]
    simp [hj]
  rw [← hc3]
  nlinarith [hpol]

end

end TerminalFieldCoulomb.Cube
