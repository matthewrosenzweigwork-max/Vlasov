module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# th:main approximation chain, C4.3 node eq:visit (source l.5395-5408)

A path `x` in a real inner product space with velocity `v` that is `A`-Lipschitz in time (bounded acceleration) and satisfies the
transverse bound `c ≤ max ‖x t‖ ‖v t‖` on `[0,T]` spends time at most `C r` in the ball `‖x‖ < r` for `r ≤ c/2`, with the explicit
constant `C = (⌈T(2A+1)/c⌉₊ + 1) · 4/c` depending only on `T, A, c` (uniform over paths). Route = source: subdivide `[0,T]` into
pieces of length `c/(2A+1)` (velocity change `≤ c/2`); on a visited piece the projection onto the velocity `w` at a visit has
derivative `≥ ‖w‖²/2`, so the visiting times there have diameter `≤ 4r/c`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory
open scoped RealInnerProductSpace

/-- One piece: on a convex time set where the velocity varies by at most `c/2`, the times with `‖x t‖ < r` have
Lebesgue measure at most `4 r / c`. -/
theorem visit_piece {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x v : ℝ → E} {K : Set ℝ} (hK : Convex ℝ K) {c r : ℝ} (hc : 0 < c) (hrc : r ≤ c / 2)
    (hx : ∀ t ∈ K, HasDerivWithinAt x (v t) K t)
    (hv : ∀ t ∈ K, ∀ t' ∈ K, ‖v t - v t'‖ ≤ c / 2)
    (htr : ∀ t ∈ K, c ≤ max ‖x t‖ ‖v t‖) :
    volume {t | t ∈ K ∧ ‖x t‖ < r} ≤ ENNReal.ofReal (4 * r / c) := by
  rcases Set.eq_empty_or_nonempty {t | t ∈ K ∧ ‖x t‖ < r} with hS | ⟨t0, ht0K, ht0r⟩
  · rw [hS]; simp
  set w := v t0 with hw_def
  have hw : c ≤ ‖w‖ := by
    rcases le_max_iff.1 (htr t0 ht0K) with h | h
    · linarith
    · exact h
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hc hw
  set m : ℝ := ‖w‖ ^ 2 / 2 with hm_def
  have hder : ∀ t ∈ K, m ≤ ⟪w, v t⟫ := by
    intro t ht
    have h1 : ⟪w, v t⟫ = ‖w‖ ^ 2 + ⟪w, v t - w⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h2 : |⟪w, v t - w⟫| ≤ ‖w‖ * (c / 2) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv t ht t0 ht0K) (norm_nonneg _))
    have h3 := (abs_le.1 h2).1
    rw [h1, hm_def]
    nlinarith
  have hmono : MonotoneOn (fun t => ⟪w, x t⟫ - m * t) K := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg hK (f' := fun t => ⟪w, v t⟫ - m)
    · intro t ht
      exact ((innerSL ℝ w).continuous.continuousAt.comp_continuousWithinAt
        (hx t ht).continuousWithinAt).sub (continuousWithinAt_const.mul continuousWithinAt_id)
    · intro t ht
      have htK := interior_subset ht
      have h1 := ((innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt t ((hx t htK).mono interior_subset)).sub
        ((hasDerivWithinAt_id t (interior K)).const_mul m)
      convert h1 using 1 <;> first | rfl | simp
    · intro t ht
      exact sub_nonneg.2 (hder t (interior_subset ht))
  have key : ∀ t ∈ {t | t ∈ K ∧ ‖x t‖ < r}, ∀ t' ∈ {t | t ∈ K ∧ ‖x t‖ < r}, t ≤ t' → t' - t ≤ 4 * r / c := by
    rintro t ⟨htK, htr'⟩ t' ⟨ht'K, ht'r⟩ htt'
    have hmon := hmono htK ht'K htt'
    simp only at hmon
    have a1 : |⟪w, x t⟫| ≤ ‖w‖ * ‖x t‖ := abs_real_inner_le_norm _ _
    have a2 : |⟪w, x t'⟫| ≤ ‖w‖ * ‖x t'‖ := abs_real_inner_le_norm _ _
    have b1 := (abs_le.1 a1).1
    have b2 := (abs_le.1 a2).2
    have c1 : ‖w‖ * ‖x t‖ ≤ ‖w‖ * r := mul_le_mul_of_nonneg_left htr'.le (norm_nonneg _)
    have c2 : ‖w‖ * ‖x t'‖ ≤ ‖w‖ * r := mul_le_mul_of_nonneg_left ht'r.le (norm_nonneg _)
    -- m (t' - t) ≤ 2 r ‖w‖, so ‖w‖ (t' - t) ≤ 4 r, so c (t' - t) ≤ 4 r
    have d1 : ‖w‖ * (‖w‖ * (t' - t)) ≤ ‖w‖ * (4 * r) := by rw [hm_def] at hmon; nlinarith
    have d2 : ‖w‖ * (t' - t) ≤ 4 * r := le_of_mul_le_mul_left d1 hwpos
    have d3 : c * (t' - t) ≤ 4 * r := le_trans (mul_le_mul_of_nonneg_right hw (sub_nonneg.2 htt')) d2
    rw [le_div_iff₀ hc]; linarith
  calc volume {t | t ∈ K ∧ ‖x t‖ < r} ≤ Metric.ediam {t | t ∈ K ∧ ‖x t‖ < r} := Real.volume_le_diam _
    _ ≤ ENNReal.ofReal (4 * r / c) := by
      apply Metric.ediam_le
      intro t ht t' ht'
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      rcases le_total t t' with h | h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key t ht t' ht' h
      · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key t' ht' t ht h

/-- **eq:visit** (source l.5400). Bounded acceleration (`v` is `A`-Lipschitz on `[0,T]`) and the transverse bound
`c ≤ max ‖x t‖ ‖v t‖` give `|{t ∈ [0,T] : ‖x t‖ < r}| ≤ C r` for `r ≤ c/2`, with `C = (⌈T(2A+1)/c⌉₊ + 1) · 4/c`. -/
theorem visit_measure_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x v : ℝ → E} {T A c r : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hrc : r ≤ c / 2)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ‖v t - v t'‖ ≤ A * |t - t'|)
    (htr : ∀ t ∈ Icc 0 T, c ≤ max ‖x t‖ ‖v t‖) :
    volume {t | t ∈ Icc 0 T ∧ ‖x t‖ < r} ≤
      ENNReal.ofReal (((⌈T * (2 * A + 1) / c⌉₊ : ℝ) + 1) * (4 * r / c)) := by
  set h : ℝ := c / (2 * A + 1) with hh_def
  have h2A : 0 < 2 * A + 1 := by linarith
  have hpos : 0 < h := div_pos hc h2A
  have hTh : T / h = T * (2 * A + 1) / c := by rw [hh_def]; field_simp
  set N : ℕ := ⌈T * (2 * A + 1) / c⌉₊ + 1 with hN_def
  let K : ℕ → Set ℝ := fun i => Icc 0 T ∩ Icc (i * h) ((i + 1) * h)
  have hsub : {t | t ∈ Icc 0 T ∧ ‖x t‖ < r} ⊆ ⋃ i ∈ Finset.range N, {t | t ∈ K i ∧ ‖x t‖ < r} := by
    rintro t ⟨htI, htr'⟩
    have ht0 : 0 ≤ t / h := div_nonneg htI.1 hpos.le
    refine Set.mem_biUnion (x := ⌊t / h⌋₊) ?_ ⟨⟨htI, ?_, ?_⟩, htr'⟩
    · rw [Finset.coe_range, Set.mem_Iio, hN_def, Nat.lt_add_one_iff]
      apply Nat.floor_le_of_le
      calc t / h ≤ T / h := div_le_div_of_nonneg_right htI.2 hpos.le
        _ = T * (2 * A + 1) / c := hTh
        _ ≤ ⌈T * (2 * A + 1) / c⌉₊ := Nat.le_ceil _
    · have := Nat.floor_le ht0
      rwa [le_div_iff₀ hpos] at this
    · have := (Nat.lt_floor_add_one (t / h)).le
      rwa [div_le_iff₀ hpos] at this
  have hpiece : ∀ i, volume {t | t ∈ K i ∧ ‖x t‖ < r} ≤ ENNReal.ofReal (4 * r / c) := by
    intro i
    apply visit_piece ((convex_Icc _ _).inter (convex_Icc _ _)) hc hrc
    · intro t ht
      exact (hx t ht.1).mono inter_subset_left
    · intro t ht t' ht'
      have hd : |t - t'| ≤ h := by
        rw [abs_le]; constructor <;> nlinarith [ht.2.1, ht.2.2, ht'.2.1, ht'.2.2]
      calc ‖v t - v t'‖ ≤ A * |t - t'| := hv t ht.1 t' ht'.1
        _ ≤ A * h := mul_le_mul_of_nonneg_left hd hA
        _ ≤ c / 2 := by
          rw [hh_def, mul_div_assoc', div_le_div_iff₀ h2A two_pos]; nlinarith
    · intro t ht
      exact htr t ht.1
  calc volume {t | t ∈ Icc 0 T ∧ ‖x t‖ < r}
      ≤ volume (⋃ i ∈ Finset.range N, {t | t ∈ K i ∧ ‖x t‖ < r}) := measure_mono hsub
    _ ≤ ∑ i ∈ Finset.range N, volume {t | t ∈ K i ∧ ‖x t‖ < r} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal (4 * r / c) := Finset.sum_le_sum fun i _ => hpiece i
    _ = ENNReal.ofReal (((⌈T * (2 * A + 1) / c⌉₊ : ℝ) + 1) * (4 * r / c)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ← Nat.cast_add_one, ENNReal.ofReal_natCast]

end KineticRiesz.Impl.LaneE.C4
