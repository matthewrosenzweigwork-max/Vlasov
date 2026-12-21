module

public import KineticRiesz.Impl.LaneD.FivTideAvg
public import KineticRiesz.Impl.LaneG.I1C2PosD
public import KineticRiesz.Impl.LaneG.I1C2Window
public import KineticRiesz.Impl.LaneG.I1C2LogInt

/-!
# th:failure (iv), node Fiv5e: leading-term integrals on the I1-C2 witness (source l.6630-6637)

F's FIV5_IFACES v1 (676d1dbe), node 5e: uniformly on compact parameter sets, with `h = N^{-H}`,
`h^{-2} ∫_0^h y(t) dt → w/2` and `h^{-3} ∫_0^h (h - t) y(t) dt → w/6`, `y = (I1C2.Psi lam N k · 0).1`,
`w = p n_+`. From the quantitative averages (FivTideAvg) with I1-C2 (d) (`Psi_window`, `|y| ≤ C h`) and
(e) (`Psi_tails`, `y(t)/t → p n_+` on `c h ≤ t ≤ h`); `‖w‖ ≤ C + ε` comes from the tail bound at `t = h`.
Note: the integrals are parenthesised, `(∫ t in 0..h, y t) - w/2`; F's v1 text omits the parentheses, so that the
subtraction is parsed inside the integral (reported to F).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG

/-- **Fiv5e (integrals of the isolated half difference, l.6630-6637).** -/
theorem fiv5e_integrals (d : ℕ) (lam H : ℝ) (K : Set (PairParam d)) :
    0 < lam → 0 < H → IsCompact K → (∀ k ∈ K, IsPairParamDomain 0 k) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k ∈ K,
      ‖(((N : ℝ) ^ (-H)) ^ 2)⁻¹ • (∫ t in (0 : ℝ)..((N : ℝ) ^ (-H)), (I1C2.Psi lam N k t 0).1) -
          (1 / 2 : ℝ) • (k.1 • pairNPlus 0 k)‖ ≤ ε ∧
      ‖(((N : ℝ) ^ (-H)) ^ 3)⁻¹ • (∫ t in (0 : ℝ)..((N : ℝ) ^ (-H)),
          ((N : ℝ) ^ (-H) - t) • (I1C2.Psi lam N k t 0).1) - (1 / 6 : ℝ) • (k.1 • pairNPlus 0 k)‖ ≤ ε := by
  intro hlam hH hK hdom ε hε
  obtain ⟨c₀, C, -, hwin⟩ := I1C2.Psi_window hlam hH hK hdom
  set ε' : ℝ := min (ε / 2) 1 with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'2 : ε' ≤ ε / 2 := min_le_left _ _
  set c : ℝ := min 1 (ε / (2 * (2 * |C| + 1))) with hc
  have hCpos : 0 < 2 * |C| + 1 := by positivity
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c * (2 * |C| + 1) ≤ ε / 2 := by
    have : c ≤ ε / (2 * (2 * |C| + 1)) := min_le_right _ _
    calc c * (2 * |C| + 1) ≤ ε / (2 * (2 * |C| + 1)) * (2 * |C| + 1) :=
          mul_le_mul_of_nonneg_right this hCpos.le
      _ = ε / 2 := by field_simp
  filter_upwards [hwin, I1C2.Psi_tails hlam hH hK hdom c hc0 ε' hε'0, eventually_ge_atTop 1]
    with N hw ht hN1 k hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set h : ℝ := (N : ℝ) ^ (-H) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hN0 _
  have hb : 0 < k.2.1 := (hdom k hk).2.2.1 rfl
  set y : ℝ → Pos d := fun t => (I1C2.Psi lam N k t 0).1 with hy
  set w : Pos d := k.1 • pairNPlus 0 k with hwdef
  have hyi : IntervalIntegrable y volume 0 h := (I1C2.continuous_Psi_fst lam N k hb).intervalIntegrable _ _
  have hC : ∀ t ∈ Icc 0 h, ‖y t‖ ≤ C * h := fun t ht0 =>
    (hw k hk t (by rw [abs_of_nonneg ht0.1]; exact ht0.2)).1
  have htail : ∀ t ∈ Icc (c * h) h, ‖t⁻¹ • y t - w‖ ≤ ε' := fun t ht0 => by
    have ht0' : 0 < t := lt_of_lt_of_le (by positivity) ht0.1
    have := (ht k hk t (by rw [abs_of_pos ht0']; exact ht0.1)
      (by rw [abs_of_pos ht0']; exact ht0.2)).2.1
    simpa only [ht0', ↓reduceIte] using this
  have hwn : ‖w‖ ≤ |C| + 1 := by
    have hch : c * h ≤ h := by nlinarith
    have h1 := htail h ⟨hch, le_rfl⟩
    have h2 : ‖h⁻¹ • y h‖ ≤ C := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh0.le)]
      calc h⁻¹ * ‖y h‖ ≤ h⁻¹ * (C * h) :=
            mul_le_mul_of_nonneg_left (hC h ⟨hh0.le, le_rfl⟩) (inv_nonneg.2 hh0.le)
        _ = C := by field_simp
    have h3 : ‖w‖ ≤ ‖h⁻¹ • y h‖ + ‖h⁻¹ • y h - w‖ := by
      have := norm_sub_le (h⁻¹ • y h) (h⁻¹ • y h - w)
      rwa [sub_sub_cancel] at this
    linarith [le_abs_self C]
  have hfin : C * c + c * ‖w‖ + ε' ≤ ε := by
    have h1 : C * c ≤ |C| * c := mul_le_mul_of_nonneg_right (le_abs_self C) hc0.le
    have h2 : c * ‖w‖ ≤ c * (|C| + 1) := mul_le_mul_of_nonneg_left hwn hc0.le
    nlinarith
  exact ⟨(norm_avg_sub_half_le hh0 hc0 hc1 hyi hC htail).trans hfin,
    (norm_avg2_sub_sixth_le hh0 hc0 hc1 hyi hC htail).trans hfin⟩

end KineticRiesz.Impl.LaneD.Fiv5
