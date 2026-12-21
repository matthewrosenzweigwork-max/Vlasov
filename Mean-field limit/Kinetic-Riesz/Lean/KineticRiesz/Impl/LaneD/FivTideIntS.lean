module

public import KineticRiesz.Impl.LaneD.FivTideInt

/-!
# th:failure (iv), node Fiv5e: leading-term integrals at both endpoints (source l.6630-6645)

`fiv5e_integrals` (FivTideInt, staged) is the outgoing endpoint `σ = 1`. Here both endpoints at once, in the
time-reflected form used by 5e-TIDE at `σ = -1` (l.6598: "Reversal of time ... gives the other case"):
with `y_σ(t) = σ y(σ t)`, `y = (I1C2.Psi lam N k · 0).1`, `h = N^{-H}`,
`h^{-2} ∫_0^h y_σ → w_σ/2`, `h^{-3} ∫_0^h (h - t) y_σ → w_σ/6`, `w_σ = p n_σ` (`n_+` for `σ = 1`, `n_-` for `σ = -1`).
Same proof as `fiv5e_integrals`; the tail at `σ = -1` is I1-C2 (e) (`Psi_tails`) at negative times.
UNCONDITIONAL. Proof-internal helper for th:failure; no frozen statement. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG

/-- **Fiv5e at both endpoints** (time-reflected half difference `σ y(σ t)`). -/
theorem fiv5e_integrals_sigma (d : ℕ) (lam H : ℝ) (K : Set (PairParam d)) :
    0 < lam → 0 < H → IsCompact K → (∀ k ∈ K, IsPairParamDomain 0 k) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ‖(((N : ℝ) ^ (-H)) ^ 2)⁻¹ • (∫ t in (0 : ℝ)..((N : ℝ) ^ (-H)), σ • (I1C2.Psi lam N k (σ * t) 0).1) -
          (1 / 2 : ℝ) • (k.1 • (if σ = 1 then pairNPlus 0 k else pairNMinus 0 k))‖ ≤ ε ∧
      ‖(((N : ℝ) ^ (-H)) ^ 3)⁻¹ • (∫ t in (0 : ℝ)..((N : ℝ) ^ (-H)),
          ((N : ℝ) ^ (-H) - t) • σ • (I1C2.Psi lam N k (σ * t) 0).1) -
          (1 / 6 : ℝ) • (k.1 • (if σ = 1 then pairNPlus 0 k else pairNMinus 0 k))‖ ≤ ε := by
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
    with N hw ht hN1 k hk σ hσ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set h : ℝ := (N : ℝ) ^ (-H) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hN0 _
  have hb : 0 < k.2.1 := (hdom k hk).2.2.1 rfl
  set y : ℝ → Pos d := fun t => σ • (I1C2.Psi lam N k (σ * t) 0).1 with hy
  set w : Pos d := k.1 • (if σ = 1 then pairNPlus 0 k else pairNMinus 0 k) with hwdef
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hyi : IntervalIntegrable y volume 0 h :=
    (((I1C2.continuous_Psi_fst lam N k hb).comp (continuous_const.mul continuous_id)).const_smul σ).intervalIntegrable _ _
  have hC : ∀ t ∈ Icc 0 h, ‖y t‖ ≤ C * h := fun t ht0 => by
    have := (hw k hk (σ * t) (by rw [abs_mul, hσa, one_mul, abs_of_nonneg ht0.1]; exact ht0.2)).1
    simp only [hy, norm_smul, Real.norm_eq_abs, hσa, one_mul]
    exact this
  have htail : ∀ t ∈ Icc (c * h) h, ‖t⁻¹ • y t - w‖ ≤ ε' := fun t ht0 => by
    have ht0' : 0 < t := lt_of_lt_of_le (by positivity) ht0.1
    have hst : |σ * t| = t := by rw [abs_mul, hσa, one_mul, abs_of_pos ht0']
    have htl := (ht k hk (σ * t) (by rw [hst]; exact ht0.1) (by rw [hst]; exact ht0.2)).2.1
    have e1 : t⁻¹ • y t = (σ * t)⁻¹ • (I1C2.Psi lam N k (σ * t) 0).1 := by
      simp only [hy, smul_smul]
      congr 1
      rcases hσ with rfl | rfl <;> field_simp
    have e2 : (0 < σ * t) ↔ σ = 1 := by
      rcases hσ with rfl | rfl
      · simp [ht0']
      · constructor
        · intro h; nlinarith
        · intro h; norm_num at h
    rw [e1]
    by_cases h1 : σ = 1
    · have hp : 0 < σ * t := e2.2 h1
      simp only [hp, ↓reduceIte] at htl
      simpa only [hwdef, h1, ↓reduceIte] using htl
    · have hp : ¬ (0 < σ * t) := fun h => h1 (e2.1 h)
      simp only [hp, ↓reduceIte] at htl
      simpa only [hwdef, h1, ↓reduceIte] using htl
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
