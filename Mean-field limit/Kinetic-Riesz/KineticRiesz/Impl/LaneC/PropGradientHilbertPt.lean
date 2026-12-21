module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertScale
public import KineticRiesz.Impl.LaneC.PropGradientHilbertSums
public import KineticRiesz.Impl.LaneC.ShiftsUDVal

/-!
# prop:gradient G2 (b), part 1: pointwise scale bound for `L♮`, and the finite Cauchy–Schwarz step

* `Lsharp_norm_scales`: `‖L♮_u(a,b)‖ ≤ B + Σ_{M ≤ L ≤ r₀} A L^{-α} 1{|a.1 − b.1| ≤ 2L}` (eq:trunc pieces:
  `K_far` bounded, `|1 − χ| ≤ 1`, `K_L` of size `A L^{-α}` supported in `|y| ≤ 2L`; the mean term bounded).
* `enn_sq_sum_le`: `(Σ X)² ≤ (Σ c)(Σ X²/c)` in `ℝ≥0∞` (Sedrakyan), used in place of Minkowski over scales.
* `scale_branch_one`, `scale_branch_two`: the exponent identities `L^{-2α} L^d = L^{-2e}` and
  `L^{-2α} L^{d+1} H^{-1} = (H^{-1/2} L^{x_*})²` (with `α = d/2 + e`, `x_* = 1/2 − e`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

theorem indicator_closedBall_comm (a b : Pos d) (ρ : ℝ) :
    (closedBall b ρ).indicator (1 : Pos d → ℝ) a = (closedBall a ρ).indicator (1 : Pos d → ℝ) b := by
  by_cases h : dist a b ≤ ρ
  · rw [indicator_of_mem (mem_closedBall.2 h), indicator_of_mem (mem_closedBall.2 ((dist_comm b a).le.trans h)),
      Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem (fun h' => h (mem_closedBall.1 h')),
      indicator_of_notMem (fun h' => h ((dist_comm a b).le.trans (mem_closedBall.1 h')))]

theorem ofReal_indicator_one (S : Set (Pos d)) (x : Pos d) :
    ENNReal.ofReal (S.indicator (1 : Pos d → ℝ) x) = S.indicator (1 : Pos d → ℝ≥0∞) x := by
  by_cases h : x ∈ S
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

/-- Pointwise scale decomposition of `K♮` (eq:trunc). -/
theorem Ksharp_norm_scales (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) {α r₀ : ℝ} (hαs : 1 + s ≤ α) (hr₀ : 0 < r₀) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ ∀ (N δ H M : ℝ) (n : ℕ),
      (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) → ∀ a b : Phase d,
      ‖Ksharp K χ r₀ M N δ H α a b‖ ≤ B +
        ∑ m ∈ (Finset.range n).filter
            (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
          A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
            (closedBall b.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ) a.1 := by
  obtain ⟨B, hB0, hB⟩ := LemFieldderAux.Kfar_bdd_lip hd hs hKreg hK hχ hr₀
  obtain ⟨A, hA0, hA⟩ := Kr_quant hd hs hKreg hK hχ hαs hr₀
  refine ⟨B, A, hB0, hA0, fun N δ H M n hn a b => ?_⟩
  rw [LemFieldderAux.Ksharp_eq_sum K χ r₀ N δ H α hn a b, Finset.sum_filter]
  refine (norm_add_le _ _).trans (add_le_add (hB _ 0).1 ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun m _ => ?_)))
  set L : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hL
  have hLpos : 0 < L := by positivity
  split_ifs with hc
  · have hχm := PairFlow.radialCutoff_mem_Icc hχ ((deltaL N δ H α L)⁻¹ • (a.2 - b.2))
    rw [norm_smul]
    have h1 : ‖1 - χ ((deltaL N δ H α L)⁻¹ • (a.2 - b.2))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hχm.1, hχm.2]
    have hKr := hA L hLpos hc.2 (a.1 - b.1)
    by_cases hin : a.1 ∈ closedBall b.1 (2 * L)
    · rw [indicator_of_mem hin, Pi.one_apply, mul_one]
      exact (mul_le_mul h1 hKr.1 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    · rw [indicator_of_notMem hin, mul_zero]
      have hfar : 2 * L < ‖a.1 - b.1‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hin; exact hin
      rw [(hKr.2.2 (Or.inr hfar)).1, norm_zero, mul_zero]
  · rw [norm_zero]

/-- Pointwise scale decomposition of `L♮_u` (`K♮` minus its `f_u`-mean). -/
theorem Lsharp_norm_scales (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ ∀ (κ K₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ n : ℕ, (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) → ∀ u ∈ Icc (0 : ℝ) T,
      ∀ a b : Phase d,
      ‖Lsharp K χ r₀ M N δ H (alpha d e) (f u) a b‖ ≤ B +
        ∑ m ∈ (Finset.range n).filter
            (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
          A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-(alpha d e)) *
            (closedBall b.1 (2 * (2 : ℝ) ^ (-(m : ℝ)))).indicator (1 : Pos d → ℝ) a.1 := by
  obtain ⟨B, A, hB0, hA0, hKs⟩ := Ksharp_norm_scales hd hs hKreg hK hχ hαs hr₀
  obtain ⟨Cm, hCm, hmean⟩ := ShiftsAux.mean_norm_le hd hs hKreg hK hχ hαs hr₀ hw hf
  refine ⟨B + Cm, A, by linarith, hA0, fun κ K₀ δ N H M hreg n hn u hu a b => ?_⟩
  unfold Lsharp
  refine (norm_sub_le _ _).trans ?_
  have h1 := hKs N δ H M n hn a b
  have h2 := hmean κ K₀ δ N H M hreg u hu a
  linarith

/-- Finite Cauchy–Schwarz (Sedrakyan) in `ℝ≥0∞`. -/
theorem enn_sq_sum_le {ι : Type*} (S : Finset ι) (X : ι → ℝ≥0∞) (c : ι → ℝ≥0)
    (hc : ∀ i ∈ S, 0 < c i) :
    (∑ i ∈ S, X i) ^ 2 ≤ (∑ i ∈ S, (c i : ℝ≥0∞)) * ∑ i ∈ S, X i ^ 2 / (c i : ℝ≥0∞) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hX : ∀ i ∈ S, X i ≠ ⊤
  · have key := Finset.sq_sum_div_le_sum_sq_div S (fun i => (X i).toNNReal) hc
    have hcpos : 0 < ∑ i ∈ S, c i := Finset.sum_pos hc hne
    rw [div_le_iff₀ hcpos] at key
    have hcast := ENNReal.coe_le_coe.2 key
    have eX : ∀ i ∈ S, ((X i).toNNReal : ℝ≥0∞) = X i := fun i hi => ENNReal.coe_toNNReal (hX i hi)
    have e1 : (((∑ i ∈ S, (X i).toNNReal) ^ 2 : ℝ≥0) : ℝ≥0∞) = (∑ i ∈ S, X i) ^ 2 := by
      push_cast; rw [Finset.sum_congr rfl eX]
    have e2 : (((∑ i ∈ S, (X i).toNNReal ^ 2 / c i) * ∑ i ∈ S, c i : ℝ≥0) : ℝ≥0∞) =
        (∑ i ∈ S, X i ^ 2 / (c i : ℝ≥0∞)) * ∑ i ∈ S, (c i : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum, ENNReal.ofNNReal_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ENNReal.coe_div (hc i hi).ne', ENNReal.coe_pow, eX i hi]
    rw [e1, e2, mul_comm] at hcast
    exact hcast
  · push Not at hX
    obtain ⟨i, hi, hXi⟩ := hX
    have hci : (c i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hc i hi).ne'
    have htop : ∑ j ∈ S, X j ^ 2 / (c j : ℝ≥0∞) = ⊤ := by
      refine top_unique ((le_of_eq ?_).trans (Finset.single_le_sum (fun j _ => zero_le) hi))
      rw [hXi, ENNReal.top_pow two_ne_zero, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]
    have hsum : (∑ j ∈ S, (c j : ℝ≥0∞)) ≠ 0 :=
      (lt_of_lt_of_le (pos_iff_ne_zero.2 hci)
        (Finset.single_le_sum (f := fun j => (c j : ℝ≥0∞)) (fun j _ => zero_le) hi)).ne'
    rw [htop, ENNReal.mul_top hsum]
    exact le_top

theorem enn_add_sq_le (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  have h := enn_sq_sum_le (Finset.univ : Finset (Fin 2)) ![x, y] (fun _ => 1) (fun _ _ => one_pos)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ENNReal.coe_one, div_one] at h
  refine h.trans (le_of_eq ?_)
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, mul_add]

theorem scale_branch_one {e L : ℝ} (hL : 0 < L) :
    (L ^ (-(alpha d e))) ^ 2 * L ^ d = (L ^ (-e)) ^ 2 := by
  rw [← Real.rpow_natCast L d, ← Real.rpow_natCast (L ^ (-(alpha d e))) 2,
    ← Real.rpow_natCast (L ^ (-e)) 2, ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le,
    ← Real.rpow_add hL]
  congr 1
  unfold alpha; push_cast; ring

theorem scale_branch_two {e L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    (L ^ (-(alpha d e))) ^ 2 * L ^ (d + 1) * H⁻¹ = (H ^ (-(1 / 2 : ℝ)) * L ^ xStar e) ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast (H ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hH.le,
    ← Real.rpow_natCast L (d + 1), ← Real.rpow_natCast (L ^ (-(alpha d e))) 2,
    ← Real.rpow_natCast (L ^ xStar e) 2, ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le,
    ← Real.rpow_add hL]
  have hH1 : H ^ (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = H⁻¹ := by
    rw [show (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = -1 by push_cast; ring, Real.rpow_neg_one]
  rw [hH1, mul_comm (H⁻¹) _]
  congr 2
  unfold alpha xStar; push_cast; ring

end KineticRiesz.Impl.LaneC.PropGradientAux
