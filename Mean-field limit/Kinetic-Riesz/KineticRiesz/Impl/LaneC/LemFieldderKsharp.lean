module

public import KineticRiesz.Frozen.LaneC.Sec2.Ksharp
public import KineticRiesz.Frozen.LaneC.Sec2.IsRadialCutoff

/-!
# lem:fieldder, conjunct 1: smoothness of the truncated kernel `K^♮` (eq:trunc, l.1847-1851)

Consumer: lem:fieldder conjunct 1 (the a.e. differentiability of `v_k ↦ P_i`). `B_i^{ij}` is a
finite sum of `L^♮_w(z_i(w), z_k(w))`, and `K^♮` is `C²` jointly in `(z, z')`: `K_far` and the
dyadic pieces `K_L` vanish near the origin, and the dyadic sum has finitely many nonzero terms
(`M > 0`).
-/

set_option autoImplicit false

public section

open Set Filter Topology Metric
open scoped ContDiff

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- A cut-off kernel `y ↦ c(y) • K y` that vanishes on a neighbourhood of the origin is `C²`. -/
theorem contDiff_cutoff_kernel {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {c : Pos d → ℝ} (hc : ContDiff ℝ 2 c) {G : Pos d → Pos d}
    (hG : ∀ y, y ≠ 0 → G y = c y • K y) (hG0 : G =ᶠ[𝓝 0] fun _ => 0) : ContDiff ℝ 2 G := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y = 0
  · subst hy
    exact contDiffAt_const.congr_of_eventuallyEq hG0
  · have hev : G =ᶠ[𝓝 y] fun y => c y • K y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
      exact hG y' hy'
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact hc.contDiffAt.smul (hK2.contDiffAt (isOpen_compl_singleton.mem_nhds hy))

/-- `K_r` is `C²` for `r > 0` (l.1172-1174). -/
theorem Kr_contDiff {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (Kr K χ r) := by
  have hχd : ContDiff ℝ 2 χ := hχ.1.of_le (WithTop.coe_le_coe.2 le_top)
  refine contDiff_cutoff_kernel hK2 (c := fun y => χ (r⁻¹ • y) - χ ((2 / r) • y))
    ((hχd.comp (contDiff_const_smul _)).sub (hχd.comp (contDiff_const_smul _)))
    (fun y hy => by simp [Kr, hy]) ?_
  filter_upwards [ball_mem_nhds (0 : Pos d) (half_pos hr)] with y hy'
  rw [mem_ball, dist_zero_right] at hy'
  unfold Kr
  split_ifs with h
  · rfl
  · have h1 : ‖r⁻¹ • y‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr]; linarith
    have h2 : ‖(2 / r) • y‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
        div_lt_one hr]; linarith
    rw [hχ.2.2.2.1 _ h1, hχ.2.2.2.1 _ h2, sub_self, zero_smul]

/-- `K_far` is `C²` for `r₀ > 0` (l.1173-1174). -/
theorem Kfar_contDiff {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ : ℝ} (hr₀ : 0 < r₀) : ContDiff ℝ 2 (Kfar K χ r₀) := by
  have hχd : ContDiff ℝ 2 χ := hχ.1.of_le (WithTop.coe_le_coe.2 le_top)
  refine contDiff_cutoff_kernel hK2 (c := fun y => 1 - χ (r₀⁻¹ • y))
    (contDiff_const.sub (hχd.comp (contDiff_const_smul _)))
    (fun y hy => by simp [Kfar, hy]) ?_
  filter_upwards [ball_mem_nhds (0 : Pos d) hr₀] with y hy'
  rw [mem_ball, dist_zero_right] at hy'
  unfold Kfar
  split_ifs with h
  · rfl
  · have h1 : ‖r₀⁻¹ • y‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀, inv_mul_lt_iff₀ hr₀]; linarith
    rw [hχ.2.2.2.1 _ h1, sub_self, zero_smul]

/-- A dyadic index set containing every `m` with `M ≤ 2^{-m}`, for `M > 0`. -/
theorem exists_dyadic_bound {M : ℝ} (hM : 0 < M) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hM (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun m hm => lt_of_le_of_lt ?_ hn⟩
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div_pow, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm)

/-- The dyadic sum in `K^♮` is a finite sum (`M > 0`). -/
theorem Ksharp_eq_sum (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ : ℝ) {M : ℝ} (N δ H α : ℝ)
    {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (z z' : Phase d) :
    Ksharp K χ r₀ M N δ H α z z' = Kfar K χ r₀ (z.1 - z'.1) +
      ∑ m ∈ Finset.range n, if M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ then
        (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (z.2 - z'.2))) •
          Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) else 0 := by
  unfold Ksharp
  congr 1
  refine tsum_eq_sum fun m hm => ?_
  have hmn : n ≤ m := by simpa using hm
  split_ifs with h
  · exact absurd h.1 (not_le.2 (hn m hmn))
  · rfl

/-- `K^♮` is `C²` jointly in `(z, z')` (eq:trunc), for `r₀ > 0`, `M > 0`. -/
theorem Ksharp_contDiff {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) :
    ContDiff ℝ 2 fun p : Phase d × Phase d => Ksharp K χ r₀ M N δ H α p.1 p.2 := by
  obtain ⟨n, hn⟩ := exists_dyadic_bound hM
  have hχd : ContDiff ℝ 2 χ := hχ.1.of_le (WithTop.coe_le_coe.2 le_top)
  have heq : (fun p : Phase d × Phase d => Ksharp K χ r₀ M N δ H α p.1 p.2) = fun p =>
      Kfar K χ r₀ (p.1.1 - p.2.1) +
      ∑ m ∈ Finset.range n, if M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ then
        (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (p.1.2 - p.2.2))) •
          Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (p.1.1 - p.2.1) else 0 :=
    funext fun p => Ksharp_eq_sum K χ r₀ N δ H α hn p.1 p.2
  rw [heq]
  refine ((Kfar_contDiff hχ hK2 hr₀).comp (by fun_prop)).add ?_
  refine ContDiff.sum fun m _ => ?_
  split_ifs
  · refine (contDiff_const.sub (hχd.comp ?_)).smul
      ((Kr_contDiff hχ hK2 (by positivity)).comp (by fun_prop))
    exact (contDiff_const_smul _).comp (by fun_prop)
  · exact contDiff_const

end KineticRiesz.Impl.LaneC.LemFieldderAux
