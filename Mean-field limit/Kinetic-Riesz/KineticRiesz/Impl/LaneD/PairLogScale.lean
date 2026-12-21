module

public import KineticRiesz.Impl.LaneD.PairI1M0

/-!
# th:failure (i), Fi5 = I1-log, step G2: the `s = 0` dilation structure

Author: worker-D. Reviewer: worker-B. Route: PRD-55 Fi5 addendum (Workers/D/FI5_PRD55_ADDENDUM.txt),
accepted with notes R1-R5 (Workers/B/REVIEW_PRD55_Fi5.md).

The log force is homogeneous of degree `-1` (`K₀(a x) = a⁻¹ K₀(x)`), so dilating positions by `c⁻¹`
and time by `γ` maps a group orbit of coupling `C` to one of coupling `C γ² / c²`. For a pair orbit at
`(lam, N)` with parameters `k = (p, b, A, B, u₀)` and any `p' > 0`, the dilation with
`c = r_N(p) / r_{N₀}(p')`, `γ = c √κ₀ / √κ` is the pair orbit at a fixed reference `(lam₀, N₀)` with
parameters `(p', b, A, B, u₀)`, stated with the frozen `pairR0`/`pairV0`/`pairTau` at `(lam₀, N₀)`
(B's note on the open question). `b` is carried unchanged in the parameters (R2).

* `pairDil`, `isGroupOrbit_dil`, `isPairOrbit_dil`, `dist_dil_le`;
* `norm_y0_le`, `norm_v0_le`: time-`0` bounds `|y(0)| ≤ r₀ (1 + |u₀| b + u₀²)`,
  `|y'(0)| ≤ √κ (b + |u₀|)` (with `norm_y_ge0`, `r₀ ≤ |y|`, this gives R1 with explicit constants).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairLogScale

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneD.PairSection KineticRiesz.Impl.LaneD.PairScale
open KineticRiesz.Impl.LaneD.PairI1M0

/-- Homogeneity of the log force: `K₀(a x) = a⁻¹ K₀(x)` for `a > 0`. -/
theorem rieszForce_smul0 {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Pos d) :
    rieszForce 0 (a • x) = a⁻¹ • rieszForce 0 x := by
  rw [rieszForce_smul ha, zero_add, Real.rpow_neg ha.le, Real.rpow_one]

theorem pairKappa0 {lam : ℝ} {N : ℕ} : pairKappa 0 lam N = lam / (2 * N) := by
  unfold pairKappa
  rw [neg_zero, zero_sub, Real.rpow_neg_one]
  ring

/-- Dilation of a group motion: positions `c⁻¹ x(γ t)`, velocities `c⁻¹ γ v(γ t)`. -/
@[expose] def pairDil {d m : ℕ} (c γ : ℝ) (w : ℝ → Config d m) : ℝ → Config d m :=
  fun t i => (c⁻¹ • (w (γ * t) i).1, (c⁻¹ * γ) • (w (γ * t) i).2)

/-- The dilated motion of a log-force group orbit with coupling `C` is a group orbit with coupling
`C γ² / c²`. -/
theorem isGroupOrbit_dil {d m : ℕ} {C c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {w : ℝ → Config d m}
    (hw : IsGroupOrbit 0 C w) : IsGroupOrbit 0 (C * γ ^ 2 / c ^ 2) (pairDil c γ w) := by
  refine ⟨fun t i j hij h => hw.1 (γ * t) i j hij
    (smul_right_injective (Pos d) (inv_ne_zero hc.ne') h), fun t => ?_⟩
  rw [hasDerivAt_pi]
  intro i
  have hi : HasDerivAt (fun u => w (γ * u) i) (γ • pairField C (rieszForce 0) (w (γ * t)) i) t := by
    have h1 := hasDerivAt_pi.1 (hw.2 (γ * t)) i
    have h2 : HasDerivAt (fun u : ℝ => γ * u) γ t := by
      simpa using (hasDerivAt_id t).const_mul γ
    exact h1.scomp t h2
  have hx := ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t hi).const_smul
    c⁻¹
  have hv := ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t
    hi).const_smul (c⁻¹ * γ)
  refine HasDerivAt.congr_deriv (hx.prodMk hv) ?_
  simp only [pairField, pairDil, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.smul_fst, Prod.smul_snd]
  refine Prod.ext ?_ ?_
  · simp only [smul_smul]
  · simp only [← smul_sub, rieszForce_smul0 (inv_pos.2 hc), ← Finset.smul_sum, smul_smul, inv_inv]
    congr 1
    field_simp

/-- **G2.** The dilation of the pair orbit at `(lam, N)` with parameters `k` is the pair orbit at the
reference `(lam₀, N₀)` with parameters `(p', k.2)` (same `b, A, B, u₀`), for every `p' > 0`. -/
theorem isPairOrbit_dil {d : ℕ} {lam lam₀ : ℝ} {N N₀ : ℕ} (hlam : 0 < lam) (hN : 0 < N)
    (hlam₀ : 0 < lam₀) (hN₀ : 0 < N₀) {k : PairParam d} (hk : IsPairParamDomain 0 k) {p' : ℝ}
    (hp' : 0 < p') {w : ℝ → Config d 2} (hw : IsPairOrbit 0 lam N k w) :
    IsPairOrbit 0 lam₀ N₀ (p', k.2)
      (pairDil (pairR0 0 lam N k.1 k.2.1 / pairR0 0 lam₀ N₀ p' k.2.1)
        (pairR0 0 lam N k.1 k.2.1 / pairR0 0 lam₀ N₀ p' k.2.1 *
          (Real.sqrt (pairKappa 0 lam₀ N₀) / Real.sqrt (pairKappa 0 lam N))) w) := by
  have hr := pairR0_pos (s := 0) hlam hN (e := k.2.1) hk.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  have hr' := pairR0_pos (s := 0) hlam₀ hN₀ (e := k.2.1) hp' (fun h => (lt_irrefl _ h).elim)
    le_rfl
  have hκ := pairKappa_pos (s := 0) hlam hN
  have hκ₀ := pairKappa_pos (s := 0) hlam₀ hN₀
  have hsκ := Real.sqrt_pos.2 hκ
  have hsκ₀ := Real.sqrt_pos.2 hκ₀
  set r := pairR0 0 lam N k.1 k.2.1
  set r' := pairR0 0 lam₀ N₀ p' k.2.1
  set c := r / r'
  set γ := c * (Real.sqrt (pairKappa 0 lam₀ N₀) / Real.sqrt (pairKappa 0 lam N))
  have hc : 0 < c := div_pos hr hr'
  have hγ : 0 < γ := mul_pos hc (div_pos hsκ₀ hsκ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN₀' : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  refine ⟨?_, ?_⟩
  · have hC : lam / N * γ ^ 2 / c ^ 2 = lam₀ / N₀ := by
      simp only [γ, mul_pow, div_pow]
      rw [Real.sq_sqrt hκ₀.le, Real.sq_sqrt hκ.le, pairKappa0, pairKappa0]
      field_simp
    rw [← hC]
    exact isGroupOrbit_dil hc hγ hw.1
  · have hτ : γ * pairTau 0 lam₀ N₀ (p', k.2).1 (p', k.2).2.1 (p', k.2).2.2.2.2 =
        pairTau 0 lam N k.1 k.2.1 k.2.2.2.2 := by
      simp only [pairTau, ↓reduceIte]
      change γ * -(k.2.2.2.2 * r' / Real.sqrt (pairKappa 0 lam₀ N₀)) =
        -(k.2.2.2.2 * r / Real.sqrt (pairKappa 0 lam N))
      simp only [γ, c]
      field_simp
    have hR : c⁻¹ * r = r' := by
      simp only [c]
      field_simp
    have hV : c⁻¹ * γ * pairV0 0 lam N k.1 k.2.1 = pairV0 0 lam₀ N₀ p' k.2.1 := by
      simp only [pairV0, ↓reduceIte, γ]
      field_simp
    have hR' : c⁻¹ * pairR0 0 lam N k.1 k.2.1 = r' := hR
    funext i
    simp only [pairDil, hτ, hw.2, pairConfig]
    change _ = ![(r' • k.2.2.1, pairV0 0 lam₀ N₀ p' k.2.1 • k.2.2.2.1),
      (-(r' • k.2.2.1), -(pairV0 0 lam₀ N₀ p' k.2.1 • k.2.2.2.1))] i
    fin_cases i <;> simp [smul_smul, smul_neg, hR', hV]

/-- Distances of dilated phases. -/
theorem dist_dil_le {d m : ℕ} {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (w w' : ℝ → Config d m)
    (t : ℝ) (i : Fin m) :
    dist (pairDil c γ w t i) (pairDil c γ w' t i) ≤
      max c⁻¹ (c⁻¹ * γ) * dist (w (γ * t) i) (w' (γ * t) i) := by
  have h1 : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
  have h2 : 0 ≤ c⁻¹ * γ := (mul_pos (inv_pos.2 hc) hγ).le
  simp only [pairDil, Prod.dist_eq, dist_smul₀, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  refine max_le ?_ ?_
  · exact (mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg (h1.trans (le_max_left _ _)))
  · exact (mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg
      (h1.trans (le_max_left _ _)))

/-! ### Time-`0` bounds (R1, explicit) -/

variable {d : ℕ} {lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}

/-- `|y'(0)| ≤ √κ (b + |u₀|)`. -/
theorem norm_v0_le (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain 0 k)
    (hw : IsPairOrbit 0 lam N k w) :
    ‖(w 0 0).2‖ ≤ Real.sqrt (pairKappa 0 lam N) * (k.2.1 + |k.2.2.2.2|) := by
  have hr := pairR0_pos (s := 0) hlam hN (e := k.2.1) hk.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  have hκ := pairKappa_pos (s := 0) hlam hN
  have hsκ := Real.sqrt_pos.2 hκ
  have h := norm_v_le0 hlam hN hk hw 0
  have ht : |0 - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| =
      |k.2.2.2.2| * pairR0 0 lam N k.1 k.2.1 / Real.sqrt (pairKappa 0 lam N) := by
    simp only [pairTau, ↓reduceIte, zero_sub, neg_neg]
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hsκ]
  rw [ht] at h
  have hv : pairV0 0 lam N k.1 k.2.1 = Real.sqrt (pairKappa 0 lam N) * k.2.1 := by
    simp [pairV0]
  rw [hv] at h
  refine h.trans_eq ?_
  have hsq := Real.sq_sqrt hκ.le
  field_simp
  rw [hsq]
  ring

/-- `|y(0)| ≤ r₀ (1 + |u₀| b + u₀²)`. -/
theorem norm_y0_le (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain 0 k)
    (hw : IsPairOrbit 0 lam N k w) :
    ‖(w 0 0).1‖ ≤ pairR0 0 lam N k.1 k.2.1 * (1 + |k.2.2.2.2| * k.2.1 + k.2.2.2.2 ^ 2) := by
  have hr := pairR0_pos (s := 0) hlam hN (e := k.2.1) hk.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  have hκ := pairKappa_pos (s := 0) hlam hN
  have hsκ := Real.sqrt_pos.2 hκ
  set τ := pairTau 0 lam N k.1 k.2.1 k.2.2.2.2
  set r := pairR0 0 lam N k.1 k.2.1
  have hτa : |τ| = |k.2.2.2.2| * r / Real.sqrt (pairKappa 0 lam N) := by
    simp only [τ, pairTau, ↓reduceIte, abs_neg]
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hsκ]
  have hv : pairV0 0 lam N k.1 k.2.1 = Real.sqrt (pairKappa 0 lam N) * k.2.1 := by
    simp [pairV0]
  set V := pairV0 0 lam N k.1 k.2.1 + pairKappa 0 lam N / r * |τ|
  have hbound : ∀ t ∈ uIcc τ 0, ‖(w t 0).2‖ ≤ V := by
    intro t ht
    refine (norm_v_le0 hlam hN hk hw t).trans ?_
    have : |t - τ| ≤ |τ| := by
      rcases le_total τ 0 with h | h
      · rw [uIcc_of_le h] at ht
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonpos h]
        linarith [ht.2]
      · rw [uIcc_of_ge h] at ht
        rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonneg h]
        linarith [ht.1]
    have hq : 0 ≤ pairKappa 0 lam N / r := (div_pos hκ hr).le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this hq)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (w t 0).1)
    (fun x _ => (pair_hasDerivAt hw.1 0 1 (by decide) x).1.hasDerivWithinAt)
    hbound (convex_uIcc τ 0) left_mem_uIcc right_mem_uIcc
  have hτ0 : ‖(w τ 0).1‖ = r := by
    rw [(pair_tau_eq hw).1, norm_smul, hk.2.2.2.1, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hVeq : V * ‖0 - τ‖ = r * (|k.2.2.2.2| * k.2.1 + k.2.2.2.2 ^ 2) := by
    simp only [V, hv, Real.norm_eq_abs, zero_sub, abs_neg, hτa]
    have hsq := Real.sq_sqrt hκ.le
    field_simp
    rw [hsq, ← sq_abs k.2.2.2.2]
    ring
  calc ‖(w 0 0).1‖ ≤ ‖(w τ 0).1‖ + ‖(w 0 0).1 - (w τ 0).1‖ := norm_le_insert' _ _
    _ ≤ r + V * ‖0 - τ‖ := by rw [hτ0]; exact add_le_add le_rfl hmv
    _ = _ := by rw [hVeq]; ring

end KineticRiesz.Impl.LaneD.PairLogScale
