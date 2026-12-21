module

public import KineticRiesz.Impl.LaneO.Packet.DKernel
public import KineticRiesz.Impl.LaneD.RegularAvgCutoff

/-! # Lane O checked helper: lem:packet S-A3 (`far_kernel_bound`)
Author: worker-O (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: C.
Statement of record: Workers/H/notes/P12_P16_SPLIT.txt, item S-A3 (amended sha c81ea916…), source l.7563-7577
("derivatives falling on the cutoff are supported on `r ≤ |x| ≤ 2r` and each costs at most `C/r`").
With `g₂ := (1 - cut r) * g_s`, `cut r` the staged cutoff of `LaneD.RegularAvgCutoff`, `g_s = rieszPotential s`:
* `contDiff_far`: `g₂` is `C^∞` on all of `E`;
* `norm_iteratedFDeriv_far_le_pos`: for every order `k` and every `r > 0` (not only `r ≤ 1`),
  `‖D^k g₂ z‖ ≤ K ‖z‖^(-s-k) 1_{r ≤ ‖z‖}` with `K` independent of `r` (Leibniz, S-A2 and `r⁻¹ ≤ 2 ‖z‖⁻¹` on the transition shell);
* `far_kernel_bound`: the plan's form (`k ∈ {1,2}`, `r ∈ (0,1]`).
Uses S-A2 (`LaneO.Packet.DKernel`, unstaged at the time of writing). No frozen statement; no hypothesis beyond `0 < s`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneO.Packet

open Set Metric Filter Topology KineticRiesz KineticRiesz.Impl.LaneD.RegularAvg

variable {d : ℕ}

/-- `cut r` is `C^∞`. -/
theorem contDiff_cut (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cut (d := d) r) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Pos d => (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y)) :=
    (bump0 : ContDiffBump (0 : Pos d)).contDiff.comp (contDiff_const_smul r⁻¹)
  exact h

/-- Every iterated derivative of the fixed bump is bounded. -/
theorem exists_bound_iteratedFDeriv_bump0 (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ j (bump0 : ContDiffBump (0 : Pos d)) y‖ ≤ C := by
  have hc : Continuous (iteratedFDeriv ℝ j (bump0 : ContDiffBump (0 : Pos d))) :=
    (bump0 : ContDiffBump (0 : Pos d)).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support
    ((bump0 : ContDiffBump (0 : Pos d)).hasCompactSupport.iteratedFDeriv j)
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

/-- Scaling the argument costs `c^j` in the `j`-th derivative (no smoothness needed). -/
theorem norm_iteratedFDeriv_comp_smul_le {c : ℝ} (hc : 0 < c) (f : Pos d → ℝ) (j : ℕ) (z : Pos d) :
    ‖iteratedFDeriv ℝ j (fun y => f (c • y)) z‖ ≤ ‖iteratedFDeriv ℝ j f (c • z)‖ * c ^ j := by
  let g : Pos d ≃L[ℝ] Pos d := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  have hg : ∀ y, g y = c • y := fun y => by
    simp [g, ContinuousLinearEquiv.smulLeft_apply_apply]
  have hgnorm : ‖(g : Pos d →L[ℝ] Pos d)‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun y => ?_
    rw [ContinuousLinearEquiv.coe_coe, hg, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hfun : (f ∘ g) = fun y => f (c • y) := by funext y; simp [Function.comp_apply, hg]
  have h1 := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := z) (mem_univ _) j
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hfun, hg z] at h1
  rw [h1]
  have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j f (c • z)) (fun _ : Fin j => (g : Pos d →L[ℝ] Pos d))
  have h4 : ∏ _i : Fin j, ‖(g : Pos d →L[ℝ] Pos d)‖ ≤ c ^ j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hgnorm j
  exact h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))

/-- Derivatives of the cutoff cost `r⁻¹` each. -/
theorem norm_iteratedFDeriv_cut_le {r : ℝ} (hr : 0 < r) (j : ℕ) {C : ℝ}
    (hC : ∀ y, ‖iteratedFDeriv ℝ j (bump0 : ContDiffBump (0 : Pos d)) y‖ ≤ C) (z : Pos d) :
    ‖iteratedFDeriv ℝ j (cut (d := d) r) z‖ ≤ C * (r⁻¹) ^ j := by
  have h := norm_iteratedFDeriv_comp_smul_le (inv_pos.2 hr) (bump0 : Pos d → ℝ) j z
  exact h.trans (mul_le_mul_of_nonneg_right (hC _) (pow_nonneg (inv_nonneg.2 hr.le) _))

/-- The cutoff is locally constant `1` inside the ball of radius `r`: no derivatives there. -/
theorem iteratedFDeriv_cut_eq_zero_of_lt {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : j ≠ 0) {z : Pos d}
    (hz : ‖z‖ < r) : iteratedFDeriv ℝ j (cut (d := d) r) z = 0 := by
  have hev : (cut (d := d) r) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with y hy
    exact cut_eq_one hr (mem_ball_zero_iff.1 hy).le
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj]
  rfl

/-- The cutoff vanishes outside the ball of radius `2r`. -/
theorem iteratedFDeriv_cut_eq_zero_of_gt {r : ℝ} (hr : 0 < r) (j : ℕ) {z : Pos d}
    (hz : 2 * r < ‖z‖) : iteratedFDeriv ℝ j (cut (d := d) r) z = 0 := by
  have hev : (cut (d := d) r) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {y : Pos d | 2 * r < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact cut_eq_zero hr (le_of_lt hy)
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

/-- On `‖z‖ ≥ r` the derivatives of `1 - cut r` of order `j ≥ 1` cost `C_j 2^j ‖z‖^(-j)`. -/
theorem norm_iteratedFDeriv_one_sub_cut_le {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : j ≠ 0) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ y, ‖iteratedFDeriv ℝ j (bump0 : ContDiffBump (0 : Pos d)) y‖ ≤ C)
    {z : Pos d} (hz : r ≤ ‖z‖) :
    ‖iteratedFDeriv ℝ j (fun y : Pos d => 1 - cut (d := d) r y) z‖ ≤ C * (2 ^ j * (‖z‖⁻¹) ^ j) := by
  have hzpos : 0 < ‖z‖ := hr.trans_le hz
  have hsub : iteratedFDeriv ℝ j (fun y : Pos d => 1 - cut (d := d) r y) z =
      -iteratedFDeriv ℝ j (cut (d := d) r) z := by
    have hcon : ContDiffAt ℝ (j : WithTop ℕ∞) (cut (d := d) r) z :=
      (contDiff_cut r).contDiffAt.of_le (by exact_mod_cast le_top)
    have h0 := iteratedFDeriv_sub_apply (i := j) (f := fun _ : Pos d => (1 : ℝ)) (g := cut (d := d) r)
      (x := z) contDiffAt_const hcon
    have e : (fun y : Pos d => 1 - cut (d := d) r y) = (fun _ : Pos d => (1 : ℝ)) - cut (d := d) r := rfl
    rw [e, h0, iteratedFDeriv_const_of_ne hj]
    simp
  rw [hsub, norm_neg]
  rcases lt_or_ge (2 * r) ‖z‖ with h2 | h2
  · rw [iteratedFDeriv_cut_eq_zero_of_gt hr j h2, norm_zero]
    positivity
  · refine (norm_iteratedFDeriv_cut_le hr j hC z).trans ?_
    have hinv : r⁻¹ ≤ 2 * ‖z‖⁻¹ := by
      rw [inv_le_comm₀ hr (by positivity), mul_inv_rev, inv_inv]
      linarith
    have : (r⁻¹) ^ j ≤ 2 ^ j * (‖z‖⁻¹) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 hr.le) hinv j
    exact mul_le_mul_of_nonneg_left this hC0

/-- **`g₂ = (1 - cut r) g_s` is `C^∞` on all of `E`.** -/
theorem contDiff_far {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Pos d => (1 - cut r z) * rieszPotential s z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hev : (fun z : Pos d => (1 - cut r z) * rieszPotential s z) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [ball_mem_nhds (0 : Pos d) hr] with y hy
      rw [mem_ball_zero_iff] at hy
      simp [cut_eq_one hr hy.le]
    exact (contDiffAt_const).congr_of_eventuallyEq hev
  · exact ((contDiff_const.sub (contDiff_cut r)).contDiffAt).mul
      ((contDiffOn_rieszPotential hs).contDiffAt (isOpen_compl_singleton.mem_nhds hz))

/-- Power bookkeeping `(x⁻¹)^i · x^(-s-(k-i)) = x^(-s-k)`. -/
theorem inv_pow_mul_rpow {x s : ℝ} (hx : 0 < x) {i k : ℕ} (hik : i ≤ k) :
    (x⁻¹) ^ i * x ^ (-s - ((k - i : ℕ) : ℝ)) = x ^ (-s - (k : ℝ)) := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
  congr 1
  push_cast [Nat.cast_sub hik]
  ring

/-- **S-A3 core.** For every order `k` there is one constant `K` such that for every `r > 0`
and all `z`, `‖D^k ((1 - cut r) g_s) z‖ ≤ K ‖z‖^(-s-k)` if `r ≤ ‖z‖` and `= 0` otherwise. -/
theorem norm_iteratedFDeriv_far_le_pos {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → ∀ z : Pos d,
      ‖iteratedFDeriv ℝ k (fun z : Pos d => (1 - cut r z) * rieszPotential s z) z‖ ≤
        K * ‖z‖ ^ (-s - (k : ℝ)) * Set.indicator {z : Pos d | r ≤ ‖z‖} (fun _ => (1 : ℝ)) z := by
  have hA : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ j (bump0 : ContDiffBump (0 : Pos d)) y‖ ≤ C :=
    fun j => exists_bound_iteratedFDeriv_bump0 j
  have hB : ∀ j : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Pos d, z ≠ 0 →
      ‖iteratedFDeriv ℝ j (rieszPotential s) z‖ ≤ K * ‖z‖ ^ (-s - (j : ℝ)) :=
    fun j => norm_iteratedFDeriv_rieszPotential_le hs j
  choose A hA0 hAb using hA
  choose B hB0 hBb using hB
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (1 + A i * 2 ^ i) * B (k - i), ?_, ?_⟩
  · refine Finset.sum_nonneg fun i _ => ?_
    have := hA0 i
    have := hB0 (k - i)
    positivity
  intro r hr z
  by_cases hzr : r ≤ ‖z‖
  swap
  · -- inside the ball of radius `r` the function vanishes identically
    have hzlt : ‖z‖ < r := not_le.1 hzr
    have hev : (fun z : Pos d => (1 - cut r z) * rieszPotential s z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzlt)] with y hy
      simp [cut_eq_one hr (mem_ball_zero_iff.1 hy).le]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    rw [Set.indicator_of_notMem (by simpa using hzr)]
    simp
  rw [Set.indicator_of_mem (by simpa using hzr), mul_one]
  have hzpos : 0 < ‖z‖ := hr.trans_le hzr
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
  have hopen : IsOpen ({(0 : Pos d)}ᶜ : Set (Pos d)) := isOpen_compl_singleton
  have hzm : z ∈ ({(0 : Pos d)}ᶜ : Set (Pos d)) := hz0
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Pos d => 1 - cut (d := d) r y) {(0 : Pos d)}ᶜ :=
    (contDiff_const.sub (contDiff_cut r)).contDiffOn
  have hleib := norm_iteratedFDerivWithin_mul_le hf (contDiffOn_rieszPotential (d := d) hs)
    hopen.uniqueDiffOn hzm (n := k) (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hopen hzm] at hleib
  refine hleib.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hterm : ‖iteratedFDeriv ℝ i (fun y : Pos d => 1 - cut (d := d) r y) z‖ ≤
      (1 + A i * 2 ^ i) * (‖z‖⁻¹) ^ i := by
    rcases Nat.eq_zero_or_pos i with h0 | hipos
    · subst h0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, pow_zero, mul_one, mul_one]
      have h1 : |1 - cut (d := d) r z| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [cut_nonneg (d := d) r z, cut_le_one (d := d) r z]
      linarith [hA0 0]
    · refine (norm_iteratedFDeriv_one_sub_cut_le hr hipos.ne' (hA0 i) (hAb i) hzr).trans ?_
      have hp : 0 ≤ (‖z‖⁻¹) ^ i := pow_nonneg (inv_nonneg.2 hzpos.le) _
      have hAi := hA0 i
      calc A i * (2 ^ i * (‖z‖⁻¹) ^ i) = (A i * 2 ^ i) * (‖z‖⁻¹) ^ i := by ring
        _ ≤ (1 + A i * 2 ^ i) * (‖z‖⁻¹) ^ i :=
          mul_le_mul_of_nonneg_right (by linarith) hp
  have hg := hBb (k - i) z hz0
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : Pos d => 1 - cut (d := d) r y) z‖ *
        ‖iteratedFDeriv ℝ (k - i) (rieszPotential (d := d) s) z‖
      ≤ (k.choose i : ℝ) * ((1 + A i * 2 ^ i) * (‖z‖⁻¹) ^ i) *
        (B (k - i) * ‖z‖ ^ (-s - ((k - i : ℕ) : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hterm (by positivity)) hg (norm_nonneg _) ?_
        have := hA0 i
        positivity
    _ = (k.choose i : ℝ) * (1 + A i * 2 ^ i) * B (k - i) *
          ((‖z‖⁻¹) ^ i * ‖z‖ ^ (-s - ((k - i : ℕ) : ℝ))) := by ring
    _ = (k.choose i : ℝ) * (1 + A i * 2 ^ i) * B (k - i) * ‖z‖ ^ (-s - (k : ℝ)) := by
        rw [inv_pow_mul_rpow hzpos hik]

/-- **S-A3 `far_kernel_bound`** (plan statement): for `k ∈ {1,2}` there is `K` such that for all
`r ∈ (0,1]`, `g₂ = (1 - cut r) g_s` is `C^∞` on `E` and `‖D^k g₂ z‖ ≤ K ‖z‖^(-s-k) 1_{‖z‖ ≥ r}`. -/
theorem far_kernel_bound {s : ℝ} (hs : 0 < s) (k : ℕ) (_hk1 : 1 ≤ k) (_hk2 : k ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Pos d => (1 - cut r z) * rieszPotential s z) ∧
      ∀ z : Pos d,
        ‖iteratedFDeriv ℝ k (fun z : Pos d => (1 - cut r z) * rieszPotential s z) z‖ ≤
          K * ‖z‖ ^ (-s - (k : ℝ)) * Set.indicator {z : Pos d | r ≤ ‖z‖} (fun _ => (1 : ℝ)) z := by
  obtain ⟨K, hK0, hK⟩ := norm_iteratedFDeriv_far_le_pos (d := d) hs k
  exact ⟨K, hK0, fun r hr _ => ⟨contDiff_far hs hr, hK r hr⟩⟩

end KineticRiesz.Impl.LaneO.Packet
