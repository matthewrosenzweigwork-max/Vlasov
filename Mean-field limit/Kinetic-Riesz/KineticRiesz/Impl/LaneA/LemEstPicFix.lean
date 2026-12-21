module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# lem:est LE-8h-1 (author A): Picard fixed point under an exponentially weighted contraction

The abstract fixed-point step of the LE-8 route (Workers/A/notes/LE8_ROUTE.txt, 8h; PRD-80). `𝒯` maps a class `U` of
time-dependent maps `ℝ → α → β` into itself. `𝒯` contracts the exponentially weighted sup distance on `[0,T]` with
factor `κ < 1`: whenever `‖F u x - F' u x‖ ≤ A e^{b u}` on `[0,T]`, also `‖𝒯F t x - 𝒯F' t x‖ ≤ κ A e^{b t}`. This is the
form of the 8g contraction, with `κ = W Λ fieldConst(R) e^{(1+L)T} / b`. Assume further that `U` is closed under uniform
limits on `[0,T]` up to modification off `[0,T]`. This is condition C-4 of the PRD-80 review, and the closedness
hypothesis `hclosed` below is stated content. Then `𝒯` has a fixed point in `U` on `[0,T]`.
Proof: the iterates `𝒯^[k] F₀` satisfy `‖F_{k+1} - F_k‖ ≤ D₀ κ^k e^{b t}`, so they converge uniformly on `[0,T]`
(`cauchySeq_of_le_geometric`, `dist_le_of_le_geometric_of_tendsto`). The limit is in `U` by `hclosed`, and it is fixed
because `‖𝒯F - F‖ ≤ ‖𝒯F - 𝒯F_k‖ + ‖F_{k+1} - F‖ ≤ 2 D₀ e^{b t} κ^k / (1 - κ)` for every `k`.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneA.LemEstPicFix

/-- **LE-8h-1.** Fixed point of an exponentially weighted contraction on a class closed under uniform limits. -/
theorem pic_fixed {α β : Type*} [NormedAddCommGroup β] [CompleteSpace β]
    (U : Set (ℝ → α → β)) (𝒯 : (ℝ → α → β) → (ℝ → α → β)) {T b κ D0 : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hD00 : 0 ≤ D0) {F0 : ℝ → α → β} (hF0 : F0 ∈ U)
    (hinv : ∀ F ∈ U, 𝒯 F ∈ U)
    (hcontr : ∀ F ∈ U, ∀ F' ∈ U, ∀ A : ℝ, 0 ≤ A →
      (∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖F u x - F' u x‖ ≤ A * Real.exp (b * u)) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖𝒯 F t x - 𝒯 F' t x‖ ≤ κ * A * Real.exp (b * t))
    (hD0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖𝒯 F0 t x - F0 t x‖ ≤ D0 * Real.exp (b * t))
    (hclosed : ∀ (Fs : ℕ → ℝ → α → β) (F : ℝ → α → β), (∀ k, Fs k ∈ U) →
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖Fs k t x - F t x‖ ≤ ε) →
      ∃ F' ∈ U, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, F' t x = F t x) :
    ∃ F ∈ U, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, 𝒯 F t x = F t x := by
  set Fs : ℕ → ℝ → α → β := fun k => 𝒯^[k] F0 with hFs
  have hFsU : ∀ k, Fs k ∈ U := by
    intro k
    induction k with
    | zero => exact hF0
    | succ k ih =>
      show 𝒯^[k + 1] F0 ∈ U
      rw [Function.iterate_succ_apply']
      exact hinv _ ih
  have hFs_succ : ∀ k, Fs (k + 1) = 𝒯 (Fs k) := fun k => Function.iterate_succ_apply' 𝒯 k F0
  have hstep : ∀ k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖Fs (k + 1) t x - Fs k t x‖ ≤
      D0 * κ ^ k * Real.exp (b * t) := by
    intro k
    induction k with
    | zero =>
      intro t ht x
      simpa [hFs] using hD0 t ht x
    | succ k ih =>
      intro t ht x
      rw [show Fs (k + 1 + 1) t x - Fs (k + 1) t x = 𝒯 (Fs (k + 1)) t x - 𝒯 (Fs k) t x by
        rw [hFs_succ (k + 1), hFs_succ k]]
      have h := hcontr _ (hFsU (k + 1)) _ (hFsU k) (D0 * κ ^ k) (mul_nonneg hD00 (pow_nonneg hκ0 k))
        ih t ht x
      calc ‖𝒯 (Fs (k + 1)) t x - 𝒯 (Fs k) t x‖ ≤ κ * (D0 * κ ^ k) * Real.exp (b * t) := h
        _ = D0 * κ ^ (k + 1) * Real.exp (b * t) := by ring
  -- pointwise limits
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, CauchySeq fun k => Fs k t x := fun t ht x =>
    cauchySeq_of_le_geometric κ (D0 * Real.exp (b * t)) hκ fun k => by
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖Fs (k + 1) t x - Fs k t x‖ ≤ D0 * κ ^ k * Real.exp (b * t) := hstep k t ht x
        _ = D0 * Real.exp (b * t) * κ ^ k := by ring
  set F : ℝ → α → β := fun t x => limUnder atTop fun k => Fs k t x with hF
  have hlim : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, Tendsto (fun k => Fs k t x) atTop (𝓝 (F t x)) :=
    fun t ht x => (hcauchy t ht x).tendsto_limUnder
  have hdist : ∀ k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖Fs k t x - F t x‖ ≤
      D0 * κ ^ k / (1 - κ) * Real.exp (b * t) := by
    intro k t ht x
    have h := dist_le_of_le_geometric_of_tendsto κ (D0 * Real.exp (b * t)) hκ (fun k => by
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖Fs (k + 1) t x - Fs k t x‖ ≤ D0 * κ ^ k * Real.exp (b * t) := hstep k t ht x
        _ = D0 * Real.exp (b * t) * κ ^ k := by ring) (hlim t ht x) k
    rw [dist_eq_norm] at h
    calc ‖Fs k t x - F t x‖ ≤ D0 * Real.exp (b * t) * κ ^ k / (1 - κ) := h
      _ = D0 * κ ^ k / (1 - κ) * Real.exp (b * t) := by ring
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ
  have hpow : Tendsto (fun k : ℕ => D0 * κ ^ k / (1 - κ)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ).const_mul D0).div_const (1 - κ)
    simpa using this
  -- uniform convergence on `[0,T]`
  have hunif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖Fs k t x - F t x‖ ≤ ε := by
    intro ε hε
    have hEb : 0 < Real.exp (b * T) + Real.exp (-(b * T)) + 1 := by positivity
    set M := Real.exp (b * T) + Real.exp (-(b * T)) + 1 with hM
    obtain ⟨K, hK⟩ := (hpow.eventually (gt_mem_nhds (div_pos hε hEb))).exists_forall_of_atTop
    refine ⟨K, fun k hk t ht x => (hdist k t ht x).trans ?_⟩
    have hk' := hK k hk
    have hc0 : 0 ≤ D0 * κ ^ k / (1 - κ) := div_nonneg (mul_nonneg hD00 (pow_nonneg hκ0 k)) h1κ.le
    have hexp : Real.exp (b * t) ≤ M := by
      rcases le_total 0 b with hb | hb
      · have : Real.exp (b * t) ≤ Real.exp (b * T) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hb)
        have := Real.exp_pos (-(b * T)); linarith
      · have h1 : b * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb ht.1
        have : Real.exp (b * t) ≤ 1 := Real.exp_le_one_iff.2 h1
        have := Real.exp_pos (b * T); have := Real.exp_pos (-(b * T)); linarith
    calc D0 * κ ^ k / (1 - κ) * Real.exp (b * t) ≤ D0 * κ ^ k / (1 - κ) * M :=
          mul_le_mul_of_nonneg_left hexp hc0
      _ ≤ ε / M * M := mul_le_mul_of_nonneg_right hk'.le hEb.le
      _ = ε := div_mul_cancel₀ ε hEb.ne'
  obtain ⟨F', hF'U, hF'eq⟩ := hclosed Fs F hFsU hunif
  refine ⟨F', hF'U, fun t ht x => ?_⟩
  have hbound : ∀ k, ‖𝒯 F' t x - F' t x‖ ≤ 2 * (D0 * κ ^ k / (1 - κ)) * Real.exp (b * t) := by
    intro k
    have hc0 : 0 ≤ D0 * κ ^ k / (1 - κ) := div_nonneg (mul_nonneg hD00 (pow_nonneg hκ0 k)) h1κ.le
    have h1 := hcontr F' hF'U (Fs k) (hFsU k) (D0 * κ ^ k / (1 - κ)) hc0
      (fun u hu y => by rw [hF'eq u hu y, norm_sub_rev]; exact hdist k u hu y) t ht x
    have h2 := hdist (k + 1) t ht x
    have h3 : D0 * κ ^ (k + 1) / (1 - κ) ≤ D0 * κ ^ k / (1 - κ) := by
      refine div_le_div_of_nonneg_right ?_ h1κ.le
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hκ0 k) hκ.le) hD00
    have e : 𝒯 F' t x - F' t x = (𝒯 F' t x - 𝒯 (Fs k) t x) + (Fs (k + 1) t x - F t x) := by
      rw [hFs_succ k, hF'eq t ht x]; abel
    rw [e]
    have hE := Real.exp_pos (b * t)
    have h4 : κ * (D0 * κ ^ k / (1 - κ)) * Real.exp (b * t) ≤
        D0 * κ ^ k / (1 - κ) * Real.exp (b * t) := by
      have := mul_le_of_le_one_left hc0 hκ.le
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right h3 hE.le
    refine (norm_add_le _ _).trans ?_
    linarith
  have hlim0 : Tendsto (fun k : ℕ => 2 * (D0 * κ ^ k / (1 - κ)) * Real.exp (b * t)) atTop (𝓝 0) := by
    have := (hpow.const_mul 2).mul_const (Real.exp (b * t))
    simpa using this
  have hle : ‖𝒯 F' t x - F' t x‖ ≤ 0 := ge_of_tendsto' hlim0 hbound
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

end KineticRiesz.Impl.LaneA.LemEstPicFix
