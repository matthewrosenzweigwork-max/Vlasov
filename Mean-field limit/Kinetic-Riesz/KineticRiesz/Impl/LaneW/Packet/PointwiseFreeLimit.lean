module

public import KineticRiesz.Impl.LaneW.Packet.FreeLimitBricks
public import KineticRiesz.Impl.LaneA.LemLocal

/-! # Lane W (Claude Sonnet 5.5): lem:packet P29, S-L1 `pointwise_free_limit`
Author: lane W, 2026-12-16.  Reviewer: Q.  Statement text: `notes/SL1_pointwise_free_limit_stmt.lean.txt` (H fit check FIT, SL_FIT_CHECK c4a3f9b4).
Route.  Fix `t > 0`.  By the sealed `lem_local` (3b) and (4) at `[0, t]` and its uniqueness clause, for small `κ` the solution `fam κ` agrees at time `t` with a solution `f` whose characteristic
flow `Φ` is `ε₁`-close to the free flow and whose slice `f_t` is `ε'`-close in `C¹` on `B̄(0, R₁)` to the free density `shearDens f₀ t`.  By P25 (b) (`moment_slice`, `free_slice`) both integrals
are pulled back to the finite measure `densMeas f₀`.  The `Brick` lemmas give the uniform support radius `R₁` of `f_t` and the force closeness `‖F[f_t] - F[free]‖ ≤ ε' K` on `B̄(0,R₁)`;
the free force is uniformly continuous there.  `J_close` assembles the pointwise estimate
`|B(a,b) - B(a',b')| ≤ 2|a-a'||b| + 2|a'||b-b'|` and integrates it over `densMeas f₀` (`choose_eps` chooses `ε₁, ε'`).
* `choose_eps`: epsilon bookkeeping;  * `J_close`: the deterministic estimate;  * `pointwise_free_limit`: S-L1 (discharges `hpt` of `freeLimit_of_uniform`).
Reuse (provenance): sealed `Impl.LaneA.lem_local`, lane W `FreeLimitBricks`, lane H `Packet.MomentId` (`flow_mp`, `slice_cont`, `moment_slice`, `densMeas_init_finite`),
`Packet.FreeFlow`, `Packet.FreeLim.abs_packetB_le`, `RemStab.Clause3.norm_fderiv_sub_le_iter`.  No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneW.Packet

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.Impl.LaneH.Packet

variable {d : ℕ}

theorem choose_eps {ε R0 M B K : ℝ} (hε : 0 < ε) (hR0 : 0 ≤ R0) (hM : 0 ≤ M) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∃ ε' : ℝ, 0 < ε' ∧ ∀ ρ : ℝ, 0 < ρ → ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ ρ ∧ ε1 ≤ 1 ∧
      (2 * ε1 * (B + ε' * K + η) + 2 * R0 * (ε' * K + η)) * M < ε := by
  obtain ⟨E0, hE00, hE0⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (2 * (R0 + 1) * (M + 1))
  obtain ⟨e2, he2, he2'⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (2 * (B + 1) * (M + 1))
  set E : ℝ := min E0 1 with hE
  have hE0' : 0 < E := lt_min hE00 one_pos
  have hE1 : E ≤ 1 := min_le_right _ _
  have hEE : E ≤ E0 := min_le_left _ _
  have hε'K : E / (2 * (K + 1)) * K ≤ E / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨E / 2, by positivity, E / (2 * (K + 1)), by positivity, fun ρ hρ => ?_⟩
  refine ⟨min (min ρ 1) e2, lt_min (lt_min hρ one_pos) he2, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  have h1 : min (min ρ 1) e2 ≤ e2 := min_le_right _ _
  have h1' : 0 < min (min ρ 1) e2 := lt_min (lt_min hρ one_pos) he2
  have hX : E / (2 * (K + 1)) * K + E / 2 ≤ E := by linarith
  have hX0 : 0 ≤ E / (2 * (K + 1)) * K + E / 2 := by positivity
  have hA : 2 * min (min ρ 1) e2 * (B + E / (2 * (K + 1)) * K + E / 2) ≤ 2 * e2 * (B + 1) := by
    have : B + E / (2 * (K + 1)) * K + E / 2 ≤ B + 1 := by linarith
    exact mul_le_mul (by linarith) this (by linarith) (by positivity)
  have hBd : 2 * R0 * (E / (2 * (K + 1)) * K + E / 2) ≤ 2 * R0 * E :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have hsum : 2 * min (min ρ 1) e2 * (B + E / (2 * (K + 1)) * K + E / 2) +
      2 * R0 * (E / (2 * (K + 1)) * K + E / 2) ≤ 2 * e2 * (B + 1) + 2 * R0 * E := add_le_add hA hBd
  calc _ ≤ (2 * e2 * (B + 1) + 2 * R0 * E) * M := mul_le_mul_of_nonneg_right hsum hM
    _ ≤ (2 * e2 * (B + 1) + 2 * R0 * E) * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = e2 * (2 * (B + 1) * (M + 1)) + E * (2 * (R0 + 1) * (M + 1)) - 2 * E * (M + 1) := by ring
    _ < ε / 4 + ε / 4 := by
        have h3 : E * (2 * (R0 + 1) * (M + 1)) ≤ E0 * (2 * (R0 + 1) * (M + 1)) :=
          mul_le_mul_of_nonneg_right hEE (by positivity)
        nlinarith [mul_pos hE0' (show (0 : ℝ) < M + 1 by linarith)]
    _ ≤ ε := by linarith

/-- the deterministic estimate: `C¹` closeness of the slice and closeness of the flow give closeness of the integrals. -/
theorem J_close (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hc : HasCompactSupport f₀) {t : ℝ} (ht0 : 0 ≤ t) :
    ∃ R1 : ℝ, 0 ≤ R1 ∧ ∀ ε : ℝ, 0 < ε → ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ 1 ∧ ∃ ε' : ℝ, 0 < ε' ∧
      ∀ {κ T : ℝ} (_hT : 0 < T) (_htT : t ∈ Icc (0 : ℝ) T) {f : ℝ → Phase d → ℝ}
        {Φ : ℝ → Phase d → Phase d} (_hf : IsSmoothRieszSol s κ f₀ 0 T f)
        (_hΦ : IsSmoothCharFlow s κ f 0 T Φ),
        (∀ z, ‖Φ t z - freeFlow t z‖ ≤ ε1) →
        (∀ z, ‖z‖ ≤ R1 → ‖iteratedFDeriv ℝ 1 (f t) z - iteratedFDeriv ℝ 1 (shearDens f₀ t) z‖ ≤ ε') →
        ‖(∫ z, packetB hd z.2 (rieszFieldSmooth s (f t) z.1) ∂(densMeas (f t))) -
          ∫ z, packetB hd z.2 (rieszFieldSmooth s (shearDens f₀ t) z.1) ∂(densMeas (shearDens f₀ t))‖ < ε := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, hsd⟩
  obtain ⟨R0', hR0'⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hR0nn : 0 ≤ max R0' 0 := le_max_right _ _
  have hR0 : ∀ w, f₀ w ≠ 0 → ‖w‖ ≤ max R0' 0 := fun w hw =>
    (mem_closedBall_zero_iff.1 (hR0' (subset_tsupport f₀ hw))).trans (le_max_left _ _)
  refine ⟨(1 + t) * max R0' 0 + 1, by positivity, fun ε hε => ?_⟩
  have hF2 : Continuous (rieszFieldSmooth s (shearDens f₀ t)) :=
    (regularity_of_smooth_compact hs0 hsd (contDiff_shearDens hsm t)
      (hasCompactSupport_shearDens hc t)).2.2
  obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : Pos d) ((1 + t) * max R0' 0 + 1)).exists_bound_of_continuousOn
    hF2.continuousOn
  obtain ⟨K, hK0, hK⟩ := field_close hs0 hsd hsm hc t ((1 + t) * max R0' 0 + 1) (by positivity)
  obtain ⟨η, hη, ε', hε', hchoose⟩ := choose_eps (M := (densMeas f₀).real univ) hε hR0nn
    measureReal_nonneg (abs_nonneg B0) hK0
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Pos d) ((1 + t) * max R0' 0 + 1)).uniformContinuousOn_of_continuous
      hF2.continuousOn) η hη
  obtain ⟨ε1, hε1, hε1ρ, hε11, hS⟩ := hchoose (ρ / 2) (half_pos hρ)
  refine ⟨ε1, hε1, hε11, ε', hε', fun {κ T} hT htT {f Φ} hf hΦ hclose hC1 => ?_⟩
  have : IsFiniteMeasure (densMeas f₀) := densMeas_init_finite hT hf hc
  have hsuppf : ∀ y, f t y ≠ 0 → ‖y‖ ≤ (1 + t) * max R0' 0 + 1 := fun y hy => by
    have := support_slice_le hs hT hf hΦ htT hR0 hclose y hy
    linarith
  have hsuppψ : ∀ y, shearDens f₀ t y ≠ 0 → ‖y‖ ≤ (1 + t) * max R0' 0 + 1 := fun y hy => by
    have h0 : f₀ (freeFlow (-t) y) ≠ 0 := by rwa [shearDens_eq] at hy
    have h1 := hR0 _ h0
    have h2 := norm_freeFlow_le ht0 (freeFlow (-t) y)
    rw [freeFlow_neg_cancel] at h2
    have h3 : (1 + t) * ‖freeFlow (-t) y‖ ≤ (1 + t) * max R0' 0 :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hε : ∀ z, ‖fderiv ℝ (f t) z - fderiv ℝ (shearDens f₀ t) z‖ ≤ ε' := fun z => by
    by_cases hz : ‖z‖ ≤ (1 + t) * max R0' 0 + 1
    · exact (KineticRiesz.Impl.LaneH.RemStab.norm_fderiv_sub_le_iter z).trans (hC1 z hz)
    · push Not at hz
      rw [fderiv_eq_zero_of_far hsuppf hz, fderiv_eq_zero_of_far hsuppψ hz]
      simpa using hε'.le
  have hFc : ∀ x : Pos d, ‖x‖ ≤ (1 + t) * max R0' 0 + 1 →
      ‖rieszFieldSmooth s (f t) x - rieszFieldSmooth s (shearDens f₀ t) x‖ ≤ ε' * K :=
    fun x hx => hK hT hf htT hsuppf hsuppψ hε hx
  obtain ⟨hΦc, -, -⟩ := flow_mp hs hT hf hΦ t htT
  have hF1 : Continuous (rieszFieldSmooth s (f t)) := slice_cont hs hT hf htT
  have hfc : Continuous (freeFlow (d := d) t) := (shearHomeo t).continuous
  obtain ⟨BF1, hBF1⟩ := (isCompact_closedBall (0 : Pos d) ((1 + t) * max R0' 0 + 1)).exists_bound_of_continuousOn
    hF1.continuousOn
  rw [← moment_slice hd hs hT hf hΦ htT, free_slice hd hs0 hsd hsm hc t]
  have hae : ∀ᵐ z ∂(densMeas f₀), ‖z‖ ≤ max R0' 0 := by
    filter_upwards [ae_mem_tsupport f₀] with z hz
    exact (mem_closedBall_zero_iff.1 (hR0' hz)).trans (le_max_left _ _)
  have hQn : ∀ z : Phase d, ‖z‖ ≤ max R0' 0 → ‖freeFlow t z‖ ≤ (1 + t) * max R0' 0 := fun z hz =>
    (norm_freeFlow_le ht0 z).trans (mul_le_mul_of_nonneg_left hz (by linarith))
  have hPn : ∀ z : Phase d, ‖z‖ ≤ max R0' 0 → ‖Φ t z‖ ≤ (1 + t) * max R0' 0 + 1 := fun z hz => by
    have h1 := norm_add_le (freeFlow t z) (Φ t z - freeFlow t z)
    rw [add_sub_cancel] at h1
    have h2 := hQn z hz
    have h3 := hclose z
    linarith
  have hg1c : Continuous (fun z : Phase d =>
      packetB hd (Φ t z).2 (rieszFieldSmooth s (f t) (Φ t z).1)) :=
    (continuous_const.clm_apply (continuous_snd.comp hΦc)).clm_apply (hF1.comp (continuous_fst.comp hΦc))
  have hg2c : Continuous (fun z : Phase d =>
      packetB hd (freeFlow t z).2 (rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)) :=
    (continuous_const.clm_apply (continuous_snd.comp hfc)).clm_apply (hF2.comp (continuous_fst.comp hfc))
  have hint1 : Integrable (fun z : Phase d =>
      packetB hd (Φ t z).2 (rieszFieldSmooth s (f t) (Φ t z).1)) (densMeas f₀) := by
    refine Integrable.of_bound hg1c.aestronglyMeasurable
      (2 * (((1 + t) * max R0' 0 + 1) * |BF1|)) (hae.mono fun z hz => ?_)
    have hP := hPn z hz
    have h1 : ‖(Φ t z).2‖ ≤ (1 + t) * max R0' 0 + 1 := (norm_snd_le _).trans hP
    have h2 : ‖rieszFieldSmooth s (f t) (Φ t z).1‖ ≤ |BF1| :=
      (hBF1 _ (mem_closedBall_zero_iff.2 ((norm_fst_le _).trans hP))).trans (le_abs_self _)
    rw [Real.norm_eq_abs]
    exact (abs_packetB_le hd _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) (by norm_num))
  have hint2 : Integrable (fun z : Phase d =>
      packetB hd (freeFlow t z).2 (rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)) (densMeas f₀) := by
    refine Integrable.of_bound hg2c.aestronglyMeasurable
      (2 * (((1 + t) * max R0' 0 + 1) * |B0|)) (hae.mono fun z hz => ?_)
    have hQ := (hQn z hz).trans (by linarith : (1 + t) * max R0' 0 ≤ (1 + t) * max R0' 0 + 1)
    have h1 : ‖(freeFlow t z).2‖ ≤ (1 + t) * max R0' 0 + 1 := (norm_snd_le _).trans hQ
    have h2 : ‖rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1‖ ≤ |B0| :=
      (hB0 _ (mem_closedBall_zero_iff.2 ((norm_fst_le _).trans hQ))).trans (le_abs_self _)
    rw [Real.norm_eq_abs]
    exact (abs_packetB_le hd _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) (by norm_num))
  rw [← integral_sub hint1 hint2]
  have hbd : ∀ᵐ z ∂(densMeas f₀),
      ‖packetB hd (Φ t z).2 (rieszFieldSmooth s (f t) (Φ t z).1) -
        packetB hd (freeFlow t z).2 (rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)‖ ≤
      2 * ε1 * (|B0| + ε' * K + η) + 2 * max R0' 0 * (ε' * K + η) := by
    filter_upwards [hae] with z hz
    have hQz := hQn z hz
    have hP := hPn z hz
    have hPQ := hclose z
    have hn2 : ‖(freeFlow t z).2‖ ≤ max R0' 0 := (norm_snd_le z).trans hz
    have hd2 : ‖(Φ t z).2 - (freeFlow t z).2‖ ≤ ε1 := (norm_snd_le (Φ t z - freeFlow t z)).trans hPQ
    have hd1 : ‖(Φ t z).1 - (freeFlow t z).1‖ ≤ ε1 := (norm_fst_le (Φ t z - freeFlow t z)).trans hPQ
    have hxR : ‖(Φ t z).1‖ ≤ (1 + t) * max R0' 0 + 1 := (norm_fst_le _).trans hP
    have hx'R : ‖(freeFlow t z).1‖ ≤ (1 + t) * max R0' 0 + 1 :=
      (norm_fst_le _).trans (hQz.trans (by linarith))
    have hb' : ‖rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1‖ ≤ |B0| :=
      (hB0 _ (mem_closedBall_zero_iff.2 hx'R)).trans (le_abs_self _)
    have hbb : ‖rieszFieldSmooth s (f t) (Φ t z).1 - rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1‖ ≤
        ε' * K + η := by
      have e1 := hFc _ hxR
      have e2 := hρ' (Φ t z).1 (mem_closedBall_zero_iff.2 hxR) (freeFlow t z).1
        (mem_closedBall_zero_iff.2 hx'R) (by rw [dist_eq_norm]; linarith)
      rw [dist_eq_norm] at e2
      calc _ = ‖(rieszFieldSmooth s (f t) (Φ t z).1 - rieszFieldSmooth s (shearDens f₀ t) (Φ t z).1) +
            (rieszFieldSmooth s (shearDens f₀ t) (Φ t z).1 -
              rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add e1 e2.le)
    have hb : ‖rieszFieldSmooth s (f t) (Φ t z).1‖ ≤ |B0| + (ε' * K + η) := by
      have h := norm_add_le (rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)
        (rieszFieldSmooth s (f t) (Φ t z).1 - rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)
      rw [add_sub_cancel] at h
      linarith
    have hdecomp : packetB hd (Φ t z).2 (rieszFieldSmooth s (f t) (Φ t z).1) -
        packetB hd (freeFlow t z).2 (rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1) =
        packetB hd ((Φ t z).2 - (freeFlow t z).2) (rieszFieldSmooth s (f t) (Φ t z).1) +
        packetB hd (freeFlow t z).2 (rieszFieldSmooth s (f t) (Φ t z).1 -
          rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1) := by
      simp only [map_sub, sub_apply]
      ring
    have e1 := abs_packetB_le hd ((Φ t z).2 - (freeFlow t z).2) (rieszFieldSmooth s (f t) (Φ t z).1)
    have e2 := abs_packetB_le hd (freeFlow t z).2 (rieszFieldSmooth s (f t) (Φ t z).1 -
      rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)
    rw [hdecomp, Real.norm_eq_abs]
    calc _ ≤ |packetB hd ((Φ t z).2 - (freeFlow t z).2) (rieszFieldSmooth s (f t) (Φ t z).1)| +
          |packetB hd (freeFlow t z).2 (rieszFieldSmooth s (f t) (Φ t z).1 -
            rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)| := abs_add_le _ _
      _ ≤ 2 * (ε1 * (|B0| + (ε' * K + η))) + 2 * (max R0' 0 * (ε' * K + η)) := by
          refine (add_le_add e1 e2).trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left (mul_le_mul hd2 hb (norm_nonneg _) hε1.le) (by norm_num)
          · exact mul_le_mul_of_nonneg_left (mul_le_mul hn2 hbb (norm_nonneg _) hR0nn) (by norm_num)
      _ = _ := by ring
  have hfin := norm_integral_le_of_norm_le_const hbd
  exact lt_of_le_of_lt hfin hS

/-- **S-L1** (`pointwise_free_limit`). For every `t > 0` the coupled integrand converges, as `κ → 0+`, to the free integrand. -/
theorem pointwise_free_limit (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hc : HasCompactSupport f₀) {κ0 : ℝ} (hκ0 : 0 < κ0) (fam : ℝ → ℝ → Phase d → ℝ)
    (hsol : ∀ κ ∈ Ioo 0 κ0, ∀ T : ℝ, 0 < T → IsSmoothRieszSol s κ f₀ 0 T (fam κ)) :
    ∀ t ∈ Ioi (0 : ℝ), Tendsto
      (fun κ : ℝ => ∫ z, packetB hd z.2 (rieszFieldSmooth s (fam κ t) z.1) ∂(densMeas (fam κ t))) (𝓝[>] 0)
      (𝓝 (∫ z, packetB hd z.2 (rieszFieldSmooth s (shearDens f₀ t) z.1) ∂(densMeas (shearDens f₀ t)))) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, hsd⟩
  obtain ⟨R1, hR1, hA⟩ := J_close hd hs0 hsd hsm hc ht0.le
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ε1, hε1, hε11, ε', hε', hmain⟩ := hA ε hε
  obtain ⟨-, -, h34, -⟩ := KineticRiesz.Impl.LaneA.lem_local s hs f₀ hf₀ (Or.inl ⟨hsm, hc⟩)
  obtain ⟨-, h3b, h4⟩ := h34 0 t le_rfl ht0.le
  obtain ⟨δa, hδa, hfa⟩ := h3b ε1 hε1
  obtain ⟨δb, hδb, hfb⟩ := h4 1 (closedBall (0 : Phase d) R1) (isCompact_closedBall _ _) ε' hε'
  have hev : Ioo (0 : ℝ) (min (min δa δb) κ0) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (lt_min hδa hδb) hκ0)
  filter_upwards [hev] with κ hκ
  have hκm : κ < min (min δa δb) κ0 := hκ.2
  have hκa : |κ| < δa := by
    rw [abs_of_pos hκ.1]
    exact lt_of_lt_of_le hκm ((min_le_left _ _).trans (min_le_left _ _))
  have hκb : |κ| < δb := by
    rw [abs_of_pos hκ.1]
    exact lt_of_lt_of_le hκm ((min_le_left _ _).trans (min_le_right _ _))
  have hκ0' : κ ∈ Ioo 0 κ0 := ⟨hκ.1, lt_of_lt_of_le hκm (min_le_right _ _)⟩
  obtain ⟨f, Φ, hfsol, hfΦ, -, hclose⟩ := hfa κ hκa
  obtain ⟨f2, hf2sol, hf2uniq, hf2c⟩ := hfb κ hκb
  have htm : t ∈ Icc (0 : ℝ) t := ⟨ht0.le, le_rfl⟩
  have e1 : f t = f2 t := hf2uniq f hfsol t htm
  have e2 : fam κ t = f2 t := hf2uniq (fam κ) (hsol κ hκ0' t ht0) t htm
  have e3 : fam κ t = f t := e2.trans e1.symm
  have hfree : (fun z' => f₀ (freeFlow (-t) z')) = shearDens f₀ t := by
    funext z'
    exact (shearDens_eq f₀ t z').symm
  have hmn := hmain ht0 htm hfsol hfΦ (fun z => (hclose t htm z).le) (fun z hz => by
    have hzC : z ∈ closedBall (0 : Phase d) R1 := mem_closedBall_zero_iff.2 hz
    have h := hf2c t htm z hzC 1 le_rfl
    rw [← e1, hfree] at h
    exact h.le)
  beta_reduce
  rw [Real.dist_eq, e3]
  rwa [Real.norm_eq_abs] at hmn

end KineticRiesz.Impl.LaneW.Packet

end
