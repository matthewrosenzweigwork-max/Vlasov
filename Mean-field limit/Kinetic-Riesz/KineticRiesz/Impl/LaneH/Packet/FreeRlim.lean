module

public import KineticRiesz.Impl.LaneH.Packet.FreeBlocks

/-! # Lane H checked helper: lem:packet P28 (d) (the limit r -> 0 of the free integral; source l.7633-7646)
Author: worker-H (Claude Sonnet 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12...), node P28 (free computation), part (d). Source: "...dominated convergence as r -> 0 gives
the positive limit (1/4) int_0^infty 8 (8(1+t^2))^(-(s+2)/2) dt".
* `measurable_noiseW`, `measurable_sub_pos`, `abs_noiseE_le`: the noise weight is measurable; `|noiseE r J| <= C` if `|J a b| <= C` for `|a|, |b| <= 2r`;
* `tendsto_noiseE`: `noiseE r J -> J 0 0` as `r -> 0+` for measurable `J` continuous at `(0,0)` (the weight is a probability density supported in the `r`-ball);
* `limFun`, `measurable_limFun*`, `stronglyMeasurable_noiseE_limFun`: the block integrand `B(2q + b, F_s(z_0(t) + a + t b))` and its measurability in `(t, a, b)`;
* `integrableOn_dom`: the dominating function `2 (1+t)^(-(1+s))` is integrable on `(0, infty)`;
* `tendsto_freeRlim` (**P28 (d)**): `int_0^infty int B(V, F_s(X)) d(f_t)  ->  (1/4) int_0^infty packetLimit s t dt` as `r -> 0+`, by dominated
  convergence (`abs_packetB_block_le`, `continuousAt_packetB_block`, `packetB_block_zero`) after `freeIntegrand_eq` (P28 (c)); `tendsto_freeRlim_pos` adds the positivity `packetConst_pos`.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Metric Filter Topology KineticRiesz

variable {d : ℕ}


theorem measurable_noiseW (r : ℝ) : Measurable (noiseW (d := d) r) := by
  have hn := (contDiff_noise (d := d) r).continuous.measurable
  unfold noiseW noiseW2
  exact ((hn.comp (measurable_fst.comp measurable_fst)).mul (hn.comp (measurable_snd.comp measurable_fst))).mul
    ((hn.comp (measurable_fst.comp measurable_snd)).mul (hn.comp (measurable_snd.comp measurable_snd)))

theorem measurable_sub_pos : Measurable (fun w : Phase d × Phase d => w.1.1 - w.2.1) :=
  (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)

/-- The block expectation is bounded by any bound of the integrand on the noise support. -/
theorem abs_noiseE_le {r : ℝ} (hr : 0 < r) (J : Pos d → Pos d → ℝ) {C : ℝ}
    (hb : ∀ a b, ‖a‖ ≤ 2 * r → ‖b‖ ≤ 2 * r → |J a b| ≤ C) : |noiseE r J| ≤ C := by
  have hint : Integrable (fun w : Phase d × Phase d => C * noiseW r w) := (integrable_noiseW hr).const_mul C
  have h : ‖noiseE r J‖ ≤ ∫ w : Phase d × Phase d, C * noiseW r w := by
    unfold noiseE
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (noiseW_nonneg hr w)]
    by_cases hW : noiseW r w = 0
    · rw [hW]; simp
    obtain ⟨h1, h2, h3, h4⟩ := norm_le_of_noiseW_ne_zero hr hW
    have ha : ‖w.1.1 - w.2.1‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
    have hb' : ‖w.1.2 - w.2.2‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
    exact mul_le_mul_of_nonneg_right (hb _ _ ha hb') (noiseW_nonneg hr w)
  rw [integral_const_mul, integral_noiseW hr, mul_one] at h
  rwa [Real.norm_eq_abs] at h

/-- Continuity at `(0,0)` gives the limit of the block expectation as the noise radius tends to `0`. -/
theorem tendsto_noiseE {J : Pos d → Pos d → ℝ} (hm : Measurable (fun p : Pos d × Pos d => J p.1 p.2))
    (hc : ContinuousAt (fun p : Pos d × Pos d => J p.1 p.2) (0, 0)) :
    Tendsto (fun r => noiseE r J) (𝓝[>] 0) (𝓝 (J 0 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, hJ⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  refine ⟨ρ / 2, by positivity, fun r hr hrδ => ?_⟩
  have hr0 : 0 < r := hr
  have hrρ : r < ρ / 2 := by simpa [Real.dist_eq, abs_of_pos hr0] using hrδ
  have key : ∀ w : Phase d × Phase d, noiseW r w ≠ 0 →
      |J (w.1.1 - w.2.1) (w.1.2 - w.2.2) - J 0 0| < ε / 2 := by
    intro w hW
    obtain ⟨h1, h2, h3, h4⟩ := norm_le_of_noiseW_ne_zero hr0 hW
    have ha : ‖w.1.1 - w.2.1‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
    have hb : ‖w.1.2 - w.2.2‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
    have hd' : dist (w.1.1 - w.2.1, w.1.2 - w.2.2) ((0 : Pos d), (0 : Pos d)) < ρ := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (by linarith) (by linarith)
    simpa [Real.dist_eq] using hJ hd'
  have hint : Integrable (fun w : Phase d × Phase d => J (w.1.1 - w.2.1) (w.1.2 - w.2.2) * noiseW r w) := by
    refine ((integrable_noiseW hr0).const_mul (|J 0 0| + ε / 2)).mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact ((hm.comp (measurable_sub_pos.prodMk measurable_sub_vel)).mul (measurable_noiseW r)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (noiseW_nonneg hr0 w)]
      by_cases hW : noiseW r w = 0
      · rw [hW]; simp
      · have h1 := key w hW
        have h2 := abs_sub_abs_le_abs_sub (J (w.1.1 - w.2.1) (w.1.2 - w.2.2)) (J 0 0)
        exact mul_le_mul_of_nonneg_right (by linarith) (noiseW_nonneg hr0 w)
  have hdiff : noiseE r J - J 0 0 =
      ∫ w : Phase d × Phase d, (J (w.1.1 - w.2.1) (w.1.2 - w.2.2) - J 0 0) * noiseW r w := by
    unfold noiseE
    have e : ∀ w : Phase d × Phase d, (J (w.1.1 - w.2.1) (w.1.2 - w.2.2) - J 0 0) * noiseW r w =
        J (w.1.1 - w.2.1) (w.1.2 - w.2.2) * noiseW r w - J 0 0 * noiseW r w := fun w => by ring
    simp_rw [e]
    rw [integral_sub hint ((integrable_noiseW hr0).const_mul _), integral_const_mul, integral_noiseW hr0, mul_one]
  have hbd : ‖∫ w : Phase d × Phase d, (J (w.1.1 - w.2.1) (w.1.2 - w.2.2) - J 0 0) * noiseW r w‖ ≤
      ∫ w : Phase d × Phase d, (ε / 2) * noiseW r w := by
    refine norm_integral_le_of_norm_le ((integrable_noiseW hr0).const_mul _) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (noiseW_nonneg hr0 w)]
    by_cases hW : noiseW r w = 0
    · rw [hW]; simp
    · exact mul_le_mul_of_nonneg_right (key w hW).le (noiseW_nonneg hr0 w)
  rw [integral_const_mul, integral_noiseW hr0, mul_one, Real.norm_eq_abs] at hbd
  rw [Real.dist_eq, hdiff]
  linarith

/-- The block integrand at the limiting configuration: `B(2q + b, F_s(z₀(t) + a + t b))`. -/
@[expose] noncomputable def limFun (hd : 2 ≤ d) (s t : ℝ) (a b : Pos d) : ℝ :=
  packetB hd ((2 : ℝ) • qVec hd + b) (rieszForce s (zBlock hd t a b))

theorem measurable_limFun_uncurry (hd : 2 ≤ d) (s : ℝ) :
    Measurable (fun x : ℝ × (Pos d × Pos d) => limFun hd s x.1 x.2.1 x.2.2) := by
  have hz : Continuous (fun x : ℝ × (Pos d × Pos d) => zBlock hd x.1 x.2.1 x.2.2) := by
    unfold zBlock zFree; fun_prop
  have hv : Continuous (fun x : ℝ × (Pos d × Pos d) => (2 : ℝ) • qVec hd + x.2.2) := by fun_prop
  have h2 : Measurable (fun x : ℝ × (Pos d × Pos d) => rieszForce s (zBlock hd x.1 x.2.1 x.2.2)) :=
    (measurable_rieszForce' s).comp hz.measurable
  have h3 := (measurable_packetB_pair hd).comp (hv.measurable.prodMk h2)
  exact h3

theorem measurable_limFun (hd : 2 ≤ d) (s t : ℝ) :
    Measurable (fun p : Pos d × Pos d => limFun hd s t p.1 p.2) := by
  have hg : Measurable (fun p : Pos d × Pos d => (t, p)) := measurable_const.prodMk measurable_id
  have h := (measurable_limFun_uncurry hd s).comp hg
  exact h

theorem measurable_limFun_sub (hd : 2 ≤ d) (s : ℝ) :
    Measurable (fun x : ℝ × (Phase d × Phase d) =>
      limFun hd s x.1 (x.2.1.1 - x.2.2.1) (x.2.1.2 - x.2.2.2)) := by
  have hf : Measurable (fun x : ℝ × (Phase d × Phase d) =>
      (x.1, (x.2.1.1 - x.2.2.1, x.2.1.2 - x.2.2.2))) :=
    measurable_fst.prodMk ((measurable_sub_pos.comp measurable_snd).prodMk
      (measurable_sub_vel.comp measurable_snd))
  have h := (measurable_limFun_uncurry hd s).comp hf
  exact h

theorem measurable_limFun_mul (hd : 2 ≤ d) (s r : ℝ) :
    Measurable (fun x : ℝ × (Phase d × Phase d) =>
      limFun hd s x.1 (x.2.1.1 - x.2.2.1) (x.2.1.2 - x.2.2.2) * noiseW r x.2) := by
  have h2 : Measurable (fun x : ℝ × (Phase d × Phase d) => noiseW r x.2) :=
    (measurable_noiseW r).comp measurable_snd
  exact (measurable_limFun_sub hd s).mul h2

theorem stronglyMeasurable_noiseE_limFun (hd : 2 ≤ d) (s r : ℝ) :
    StronglyMeasurable (fun t : ℝ => noiseE r (limFun hd s t)) := by
  unfold noiseE
  exact (measurable_limFun_mul hd s r).stronglyMeasurable.integral_prod_right'

theorem integrableOn_dom (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => 2 * (1 + t) ^ (-(1 + s))) (Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-(1 + s))) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have h2 : IntegrableOn (fun t : ℝ => (t + 1) ^ (-(1 + s))) (Ioi (0 : ℝ)) := by
    have hp : MeasurePreserving (fun t : ℝ => t + 1) volume volume := measurePreserving_add_right volume 1
    have he : MeasurableEmbedding (fun t : ℝ => t + 1) := (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
    have h3 := (hp.integrableOn_comp_preimage he (f := fun t : ℝ => t ^ (-(1 + s))) (s := Ioi (1 : ℝ))).2 h1
    rw [Set.preimage_add_const_Ioi, sub_self] at h3
    exact h3
  have h4 : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(1 + s))) (Ioi (0 : ℝ)) :=
    h2.congr_fun (fun t _ => by dsimp only; rw [add_comm]) measurableSet_Ioi
  exact h4.const_mul 2

/-- **P28 (d).** The free integral of the transported datum converges, as `r → 0`, to
`(1/4) ∫_{(0,∞)} 8 (8(1+t²))^{-(s+2)/2} dt` (source l.7645-7646): dominated convergence with the bound
`2 (1+t)^{-(1+s)}` (`abs_packetB_block_le`) and the pointwise limit from continuity at zero noise. -/
theorem tendsto_freeRlim (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun r : ℝ => ∫ t in Ioi (0 : ℝ),
        ∫ z, packetB hd z.2 (rieszFieldSmooth s (freeDens hd r t) z.1) ∂(densMeas (freeDens hd r t)))
      (𝓝[>] 0) (𝓝 ((1 / 4) * ∫ t in Ioi (0 : ℝ), packetLimit s t)) := by
  have hmem := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ t in Ioi (0 : ℝ),
        ∫ z, packetB hd z.2 (rieszFieldSmooth s (freeDens hd r t) z.1) ∂(densMeas (freeDens hd r t))) =
      ∫ t in Ioi (0 : ℝ), (1 / 4) * noiseE r (limFun hd s t) := by
    filter_upwards [hmem] with r hr
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => freeIntegrand_eq hd hs hsd hr.1 hr.2.le (le_of_lt ht))
  have hlim : Tendsto (fun r : ℝ => ∫ t in Ioi (0 : ℝ), (1 / 4) * noiseE r (limFun hd s t)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), (1 / 4) * packetLimit s t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => 2 * (1 + t) ^ (-(1 + s))) ?_ ?_
      (integrableOn_dom s hs) ?_
    · exact Eventually.of_forall fun r =>
        (((stronglyMeasurable_noiseE_limFun hd s r).const_mul (1 / 4)).aestronglyMeasurable)
    · filter_upwards [hmem] with r hr
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have hb := abs_noiseE_le hr.1 (limFun hd s t) (C := 8 * (1 + t) ^ (-(1 + s)))
        (fun a b ha hb => abs_packetB_block_le hd hs (le_of_lt ht) hr.2.le ha hb)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)]
      linarith
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have h := tendsto_noiseE (measurable_limFun hd s t)
        (continuousAt_packetB_block hd s (le_of_lt ht))
      have e : limFun hd s t 0 0 = packetLimit s t := packetB_block_zero hd s t
      rw [e] at h
      exact h.const_mul (1 / 4)
  rw [integral_const_mul] at hlim
  exact hlim.congr' (hev.mono fun r h => h.symm)

/-- **P28 (d), with the sign of the limit.** The free integral converges, as `r -> 0+`, to a strictly positive constant. -/
theorem tendsto_freeRlim_pos (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun r : ℝ => ∫ t in Ioi (0 : ℝ),
        ∫ z, packetB hd z.2 (rieszFieldSmooth s (freeDens hd r t) z.1) ∂(densMeas (freeDens hd r t)))
      (𝓝[>] 0) (𝓝 c) :=
  ⟨_, packetConst_pos hs, tendsto_freeRlim hd hs hsd⟩

end KineticRiesz.Impl.LaneH.Packet
