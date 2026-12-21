module

public import KineticRiesz.Impl.LaneD.X7gDens
public import KineticRiesz.Impl.LaneE.X5dDensP
public import KineticRiesz.Impl.LaneD.SpatialDecay

/-!
# X7g node GP.4c, sub-step c2: group density `≤ C min(W,A)^d` (source l.8818-8828)

"The sources with `min(|v'|,|v'-v|) < ...` ... their velocities belong to two balls ... and the phase density stays
bounded" and "spatial density at most `C D_W` with `D_W = min(W,A)^d`, by the same two-ball argument and
eq:densityP". Both are stated in the dual form of GP.1s: for measurable `φ ≥ 0` on positions,
`∫ 1_G f₀(z) φ(X_t z) dz ≤ (density bound) · ∫ φ`.

* `group_lintegral_le_two_balls` (W branch): labels with `min(|V_{a₁}|, |V_{a₁} - v|) < 2W` have time-`t` velocities in
  two balls of radius `2W + 1` (stopping rule), so GP.1s gives `M₀ · 2 |B(0, 2W + 1)|`.
* `lintegral_le_densP` (A branch, eq:densityP): if every characteristic has `|V_t - V_0| ≤ P`, the transported
  density is at most `densPConstE f₀ 1 P = (∑_ν sup_{D_ν} f₀) · |B(0, √d (P + 1))|` (E's staged X5d.2 slice bound).
* `group_lintegral_le_min` combines both: `≤ K_d (M₀ + ∑_ν sup_{D_ν} f₀) min(W,A)^d`, `K_d` depending on `d` only.
Constants never depend on the support of `f₀`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- The first slab sum of eq:slabs, `∑_ν sup_{D_ν} f₀`, in `ℝ≥0∞`. -/
noncomputable def slabSum (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)

/-- **GP.4c c2, W branch (two balls, l.8819-8820, l.8827-8828).** -/
theorem group_lintegral_le_two_balls {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {M₀ : ℝ} (hM₀ : ∀ z, f₀ z ≤ M₀) {a₁ Δ : ℝ}
    (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {W : ℝ} (hW : 0 ≤ W) {v : Pos d} {G : Set (Phase d)}
    (hGW : ∀ z ∈ G, min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - v‖ < 2 * W)
    {t : ℝ} (ht : t ∈ Icc a₁ (a₁ + Δ)) (φ : Pos d → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z * φ (Φ t z).1 ≤
      ENNReal.ofReal M₀ * (2 * volume (closedBall (0 : Pos d) (2 * W + 1))) * ∫⁻ x, φ x := by
  have hV : MeasurableSet (closedBall (0 : Pos d) (2 * W + 1) ∪ closedBall v (2 * W + 1)) :=
    measurableSet_closedBall.union measurableSet_closedBall
  refine (lintegral_label_le hs hb hf hΦ (hI ht) hM₀ hV (fun z hz _ => ?_) φ hφ).trans ?_
  · have h1 := hstop t ht z
    have h4 : ∀ u : Pos d, ‖(Φ t z).2 - u‖ ≤ 1 + ‖(Φ a₁ z).2 - u‖ := fun u => by
      have := norm_add_le ((Φ t z).2 - (Φ a₁ z).2) ((Φ a₁ z).2 - u)
      rw [sub_add_sub_cancel] at this
      linarith
    rcases min_lt_iff.1 (hGW z hz) with h2 | h2
    · left
      rw [mem_closedBall, dist_eq_norm]
      have := h4 0
      simp only [sub_zero] at this ⊢
      linarith
    · right
      rw [mem_closedBall, dist_eq_norm]
      have := h4 v
      linarith
  · gcongr
    refine (measure_union_le _ _).trans ?_
    rw [Measure.addHaar_closedBall volume v (by linarith),
      ← Measure.addHaar_closedBall volume (0 : Pos d) (by linarith)]
    exact (two_mul _).ge

/-- **GP.4c c2, A branch (eq:densityP, l.8756-8763, l.8828).** If every characteristic moves its velocity by at
most `P` up to time `t`, the transported density of `f₀ ≥ 0` is at most `densPConstE f₀ 1 P`. -/
theorem lintegral_le_densP {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) {P : ℝ}
    (hP : ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) (G : Set (Phase d)) (φ : Pos d → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z * φ (Φ t z).1 ≤
      LaneE.X5d.densPConstE f₀ 1 P * ∫⁻ x, φ x := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  obtain ⟨Y, Yi, hYc, hYic, hinv, -, hΦY, hmp⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hYt : Continuous (Y t) := hYc.comp (continuous_const.prodMk continuous_id)
  have hYit : Continuous (Yi t) := hYic.comp (continuous_const.prodMk continuous_id)
  let e : Phase d ≃ₜ Phase d :=
    { toFun := Y t, invFun := Yi t, left_inv := (hinv t).1, right_inv := (hinv t).2,
      continuous_toFun := hYt, continuous_invFun := hYit }
  have hemb : MeasurableEmbedding (Y t) := e.measurableEmbedding
  set H : Phase d → ℝ≥0∞ := fun w => ENNReal.ofReal (f₀ (Yi t w)) * φ w.1 with hH
  have hle : ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z * φ (Φ t z).1 ≤ ∫⁻ w, H w := by
    rw [← (hmp t).lintegral_comp_emb hemb H]
    refine lintegral_mono fun z => ?_
    simp only [hH, (hinv t).1 z, hΦY t ht]
    gcongr
    by_cases hz : z ∈ G
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; exact zero_le
  refine hle.trans ?_
  have hPsi : ∀ y, ‖(Yi t y).2 - y.2‖ ≤ P := fun y => by
    have hy : Φ t (Yi t y) = y := by rw [hΦY t ht]; exact (hinv t).2 y
    have := hP (Yi t y)
    rw [hy, norm_sub_rev] at this
    exact this
  have hm : Measurable fun w : Phase d => ENNReal.ofReal (f₀ (Yi t w)) :=
    ENNReal.measurable_ofReal.comp (hf0c.comp hYit).measurable
  calc ∫⁻ w, H w = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (f₀ (Yi t (x, v))) * φ x := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod H ((hm.mul (hφ.comp measurable_fst)).aemeasurable)
    _ = ∫⁻ x, (∫⁻ v, ENNReal.ofReal (f₀ (Yi t (x, v)))) * φ x := by
        refine lintegral_congr fun x => ?_
        exact lintegral_mul_const (φ x) (f := fun v => ENNReal.ofReal (f₀ (Yi t (x, v))))
          (hm.comp measurable_prodMk_left)
    _ ≤ ∫⁻ x, LaneE.X5d.densPConstE f₀ 1 P * φ x := by
        refine lintegral_mono fun x => ?_
        gcongr
        exact LaneE.X5d.lintegral_slice_le zero_le_one (fun z => (one_mul (f₀ z)).symm.le) hPsi x
    _ = LaneE.X5d.densPConstE f₀ 1 P * ∫⁻ x, φ x := lintegral_const_mul _ hφ

/-- **GP.4c c2 (group density `≤ C D_W`, `D_W = min(W,A)^d`, l.8827-8828).** On a completed subinterval with the
velocity envelope `‖V_{a₁} z - z.2‖ ≤ A - 2` (so `1 + P(t) ≤ A` on it), the group `min(|v'|, |v'-v|) < 2W` has
transported density at most `K_d (M₀ + ∑_ν sup_{D_ν} f₀) min(W,A)^d`, in the dual form. -/
theorem group_lintegral_le_min (hd : 1 ≤ d) {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {M₀ : ℝ} (hM₀ : ∀ z, f₀ z ≤ M₀) {a₁ Δ : ℝ}
    (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {A : ℝ} (hA : ∀ z, ‖(Φ a₁ z).2 - z.2‖ ≤ A - 2)
    {W : ℝ} (hW : 1 ≤ W) {v : Pos d} {G : Set (Phase d)}
    (hGW : ∀ z ∈ G, min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - v‖ < 2 * W)
    {t : ℝ} (ht : t ∈ Icc a₁ (a₁ + Δ)) (φ : Pos d → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z * φ (Φ t z).1 ≤
      ENNReal.ofReal (2 * (3 * Real.sqrt d) ^ d) * volume (ball (0 : Pos d) 1) *
        (ENNReal.ofReal M₀ + slabSum f₀) * ENNReal.ofReal (min W A ^ d) * ∫⁻ x, φ x := by
  have hA2 : 2 ≤ A := by
    have := hA 0
    have h0 := norm_nonneg ((Φ a₁ 0).2 - (0 : Phase d).2)
    linarith
  have hsq : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  set vB : ℝ≥0∞ := volume (ball (0 : Pos d) 1) with hvB
  set K : ℝ := 2 * (3 * Real.sqrt d) ^ d with hK
  have hpow : ∀ {r c : ℝ}, 0 ≤ r → r ≤ 3 * Real.sqrt d * c → 2 * r ^ d ≤ K * c ^ d := fun {r c} hr hrc => by
    have h1 : r ^ d ≤ (3 * Real.sqrt d * c) ^ d := pow_le_pow_left₀ hr hrc d
    rw [mul_pow] at h1
    rw [hK]
    linarith
  rcases le_or_gt W A with hWA | hWA
  · rw [min_eq_left hWA]
    refine (group_lintegral_le_two_balls hs hb hf hΦ hM₀ hI hstop (by linarith) hGW ht φ hφ).trans ?_
    have hvol : 2 * volume (closedBall (0 : Pos d) (2 * W + 1)) ≤ ENNReal.ofReal K * vB * ENNReal.ofReal (W ^ d) := by
      rw [Measure.addHaar_closedBall _ _ (by linarith), finrank_euclideanSpace_fin]
      have hr : 2 * (2 * W + 1) ^ d ≤ K * W ^ d :=
        hpow (r := 2 * W + 1) (c := W) (by linarith) (by nlinarith)
      calc 2 * (ENNReal.ofReal ((2 * W + 1) ^ d) * vB)
          = ENNReal.ofReal (2 * (2 * W + 1) ^ d) * vB := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
        _ ≤ ENNReal.ofReal (K * W ^ d) * vB := by gcongr
        _ = ENNReal.ofReal K * vB * ENNReal.ofReal (W ^ d) := by
            rw [ENNReal.ofReal_mul (by rw [hK]; positivity)]; ring
    calc ENNReal.ofReal M₀ * (2 * volume (closedBall (0 : Pos d) (2 * W + 1))) * ∫⁻ x, φ x
        ≤ (ENNReal.ofReal M₀ + slabSum f₀) * (ENNReal.ofReal K * vB * ENNReal.ofReal (W ^ d)) *
            ∫⁻ x, φ x := by
          gcongr
          exact le_self_add
      _ = _ := by ring
  · rw [min_eq_right hWA.le]
    have hP : ∀ z, ‖(Φ t z).2 - z.2‖ ≤ A - 1 := fun z => by
      have h1 := hstop t ht z
      have h2 := hA z
      have := norm_add_le ((Φ t z).2 - (Φ a₁ z).2) ((Φ a₁ z).2 - z.2)
      rw [sub_add_sub_cancel] at this
      linarith
    refine (lintegral_le_densP hs hb hf hΦ (hI ht) hP G φ hφ).trans ?_
    have hrad : Real.sqrt (∑ _i : Fin d, (A - 1 + 1) ^ 2) = Real.sqrt d * A := by
      rw [sub_add_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by linarith)]
    have hvol : volume (closedBall (0 : Pos d) (Real.sqrt (∑ _i : Fin d, (A - 1 + 1) ^ 2))) ≤
        ENNReal.ofReal K * vB * ENNReal.ofReal (A ^ d) := by
      rw [hrad, Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
      have hr : (Real.sqrt d * A) ^ d ≤ K * A ^ d := by
        have h1 := hpow (r := Real.sqrt d * A) (c := A) (by positivity) (by nlinarith)
        have h0 : 0 ≤ (Real.sqrt d * A) ^ d := by positivity
        linarith
      calc ENNReal.ofReal ((Real.sqrt d * A) ^ d) * vB ≤ ENNReal.ofReal (K * A ^ d) * vB := by gcongr
        _ = ENNReal.ofReal K * vB * ENNReal.ofReal (A ^ d) := by
            rw [ENNReal.ofReal_mul (by rw [hK]; positivity)]; ring
    rw [LaneE.X5d.densPConstE, ENNReal.ofReal_one, one_mul]
    calc slabSum f₀ * volume (closedBall (0 : Pos d) (Real.sqrt (∑ _i : Fin d, (A - 1 + 1) ^ 2))) *
          ∫⁻ x, φ x
        ≤ (ENNReal.ofReal M₀ + slabSum f₀) * (ENNReal.ofReal K * vB * ENNReal.ofReal (A ^ d)) *
            ∫⁻ x, φ x := by
          gcongr
          exact le_add_self
      _ = _ := by ring

end KineticRiesz.Impl.LaneD.X7g
