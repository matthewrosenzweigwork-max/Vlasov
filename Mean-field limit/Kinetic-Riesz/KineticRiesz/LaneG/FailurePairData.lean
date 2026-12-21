module

public import KineticRiesz.LaneG.FailureCap
public import KineticRiesz.LaneG.FailureDataAdm
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# th:failure, node F5c: an admissible bundle for pairs (`d ≥ 2`)

Concrete numbers: all radii `κ = 1/16`; `rC = rP` the normalised radial bump on `B(0,κ)`;
`π` the bump on `(1-κ, 1+κ)`, `ϑ` the bump on `(-κ, κ)`; `g = capDens d κ`; allowed-set constants
`C₀ = max 1 (delC₀(M / mass) d)`, `R₀ = 1`, `r = κ/8`, `ρ₄ = κ/16`, `c₄` half a lower bound for the four-ball
masses; `D, H` as in l.6164-6167. Theorem `exists_isFailData_pairs`: non-vacuity of `IsFailData`
on the pair range (B's review N3a concerns `d = 1` only).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG

variable {d : ℕ}

/-- The common radius. -/
@[expose] def kap : ℝ := 1 / 16

theorem kap_pos : 0 < kap := by norm_num [kap]

/-- Radial profile of the normalised bump on `B(0,κ)` in `ℝ^d`. -/
@[expose] def radDens (d : ℕ) (κ t : ℝ) : ℝ :=
  (∫ x : Pos d, bumpE (0 : Pos d) κ x)⁻¹ * expNegInvGlue (κ ^ 2 - t ^ 2)

theorem radDens_norm (κ : ℝ) (x : Pos d) : radDens d κ ‖x‖ = nbumpE volume (0 : Pos d) κ x := by
  simp [radDens, nbumpE, bumpE]

theorem radDens_antitone {κ : ℝ} {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    radDens d κ t' ≤ radDens d κ t := by
  have hI : 0 ≤ (∫ x : Pos d, bumpE (0 : Pos d) κ x)⁻¹ := inv_nonneg.2 (integral_nonneg fun x => bumpE_nonneg _ _ _)
  exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by nlinarith)) hI

theorem tsupport_nbumpE_subset {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)
    (a : E) {ρ : ℝ} (hρ : 0 ≤ ρ) : tsupport (nbumpE μ a ρ) ⊆ Metric.closedBall a ρ :=
  (tsupport_mul_subset_right (f := fun _ : E => (∫ y, bumpE a ρ y ∂μ)⁻¹) (g := bumpE a ρ)).trans
    (tsupport_bumpE_subset hρ)

theorem tsupport_capDens_subset (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    tsupport (capDens d hd ε) ⊆ Metric.closedBall (eLast d hd) ε :=
  (tsupport_mul_subset_right (g := bumpE (eLast d hd) ε)).trans (tsupport_bumpE_subset hε)

/-- The concrete bundle for pairs. -/
@[expose] def pairBundle (d : ℕ) (hd : 2 ≤ d) (s : ℝ) : FailData d where
  rC := radDens d kap
  rP := radDens d kap
  ρC := kap
  ρP := kap
  π := nbumpE volume (1 : ℝ) kap
  g := capDens d hd kap
  ϑ := nbumpE volume (0 : ℝ) kap
  χ := fun _ => 0
  C₀ := max 1 (KineticRiesz.Impl.Deletion.delC₀
    (radDens d kap 0 / ∫ x in Metric.closedBall (0 : Pos d) (kap / 2), radDens d kap ‖x‖) d)
  R₀ := 1
  r := kap / 8
  ρ₄ := kap / 16
  c₄ := (1 / 2) * (radDens d kap (kap / 8 + kap / 16) *
    volume.real (Metric.closedBall (0 : Pos d) (kap / 16)))
  D := if s = 0 then 3 else (2 / d + 1 / s) / 3
  H := if s = 0 then 1000 else (1 / d + 2 / s) / 3

theorem abs_inner_pm {u n w : Pos d} {p : ℝ} (hu : u = p • n ∨ u = -(p • n)) :
    |inner ℝ u w| = |p| * |inner ℝ n w| := by
  rcases hu with rfl | rfl <;> simp [inner_smul_left, inner_neg_left, abs_mul]

theorem mem_failUSupport_pairs (hd : 2 ≤ d) (s : ℝ) {u : Pos d}
    (hu : u ∈ failUSupport (pairBundle d hd s) s) :
    ∃ p n, |p - 1| ≤ kap ∧ ‖n - eLast d hd‖ ≤ kap ∧ (u = p • n ∨ u = -(p • n)) := by
  simp only [failUSupport, hd, ↓reduceIte, mem_ofPred_eq] at hu
  obtain ⟨p, hp, n, -, hn, hu⟩ := hu
  have hp' := tsupport_nbumpE_subset volume (1 : ℝ) kap_pos.le hp
  have hn' := tsupport_capDens_subset hd kap_pos.le hn
  rw [Metric.mem_closedBall, Real.dist_eq] at hp'
  rw [Metric.mem_closedBall, dist_eq_norm] at hn'
  exact ⟨p, n, hp', hn', hu⟩

theorem pair_disjoint (hd : 2 ≤ d) (s : ℝ) (C C' P P' : Pos d)
    {u u' : Pos d} (hu : u ∈ failUSupport (pairBundle d hd s) s)
    (hu' : u' ∈ failUSupport (pairBundle d hd s) s)
    (hC : ‖C‖ ≤ kap) (hC' : ‖C'‖ ≤ kap) (hP : ‖P‖ ≤ kap) (hP' : ‖P'‖ ≤ kap) :
    C + P + u ≠ srcS d (C' + P' + u') := by
  intro heq
  obtain ⟨p, n, hp, hn, hu⟩ := mem_failUSupport_pairs hd s hu
  obtain ⟨p', n', hp', hn', hu'⟩ := mem_failUSupport_pairs hd s hu'
  set e := eLast d hd with he
  set e1 : Pos d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 with he1
  have hen : ‖e‖ = 1 := norm_eLast hd
  have he1n : ‖e1‖ = 1 := by simp [he1]
  have hee1 : inner ℝ e e1 = 0 := by
    have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    simp [he, he1, eLast, EuclideanSpace.inner_single_left, hne]
  have hSe : srcS d e = e1 := srcS_single_last hd
  have hk : kap = 1 / 16 := rfl
  -- inner products against `e`
  have h1 : inner ℝ (C + P + u) e = inner ℝ (srcS d (C' + P' + u')) e := by rw [heq]
  rw [inner_sec5_symm (isSec5Symmetry_srcS d) (C' + P' + u') e, hSe] at h1
  simp only [inner_add_left] at h1
  have bC : |inner ℝ C e| ≤ kap := (abs_real_inner_le_norm C e).trans (by rw [hen, mul_one]; exact hC)
  have bP : |inner ℝ P e| ≤ kap := (abs_real_inner_le_norm P e).trans (by rw [hen, mul_one]; exact hP)
  have bC' : |inner ℝ C' e1| ≤ kap := (abs_real_inner_le_norm C' e1).trans (by rw [he1n, mul_one]; exact hC')
  have bP' : |inner ℝ P' e1| ≤ kap := (abs_real_inner_le_norm P' e1).trans (by rw [he1n, mul_one]; exact hP')
  -- `|⟪n, e⟫| ≥ 1 - κ`, `|⟪n', e1⟫| ≤ κ`
  have hne : 1 - kap ≤ inner ℝ n e := by
    have hdec : inner ℝ n e = inner ℝ (n - e) e + 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hen]; ring
    have := (abs_le.1 ((abs_real_inner_le_norm (n - e) e).trans (by simpa [hen] using hn))).1
    linarith
  have hn'e1 : |inner ℝ n' e1| ≤ kap := by
    have hdec : inner ℝ n' e1 = inner ℝ (n' - e) e1 := by rw [inner_sub_left, hee1, sub_zero]
    rw [hdec]; exact (abs_real_inner_le_norm _ _).trans (by rw [he1n, mul_one]; exact hn')
  have hp0 : 1 - kap ≤ |p| := by
    have := (abs_le.1 hp).1
    have hp0' : 0 < p := by rw [hk] at this; linarith
    rw [abs_of_pos hp0']; linarith
  have hp'1 : |p'| ≤ 1 + kap := by
    have := abs_le.1 hp'; rw [abs_le]; constructor <;> [rw [hk] at this ⊢; skip] <;> linarith [this.1, this.2]
  have bu : (1 - kap) * (1 - kap) ≤ |inner ℝ u e| := by
    rw [abs_inner_pm hu]
    have hne' : 1 - kap ≤ |inner ℝ n e| := hne.trans (le_abs_self _)
    exact mul_le_mul hp0 hne' (by rw [hk]; norm_num) (abs_nonneg _)
  have bu' : |inner ℝ u' e1| ≤ (1 + kap) * kap := by
    rw [abs_inner_pm hu']
    exact mul_le_mul hp'1 hn'e1 (abs_nonneg _) (by rw [hk]; norm_num)
  have bC1 := abs_le.1 bC
  have bP1 := abs_le.1 bP
  have bC2 := abs_le.1 bC'
  have bP2 := abs_le.1 bP'
  have bu2 := abs_le.1 bu'
  rw [hk] at bC1 bP1 bC2 bP2 bu2 bu
  rcases le_abs'.1 bu with hneg | hpos
  · linarith
  · linarith

theorem radDens_pos {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 ≤ t) (ht : t < κ) : 0 < radDens d κ t := by
  have hI : 0 < ∫ x : Pos d, bumpE (0 : Pos d) κ x := integral_bumpE_pos volume 0 hκ
  exact mul_pos (inv_pos.2 hI) (expNegInvGlue.pos_of_pos (by nlinarith))

theorem continuous_radDens_norm (κ : ℝ) : Continuous fun x : Pos d => radDens d κ ‖x‖ := by
  simp only [radDens_norm]; exact (contDiff_nbumpE volume (0 : Pos d) κ (n := 0)).continuous

theorem hasCompactSupport_radDens_norm {κ : ℝ} (hκ : 0 ≤ κ) :
    HasCompactSupport fun x : Pos d => radDens d κ ‖x‖ := by
  simp only [radDens_norm]; exact hasCompactSupport_nbumpE volume (0 : Pos d) hκ

/-- Four-ball masses exceed `c₄`. -/
theorem fourBall_mass (c0 : Pos d) (hc0 : ‖c0‖ = kap / 8) :
    (1 / 2) * (radDens d kap (kap / 8 + kap / 16) *
      volume.real (Metric.closedBall (0 : Pos d) (kap / 16))) <
      ∫ x in Metric.closedBall c0 (kap / 16), radDens d kap ‖x‖ := by
  have hk : kap = 1 / 16 := rfl
  set m := radDens d kap (kap / 8 + kap / 16)
  have hm : 0 < m := radDens_pos kap_pos (by rw [hk]; norm_num) (by rw [hk]; norm_num)
  have hV : volume.real (Metric.closedBall c0 (kap / 16)) =
      volume.real (Metric.closedBall (0 : Pos d) (kap / 16)) := by
    simp only [measureReal_def, Measure.addHaar_closedBall_center]
  have hVpos : 0 < volume.real (Metric.closedBall (0 : Pos d) (kap / 16)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (by rw [hk]; norm_num)).ne'
      measure_closedBall_lt_top.ne
  have hle : ∫ x in Metric.closedBall c0 (kap / 16), m ≤
      ∫ x in Metric.closedBall c0 (kap / 16), radDens d kap ‖x‖ := by
    refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      ((continuous_radDens_norm kap).integrable_of_hasCompactSupport
        (hasCompactSupport_radDens_norm kap_pos.le)).integrableOn
      Metric.isClosed_closedBall.measurableSet fun x hx => ?_
    refine radDens_antitone (norm_nonneg x) ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have := norm_le_insert' x c0
    linarith [norm_sub_norm_le x c0]
  rw [setIntegral_const, hV, smul_eq_mul] at hle
  nlinarith

/-- **F5c**: non-vacuity of `IsFailData` on the pair range. -/
theorem isFailData_pairBundle (hd : 2 ≤ d) {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    IsFailData d s (pairBundle d hd s) := by
  have hk : kap = 1 / 16 := rfl
  have hκ := kap_pos
  have hrad : ∀ x : Pos d, radDens d kap ‖x‖ = nbumpE volume (0 : Pos d) kap x := radDens_norm kap
  have hpos : ∀ x : Pos d, ‖x‖ < kap → 0 < radDens d kap ‖x‖ := fun x hx =>
    radDens_pos hκ (norm_nonneg x) hx
  have hzero : ∀ x : Pos d, kap ≤ ‖x‖ → radDens d kap ‖x‖ = 0 := fun x hx => by
    rw [hrad]; by_contra h
    have := (nbumpE_ne_zero_iff volume (0 : Pos d) hκ).1 h
    rw [sub_zero] at this; linarith
  have hint : (∫ x : Pos d, radDens d kap ‖x‖) = 1 := by
    simp only [hrad]; exact integral_nbumpE volume (0 : Pos d) hκ
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Pos d => radDens d kap ‖x‖) := by
    simp only [hrad]; exact contDiff_nbumpE volume (0 : Pos d) kap
  refine ⟨hκ, hκ, hsmooth, hsmooth, hpos, hzero, hpos, hzero, hint, hint, fun hd' => ?_, fun h1 => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨contDiff_nbumpE volume (1 : ℝ) kap, nbumpE_nonneg volume (1 : ℝ) hκ,
      integral_nbumpE volume (1 : ℝ) hκ, hasCompactSupport_nbumpE volume (1 : ℝ) hκ.le, ?_,
      contDiff_nbumpE volume (0 : ℝ) kap, nbumpE_nonneg volume (0 : ℝ) hκ,
      integral_nbumpE volume (0 : ℝ) hκ, hasCompactSupport_nbumpE volume (0 : ℝ) hκ.le,
      kap, capDens_isSec5CapData hd hκ (by rw [hk]; norm_num)⟩
    intro p hp
    have := tsupport_nbumpE_subset volume (1 : ℝ) hκ.le hp
    rw [Metric.mem_closedBall, Real.dist_eq, hk] at this
    have := (abs_le.1 this).1
    show 0 < p; linarith
  · omega
  · intro C C' P P' u hu u' hu' hC hC' hP hP'
    exact pair_disjoint hd s C C' P P' hu hu' hC hC' hP hP'
  · exact lt_of_lt_of_le one_pos (le_max_left _ _)
  · show 2 * kap < 1; rw [hk]; norm_num
  · intro _
    exact ⟨radDens d kap 0, fun x => radDens_antitone le_rfl (norm_nonneg x), le_max_right _ _⟩
  · intro hs0
    refine ⟨by show (0:ℝ) < kap / 16; positivity, by show (0:ℝ) < kap / 8; positivity,
      by show kap / 8 + kap / 16 < kap / 2; rw [hk]; norm_num, ?_, fun hd'' j hj σ hσ => ?_⟩
    · show 0 < (1 / 2) * (radDens d kap (kap / 8 + kap / 16) *
        volume.real (Metric.closedBall (0 : Pos d) (kap / 16)))
      have hm : 0 < radDens d kap (kap / 8 + kap / 16) :=
        radDens_pos hκ (by rw [hk]; norm_num) (by rw [hk]; norm_num)
      have hV : 0 < volume.real (Metric.closedBall (0 : Pos d) (kap / 16)) := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (by rw [hk]; norm_num)).ne'
          measure_closedBall_lt_top.ne
      positivity
    · refine fourBall_mass _ ?_
      have hsn : ‖(EuclideanSpace.single j (1 : ℝ) : Pos d)‖ = 1 := by simp
      rw [norm_smul, Real.norm_eq_abs, hsn, mul_one, abs_mul]
      rcases hσ with rfl | rfl <;> simp [pairBundle, abs_of_pos (show (0:ℝ) < kap / 8 by positivity)]
  · intro hs0
    have hs0' : s ≠ 0 := hs0.ne'
    have hsd : s < d := by rcases hs with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd h hs0'
    have hdpos : (0 : ℝ) < d := hs0.trans hsd
    have hlt : 1 / (d : ℝ) < 1 / s := one_div_lt_one_div_of_lt hs0 hsd
    show 1 / (d : ℝ) < (if s = 0 then 3 else (2 / d + 1 / s) / 3) ∧
      (if s = 0 then (3 : ℝ) else (2 / d + 1 / s) / 3) < (if s = 0 then 1000 else (1 / d + 2 / s) / 3) ∧
      (if s = 0 then (1000 : ℝ) else (1 / d + 2 / s) / 3) < 1 / s
    simp only [hs0', ↓reduceIte]
    have e1 : 2 / (d : ℝ) = 2 * (1 / d) := by ring
    have e2 : 2 / s = 2 * (1 / s) := by ring
    rw [e1, e2]
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro hs0
    show (if s = 0 then (3 : ℝ) else _) = 3 ∧ (if s = 0 then (1000 : ℝ) else _) = 1000
    simp [hs0]

theorem exists_isFailData_pairs (hd : 2 ≤ d) {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ δ : FailData d, IsFailData d s δ :=
  ⟨pairBundle d hd s, isFailData_pairBundle hd hs⟩

end KineticRiesz.Impl.LaneG.Failure
