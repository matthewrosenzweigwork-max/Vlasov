module
public import KineticRiesz.Ext.KRReview.Run

/-! TR19. The two bounded U-statistic estimates and the cutoff procedure are
the ones used by FailureNearFieldMean.fv5e_pairs_of_I4K. For staggered pairs,
nearData_small replaces the common-center counting argument. -/
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}

theorem energy_of_endpoints (hd : 2 ≤ d) {s a : ℝ} (hs' : 0 < s) (hsd : s < d)
    (ha : s * a < 1) {δ : FailData d} (hδ : IsFailData d s δ)
    {M : ℝ≥0∞} (hM : M ≠ ∞) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {P : ℕ → (n : ℕ) → Measure (Config d (2*n))}
    (hD : ∀ᶠ j in atTop, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      NearData (stepH a (2*n)) c R₀ M (P j n))
    (hI4K : ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ hk : k ≤ 2 * n, InformationTheory.klDiv (margLE k hk (P j n))
        (prodLaw (failF δ s) k) ≤ ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∫⁻ Z, ENNReal.ofReal |(2 * ((2 * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 -
          (kineticPart (failF δ s)).toReal / 2| ∂(P j n) ≤ ENNReal.ofReal ε ∧
      ∫⁻ Z, ENNReal.ofReal |(((2 * n : ℕ) : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s (failF δ s)).toReal - (interactionNeg s (failF δ s)).toReal) / 2|
          ∂(P j n) ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs', hsd⟩
  have hs0 := hs'.le
  have hg1 : 1 ≤ (2:ℕ) := by omega
  have hgN : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  obtain ⟨hfP, hfc, hfs⟩ := KineticRiesz.Impl.LaneG.FailEnt.failF_pair_isProbDensity hd hδ
  have hfm : Measurable (failF δ s) := hfc.measurable
  have : IsProbabilityMeasure (densMeas (failF δ s)) := isProbabilityMeasure_densMeas hfP
  obtain ⟨R, hRsub⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : Phase d)
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hzero : ∀ z : Phase d, R' < ‖z‖ → failF δ s z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hRsub h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R 0]
  have hV : ∀ z : Phase d, R' < ‖z.2‖ → failF δ s z = 0 := fun z hz =>
    hzero z (lt_of_lt_of_le hz (norm_snd_le z))
  have hRx : ∀ z : Phase d, R' < ‖z.1‖ → failF δ s z = 0 := fun z hz =>
    hzero z (lt_of_lt_of_le hz (norm_fst_le z))
  obtain ⟨-, hPos, hNeg⟩ := vlasovEnergyFinite_of_cc hs hfP hfc hfs
  have hρC : 0 ≤ R₀ := hR₀
  set L : ℝ := 2 * R' + R₀ + 4 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨r₀, hr₀, hclose⟩ := exists_potTr_close (by omega : 1 ≤ d) (failF δ s) hfm hs0 hRx
    (by rw [hL]; linarith) hL0 hPos.ne hNeg.ne hε3
  obtain ⟨r, hr, hrr₀, hnear⟩ := small_crossCost hd hs' hsd (C:=4*M) (by finiteness) (ENNReal.ofReal_pos.mpr (show 0 < ε/3/2 by positivity)) (lt_min hr₀ one_pos)
  have hr1 : r ≤ 1 := hrr₀.trans (min_le_right _ _)
  have hrL : r ≤ L := by rw [hL]; linarith
  have hcl := hclose r hr (hrr₀.trans (min_le_left _ _))
  obtain ⟨x₁, hx₁, hrate₁⟩ := exists_rate_le (a := 6 * (R' ^ 2) ^ 2) (b := 9 * (2 * R' ^ 2 + 1) ^ 2)
    (c := R' ^ 2 / 2) hε
  obtain ⟨x₂, hx₂, hrate₂⟩ := exists_rate_le (a := 6 * (|gRad s r| + |gRad s L|) ^ 2)
    (b := 9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2) (c := 0) hε3
  set η : ℝ := min x₁ x₂ with hηdef
  have hη : 0 < η := lt_min hx₁ hx₂
  have h2 := hI4K 2 (by norm_num) η hη
  have h4 := hI4K 4 (by norm_num) η hη
  filter_upwards [h2, h4, hD] with j hj2 hj4 hj
  obtain ⟨c,hc,hj⟩ := hj
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hgN
  filter_upwards [hj2, hj4, nearData_small hs' ha hc hj hε3 hr hr1 hrL
    (show R₀ ≤ L by rw [hL]; linarith) hnear, hj, hgN.eventually (eventually_ge_atTop 4), hNt.eventually (eventually_ge_atTop η⁻¹)]
    with n hk2 hk4 hnf hP hN4 hNη
  obtain ⟨hPp, hsym⟩ := nearData_prob_symm hP
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have : 0 < 2 * n := by omega
    exact_mod_cast this
  have hNinv : (((2 * n : ℕ) : ℝ))⁻¹ ≤ η := by
    rw [inv_le_comm₀ hNpos hη]; exact hNη
  have hη2 : 0 ≤ Real.sqrt (2 * η) := Real.sqrt_nonneg _
  constructor
  · refine (kinetic_mean_le_of_klDiv hN4 hsym (failF δ s) hfm hV hη.le (hk2 _) (hk4 _)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hb := hrate₁ η hη.le (min_le_left _ _)
    have e1 : 9 * (2 * R' ^ 2 + 1) ^ 2 / ((2 * n : ℕ) : ℝ) =
        9 * (2 * R' ^ 2 + 1) ^ 2 * (((2 * n : ℕ) : ℝ))⁻¹ := by rw [div_eq_mul_inv]
    have e2 : R' ^ 2 / (2 * ((2 * n : ℕ) : ℝ)) =
        R' ^ 2 / 2 * (((2 * n : ℕ) : ℝ))⁻¹ := by field_simp
    rw [e1, e2]
    refine le_trans ?_ hb
    gcongr
  · refine (interaction_mean_le_of_klDiv hN4 hsym (failF δ s) hs0 hr hrL hη.le (hk2 _) (hk4 _)
      _).trans ?_
    have hA : Real.sqrt (6 * (|gRad s r| + |gRad s L|) ^ 2 * Real.sqrt (2 * η) +
        9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2 / ((2 * n : ℕ) : ℝ)) ≤ ε / 3 := by
      have hb := hrate₂ η hη.le (min_le_right _ _)
      rw [zero_mul, add_zero] at hb
      refine le_trans ?_ hb
      rw [div_eq_mul_inv]
      gcongr
    have hB : |((interactionPos s (failF δ s)).toReal - (interactionNeg s (failF δ s)).toReal) -
        ∫ x, potTr s r L x ∂((densMeas (failF δ s)).prod (densMeas (failF δ s)))| / 2 ≤ ε / 3 := by
      linarith [abs_nonneg (((interactionPos s (failF δ s)).toReal -
        (interactionNeg s (failF δ s)).toReal) -
        ∫ x, potTr s r L x ∂((densMeas (failF δ s)).prod (densMeas (failF δ s))))]
    calc _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hA) (ENNReal.ofReal_le_ofReal hB)) hnf
      _ = ENNReal.ofReal ε := by
          conv_rhs => rw [show ε = ε / 3 + ε / 3 + ε / 3 by ring]
          rw [ENNReal.ofReal_add (by positivity) hε3.le, ENNReal.ofReal_add hε3.le hε3.le]

#print axioms energy_of_endpoints
end KineticRiesz.Pro.Round

