module

public import KineticRiesz.Impl.LaneG.FailEntAllowedZero

/-!
# th:failure, sub-chain (v): measurability of the allowed-centre event for `s > 0`

The central law conditions on the allowed event (l.6188-6212). `lem_perturb`'s eq:motion needs
`IsAllowedCenters` itself, so the almost-sure transfer of eq:motion consequences (Fv1 within-group
distances at the endpoints, Fv5e energies) needs the event to be measurable. For `s = 0` this is
F's staged `measurableSet_allowed_zero`; here `s > 0`.

* `forall_Icc_iff_rat`: a right-locally-constant `f` and a continuous `g` satisfy `f ≤ g` on
  `[B, R₀]` iff they do at `R₀` and at the rationals of `[B, R₀]`;
* `eventually_card_filter_le_eq`: the eq:count number of centres within `R` is right-locally
  constant in `R`;
* `measurableSet_allowed_pos`: the allowed event is measurable for `s > 0`.

Provenance: the count measurability follows the proof of `measurable_card_filter` (lane F, staged
`Impl.LaneG.FailEntAllowedZero`); the `s = 0` analogue is F's `measurableSet_allowed_zero`.
UNCONDITIONAL. Consumers: Fv1 (a.s. form), Fv5e.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG

variable {d : ℕ}

/-- `f ≤ g` on `[B, R₀]` reduces to `R₀` and the rationals, for right-locally-constant `f` and
continuous `g`. -/
theorem forall_Icc_iff_rat {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ R, ∀ᶠ R' in 𝓝[>] R, f R' = f R) (B R₀ : ℝ) :
    (∀ R ∈ Icc B R₀, f R ≤ g R) ↔
      ((B ≤ R₀ → f R₀ ≤ g R₀) ∧ ∀ q : ℚ, (q : ℝ) ∈ Icc B R₀ → f q ≤ g q) := by
  refine ⟨fun h => ⟨fun hB => h R₀ ⟨hB, le_rfl⟩, fun q hq => h q hq⟩, fun ⟨h0, hq⟩ R hR => ?_⟩
  rcases eq_or_lt_of_le hR.2 with hRe | hRlt
  · rw [hRe]; exact h0 (hR.1.trans hR.2)
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ∀ᶠ R' in 𝓝[>] R, g R' < f R :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt)
  have h2 : ∀ᶠ R' in 𝓝[>] R, R' < R₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hRlt)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hf R).and (h1.and h2))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (mem_Ioi.1 hu)
  obtain ⟨hfq, hgq, hqR⟩ := hsub ⟨hq1, hq2⟩
  have := hq q ⟨hR.1.trans hq1.le, hqR.le⟩
  linarith

/-- The number of centres within distance `R` of `C i` is right-locally constant in `R`. -/
theorem eventually_card_filter_le_eq {n : ℕ} (C : Fin n → Pos d) (i : Fin n) (R : ℝ) :
    ∀ᶠ R' in 𝓝[>] R,
      (((Finset.univ.filter fun l => l ≠ i ∧ ‖C l - C i‖ ≤ R').card : ℕ) : ℝ) =
        ((Finset.univ.filter fun l => l ≠ i ∧ ‖C l - C i‖ ≤ R).card : ℝ) := by
  have hl : ∀ l : Fin n, ∀ᶠ R' in 𝓝[>] R, (‖C l - C i‖ ≤ R' ↔ ‖C l - C i‖ ≤ R) := by
    intro l
    rcases le_or_gt ‖C l - C i‖ R with h | h
    · filter_upwards [self_mem_nhdsWithin] with R' hR'
      exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hR')⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with R' hR'
      exact ⟨fun h' => absurd h' (not_le.2 hR'), fun h' => absurd h' (not_le.2 h)⟩
  filter_upwards [eventually_all.2 hl] with R' hR'
  congr 2
  exact Finset.filter_congr fun l _ => and_congr_right fun _ => hR' l

/-- **The allowed event is measurable for `s > 0`** (on group parameters `x i = (C i, P i)`). -/
theorem measurableSet_allowed_pos {s : ℝ} (hs : 0 < s) (D ρC ρP C₀ R₀ r ρ₄ c : ℝ) (m n : ℕ) :
    MeasurableSet {x : Fin n → Phase d |
      IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n (fun i => (x i).1) (fun i => (x i).2)} := by
  have hC : ∀ i, Measurable fun x : Fin n → Phase d => (x i).1 := fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hP : ∀ i, Measurable fun x : Fin n → Phase d => (x i).2 := fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  have hgc : Continuous fun R : ℝ => C₀ * (((m * n : ℕ) : ℝ) * R ^ d + Real.log (m * n : ℕ)) := by
    fun_prop
  have hcnt : ∀ (i : Fin n) (R : ℝ), Measurable fun x : Fin n → Phase d =>
      (((Finset.univ.filter fun l => l ≠ i ∧ ‖(x l).1 - (x i).1‖ ≤ R).card : ℕ) : ℝ) := by
    intro i R
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.measurable_sum _ fun l _ => Measurable.ite ?_ measurable_const measurable_const
    by_cases hli : l = i
    · simp [hli]
    · simpa [hli] using measurableSet_le ((hC l).sub (hC i)).norm measurable_const
  have hset : {x : Fin n → Phase d |
      IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n (fun i => (x i).1) (fun i => (x i).2)} =
      {x | (∀ i, ‖(x i).1‖ ≤ ρC ∧ ‖(x i).2‖ ≤ ρP) ∧
        (∀ i l, i ≠ l → 8 * sepB D (m * n) < ‖(x i).1 - (x l).1‖) ∧
        ∀ i, (sepB D (m * n) ≤ R₀ → (((Finset.univ.filter fun l => l ≠ i ∧ ‖(x l).1 - (x i).1‖ ≤ R₀).card : ℕ) : ℝ) ≤
            C₀ * (((m * n : ℕ) : ℝ) * R₀ ^ d + Real.log (m * n : ℕ))) ∧
          ∀ q : ℚ, (q : ℝ) ∈ Icc (sepB D (m * n)) R₀ →
            (((Finset.univ.filter fun l => l ≠ i ∧ ‖(x l).1 - (x i).1‖ ≤ (q : ℝ)).card : ℕ) : ℝ) ≤
              C₀ * (((m * n : ℕ) : ℝ) * (q : ℝ) ^ d + Real.log (m * n : ℕ))} := by
    ext x
    simp only [IsAllowedCenters, mem_ofPred_eq]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    have h0 : (s = 0 → ∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        c * n ≤ ((Finset.univ.filter fun i =>
          ‖(x i).1 - (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄).card : ℝ)) :=
      fun h => absurd h hs.ne'
    simp only [hs, true_implies]
    refine (and_iff_left h0).trans (forall_congr' fun i => ?_)
    exact forall_Icc_iff_rat hgc (eventually_card_filter_le_eq (fun l => (x l).1) i) _ R₀
  rw [hset]
  refine Measurable.setOf (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact Measurable.forall fun i =>
      (measurableSet_le (hC i).norm measurable_const).mem.and
        (measurableSet_le (hP i).norm measurable_const).mem
  · refine Measurable.forall fun i => Measurable.forall fun l => ?_
    exact measurable_const.imp (measurableSet_lt measurable_const ((hC i).sub (hC l)).norm).mem
  · refine Measurable.forall fun i => Measurable.and ?_ (Measurable.forall fun q => ?_)
    · exact measurable_const.imp (measurableSet_le (hcnt i R₀) measurable_const).mem
    · exact measurable_const.imp (measurableSet_le (hcnt i q) measurable_const).mem

end KineticRiesz.Impl.LaneG.Failure
