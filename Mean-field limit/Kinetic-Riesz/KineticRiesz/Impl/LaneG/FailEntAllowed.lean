module

public import KineticRiesz.Impl.LaneG.FailEntCpAdm
public import KineticRiesz.Impl.ManyAllowedPosGe
import all KineticRiesz.Impl.Deletion

/-!
# th:failure (iv), node Fiv2 (part d3-2): conditioning on the allowed event costs `exp(O(N))`

Source: sec:jointentropy l.6440 ("Conditioning costs `exp(O(N))`"); allowed set l.6160-6188.

* `restrDens q r`: the radial density `q ‖·‖` restricted to `closedBall 0 r` and renormalised;
* `cond_prod_prod`: conditioning a product measure on a product set;
* `cpLaw_eq_densLaw`: `cpLaw δ j = densLaw (restrDens rC ·) ⊗ densLaw (restrDens rP ·)`;
* `eventually_allowed_ge`: under `IsFailData` (`0 < s < d`), eventually in `n` the allowed event
  has probability at least `(1/2)^(n+1)` under the `n`-fold product of `cpLaw δ j ⊗ θ`, for every
  probability law `θ` of the internal data.

Reuse with provenance (lane B, staged):
`KineticRiesz.Impl.ManyBalls.allowed_pos_cond_tendsto_one_ge`
(ManyAllowedPosGe), `eventually_sepQ_sepB_le` (ManyAllowedPos), `Deletion.pow_le_sep`,
`Deletion.densLaw_prod_near_le`, `Deletion.volume_closedBall_pos_eq`, `Deletion.eventually_of_succ`;
applied to the restricted, renormalised centre density with sup bound `M / ∫_{B(ρC/2)} rC`
(the `IsFailData` constant), as recorded in G's FAILURE_SPLIT (iii) note.

Proof-internal helpers for th:failure; no frozen statement. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.Deletion
open scoped ENNReal

variable {d : ℕ}

/-- Radial density `q ‖·‖` restricted to `closedBall 0 r` and renormalised. -/
@[expose] def restrDens (q : ℝ → ℝ) (r : ℝ) : Pos d → ℝ :=
  (Metric.closedBall (0 : Pos d) r).indicator fun x =>
    q ‖x‖ / ∫ y in Metric.closedBall (0 : Pos d) r, q ‖y‖

theorem cond_prod_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] {A : Set α} {B : Set β} (hA : μ A ≠ ∞)
    (hB : ν B ≠ ∞) : (μ.prod ν)[|A ×ˢ B] = μ[|A].prod ν[|B] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod,
    ← Measure.prod_restrict, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ENNReal.mul_inv (Or.inr hB) (Or.inl hA)]

theorem integral_ball_pos (q : ℝ → ℝ) {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hq : Continuous fun x : Pos d => q ‖x‖) (hq0 : ∀ x : Pos d, 0 ≤ q ‖x‖)
    (hpos : ∀ x : Pos d, ‖x‖ < ρ → 0 < q ‖x‖) :
    0 < ∫ x in Metric.closedBall (0 : Pos d) r, q ‖x‖ := by
  have h := ballMass_pos q hr hrρ hq hpos
  rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal
      (hq.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (ae_of_all _ hq0)] at h
  exact ENNReal.ofReal_pos.1 h

theorem densLaw_restrDens (q : ℝ → ℝ) {r : ℝ} (hq : Continuous fun x : Pos d => q ‖x‖)
    (hq0 : ∀ x : Pos d, 0 ≤ q ‖x‖) (hZ : 0 < ∫ x in Metric.closedBall (0 : Pos d) r, q ‖x‖) :
    densLaw (restrDens q r) =
      ((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (q ‖x‖))[|
        Metric.closedBall (0 : Pos d) r] := by
  set Z := ∫ x in Metric.closedBall (0 : Pos d) r, q ‖x‖
  have hBm : MeasurableSet (Metric.closedBall (0 : Pos d) r) :=
    Metric.isClosed_closedBall.measurableSet
  have hI : IntegrableOn (fun x : Pos d => q ‖x‖) (Metric.closedBall (0 : Pos d) r) :=
    hq.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hmass : ((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (q ‖x‖))
      (Metric.closedBall (0 : Pos d) r) = ENNReal.ofReal Z := by
    rw [withDensity_apply _ hBm, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hq0)]
  ext A hA
  rw [densLaw, withDensity_apply _ hA, cond_apply hBm, hmass, withDensity_apply _ (hBm.inter hA)]
  have hind : ∀ x, ENNReal.ofReal (restrDens q r x) =
      (Metric.closedBall (0 : Pos d) r).indicator
        (fun x => ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (q ‖x‖)) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Pos d) r
    · simp only [restrDens, indicator_of_mem hx]
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le), div_eq_inv_mul]
    · simp [restrDens, indicator_of_notMem hx]
  simp_rw [hind]
  rw [lintegral_indicator hBm, Measure.restrict_restrict hBm, lintegral_const_mul _
    hq.measurable.ennreal_ofReal, ENNReal.ofReal_inv_of_pos hZ]

theorem isProbDens_restrDens (q : ℝ → ℝ) {r : ℝ} (hq : Continuous fun x : Pos d => q ‖x‖)
    (hq0 : ∀ x : Pos d, 0 ≤ q ‖x‖) (hZ : 0 < ∫ x in Metric.closedBall (0 : Pos d) r, q ‖x‖) :
    LaneH.IsProbDens (restrDens (d := d) q r) := by
  have hBm : MeasurableSet (Metric.closedBall (0 : Pos d) r) :=
    Metric.isClosed_closedBall.measurableSet
  have hI : IntegrableOn (fun x : Pos d => q ‖x‖ / ∫ y in Metric.closedBall (0 : Pos d) r, q ‖y‖)
      (Metric.closedBall (0 : Pos d) r) :=
    (hq.div_const _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ⟨fun x => ?_, (integrable_indicator_iff hBm).2 hI, ?_⟩
  · unfold restrDens
    by_cases hx : x ∈ Metric.closedBall (0 : Pos d) r
    · rw [indicator_of_mem hx]; exact div_nonneg (hq0 x) hZ.le
    · rw [indicator_of_notMem hx]
  · rw [restrDens, integral_indicator hBm, integral_div, div_self hZ.ne']

theorem restrDens_le (q : ℝ → ℝ) {r : ℝ} {M Z₀ : ℝ} (hM : ∀ x : Pos d, q ‖x‖ ≤ M) (hM0 : 0 ≤ M)
    (hZ₀ : 0 < Z₀) (hZ : Z₀ ≤ ∫ x in Metric.closedBall (0 : Pos d) r, q ‖x‖) (x : Pos d) :
    restrDens q r x ≤ M / Z₀ := by
  unfold restrDens
  by_cases hx : x ∈ Metric.closedBall (0 : Pos d) r
  · rw [indicator_of_mem hx]
    calc q ‖x‖ / _ ≤ M / ∫ x in Metric.closedBall (0 : Pos d) r, q ‖x‖ :=
          div_le_div_of_nonneg_right (hM x) (hZ₀.le.trans hZ)
      _ ≤ M / Z₀ := div_le_div_of_nonneg_left hM0 hZ₀ hZ
  · rw [indicator_of_notMem hx]; exact div_nonneg hM0 hZ₀.le

theorem restrDens_eq_zero (q : ℝ → ℝ) {r ρ : ℝ} (hrρ : r ≤ ρ) (x : Pos d) (hx : ρ < ‖x‖) :
    restrDens q r x = 0 := by
  unfold restrDens
  refine indicator_of_notMem (fun h => ?_) _
  rw [Metric.mem_closedBall, dist_zero_right] at h
  linarith

/-- The radius factor of the restriction level `j`. -/
theorem restr_factor (j : ℕ) : 1 / 2 ≤ 1 - 1 / ((j : ℝ) + 2) ∧ 1 - 1 / ((j : ℝ) + 2) < 1 := by
  have h2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have : 1 / ((j : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have : 0 < 1 / ((j : ℝ) + 2) := by positivity
  constructor <;> linarith

/-- `cpLaw δ j` as the product of the restricted, renormalised densities. -/
theorem cpLaw_eq_densLaw {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    cpLaw δ j = (densLaw (restrDens δ.rC ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC))).prod
      (densLaw (restrDens δ.rP ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP))) := by
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, hC1, hP1, -⟩ := hδ
  obtain ⟨hj1, hj2⟩ := restr_factor j
  have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
    rcases lt_or_ge ‖x‖ ρ with h | h
    · exact (hp x h).le
    · exact (h0 x h).ge
  have hZC := integral_ball_pos (d := d) δ.rC (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC)
    (mul_pos (by linarith) hρC) (by nlinarith)
    hCs.continuous (hnn _ _ hCpos hC0) hCpos
  have hZP := integral_ball_pos (d := d) δ.rP (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP)
    (mul_pos (by linarith) hρP) (by nlinarith)
    hPs.continuous (hnn _ _ hPpos hP0) hPpos
  have hfin : ∀ (f : ℝ → ℝ) (ρ : ℝ), Continuous (fun x : Pos d => f ‖x‖) →
      ((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (f ‖x‖))
        (Metric.closedBall (0 : Pos d) ρ) ≠ ∞ := fun f ρ hf => by
    rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
    exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).lintegral_lt_top.ne
  rw [cpLaw, cond_prod_prod _ _ (hfin _ _ hCs.continuous) (hfin _ _ hPs.continuous),
    densLaw_restrDens _ hCs.continuous (hnn _ _ hCpos hC0) hZC,
    densLaw_restrDens _ hPs.continuous (hnn _ _ hPpos hP0) hZP]

/-- The allowed event only reads the centre/boost coordinates. -/
theorem pi_prod_setOf_fst {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {n : ℕ}
    (μ : Measure X) [SigmaFinite μ] (θ : Measure Θ) [IsProbabilityMeasure θ]
    (P : (Fin n → X) → Prop) :
    Measure.pi (fun _ : Fin n => μ.prod θ) {ω | P fun i => (ω i).1} =
      Measure.pi (fun _ : Fin n => μ) {x | P x} := by
  have hmp := measurePreserving_arrowProdEquivProdArrow X Θ (Fin n) (fun _ => μ) (fun _ => θ)
  have hset : {ω : Fin n → X × Θ | P fun i => (ω i).1} =
      MeasurableEquiv.arrowProdEquivProdArrow X Θ (Fin n) ⁻¹' ({x | P x} ×ˢ univ) := by
    ext ω; simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [hset, hmp.measure_preimage_equiv, Measure.prod_prod, measure_univ, mul_one]

/-- Fiv2d3-2: conditioning on the allowed event costs at most `2^(n+1)`, eventually in `n`. -/
theorem eventually_allowed_ge {s : ℝ} (hs : 0 < s) (hsd : s < d) {δ : FailData d}
    (hδ : IsFailData d s δ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ) [IsProbabilityMeasure θ],
      ENNReal.ofReal ((1 / 2) ^ (n + 1)) ≤
        Measure.pi (fun _ : Fin n => (cpLaw δ j).prod θ)
          {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
            (fun i => (ω i).1.1) (fun i => (ω i).1.2)} := by
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hsd; linarith
    · exact h
  have hm : 1 ≤ grpSize d := by unfold grpSize; split_ifs <;> norm_num
  have hδ' := hδ
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, -, -, -, -, -, -, -, hCC, -, hDH, -⟩ := hδ'
  obtain ⟨M, hM, hdel⟩ := hCC hs
  obtain ⟨hD, -, -⟩ := hDH hs
  obtain ⟨hj1, hj2⟩ := restr_factor j
  have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
    rcases lt_or_ge ‖x‖ ρ with h | h
    · exact (hp x h).le
    · exact (h0 x h).ge
  set rC := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC
  set rP := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP
  set Zh := ∫ x in Metric.closedBall (0 : Pos d) (δ.ρC / 2), δ.rC ‖x‖
  have hZh : 0 < Zh := integral_ball_pos (d := d) δ.rC (r := δ.ρC / 2) (by linarith) (by linarith)
    hCs.continuous (hnn _ _ hCpos hC0) hCpos
  have hZC := integral_ball_pos (d := d) δ.rC (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC)
    (mul_pos (by linarith) hρC) (by nlinarith)
    hCs.continuous (hnn _ _ hCpos hC0) hCpos
  have hZP := integral_ball_pos (d := d) δ.rP (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP)
    (mul_pos (by linarith) hρP) (by nlinarith)
    hPs.continuous (hnn _ _ hPpos hP0) hPpos
  have hZle : Zh ≤ ∫ x in Metric.closedBall (0 : Pos d) rC, δ.rC ‖x‖ :=
    setIntegral_mono_set
      (hCs.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (ae_of_all _ (hnn _ _ hCpos hC0))
      (Eventually.of_forall (Metric.closedBall_subset_closedBall (by nlinarith)))
  have hM0 : 0 ≤ M := (hnn _ _ hCpos hC0 0).trans (hM 0)
  set c := restrDens (d := d) δ.rC rC
  set p := restrDens (d := d) δ.rP rP
  have hc := isProbDens_restrDens δ.rC hCs.continuous (hnn _ _ hCpos hC0) hZC
  have hp := isProbDens_restrDens δ.rP hPs.continuous (hnn _ _ hPpos hP0) hZP
  have hcM : ∀ x, c x ≤ M / Zh := restrDens_le δ.rC hM hM0 hZh hZle
  have hcs : ∀ x, δ.ρC < ‖x‖ → c x = 0 := restrDens_eq_zero δ.rC (r := rC) (by nlinarith)
  have hps : ∀ x, δ.ρP < ‖x‖ → p x = 0 := restrDens_eq_zero δ.rP (r := rP) (by nlinarith)
  have hMb0 : 0 ≤ M / Zh := div_nonneg hM0 hZh.le
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  set μ := (densLaw c).prod (densLaw p)
  have : IsProbabilityMeasure μ := by
    show IsProbabilityMeasure ((densLaw c).prod (densLaw p)); infer_instance
  have hcp : cpLaw δ j = μ := cpLaw_eq_densLaw hδ j
  -- conditional probability of the allowed event tends to one (lane B)
  obtain ⟨-, htend⟩ := ManyBalls.allowed_pos_cond_tendsto_one_ge hd c p hc hp hcM hcs hps hs hD hm
    δ.C₀ hdel δ.R₀ δ.r δ.ρ₄ δ.c₄
  have hhalf : ∀ᶠ n : ℕ in atTop, (2⁻¹ : ℝ≥0∞) ≤
      (Measure.pi (fun _ : Fin n => μ))[|
          {ϖ | ∀ i l, i ≠ l → 8 * sepB δ.D (grpSize d * n) < ‖(ϖ i).1 - (ϖ l).1‖}]
        {ϖ | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ϖ i).1) (fun i => (ϖ i).2)} :=
    (htend.eventually (Ici_mem_nhds (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)))
  -- the separation event has probability at least `2^{-n}`
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ((n : ℕ) : ℝ) * sepQ (M / Zh) d (sepB δ.D (grpSize d * n)) ≤ 1 / 2 :=
    eventually_of_succ (ManyBalls.eventually_sepQ_sepB_le hd hm hMb0 hD)
  filter_upwards [hhalf, hsmall] with n hn hq Θ _ θ _
  set S := {ϖ : Fin n → Pos d × Pos d |
    ∀ i l, i ≠ l → 8 * sepB δ.D (grpSize d * n) < ‖(ϖ i).1 - (ϖ l).1‖}
  set A := {ϖ : Fin n → Pos d × Pos d | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄
    (grpSize d) n (fun i => (ϖ i).1) (fun i => (ϖ i).2)}
  have hB0 : 0 ≤ sepB δ.D (grpSize d * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hqy : ∀ x : Pos d × Pos d, μ {y | ‖y.1 - x.1‖ ≤ 8 * sepB δ.D (grpSize d * n)} ≤
      ENNReal.ofReal (sepQ (M / Zh) d (sepB δ.D (grpSize d * n))) := by
    intro x
    refine (densLaw_prod_near_le c p hp hcM _ x).trans ?_
    rw [volume_closedBall_pos_eq hd x.1 (by positivity), ← ENNReal.ofReal_mul hMb0, sepQ]
  have hSge : (2⁻¹ : ℝ≥0∞) ^ n ≤ Measure.pi (fun _ : Fin n => μ) S := by
    refine le_trans ?_ (pow_le_sep μ measurable_fst _ _ hqy n)
    refine pow_le_pow_left₀ bot_le ?_ n
    have hnq : (n : ℝ≥0∞) * ENNReal.ofReal (sepQ (M / Zh) d (sepB δ.D (grpSize d * n))) ≤ 2⁻¹ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ofReal_half]
      exact ENNReal.ofReal_le_ofReal hq
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := by rw [ENNReal.one_sub_inv_two]
      _ ≤ _ := tsub_le_tsub_left hnq _
  have hSm : MeasurableSet S := measurableSet_sepSet measurable_fst _ _
  have hS0 : Measure.pi (fun _ : Fin n => μ) S ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.pow_pos (by norm_num) n) hSge).ne'
  have hSt : Measure.pi (fun _ : Fin n => μ) S ≠ ∞ := measure_ne_top _ _
  have hSA : (2⁻¹ : ℝ≥0∞) ^ n * 2⁻¹ ≤ Measure.pi (fun _ : Fin n => μ) A := by
    calc (2⁻¹ : ℝ≥0∞) ^ n * 2⁻¹ ≤ Measure.pi (fun _ : Fin n => μ) S *
          (Measure.pi (fun _ : Fin n => μ))[|S] A := mul_le_mul' hSge hn
      _ = Measure.pi (fun _ : Fin n => μ) (S ∩ A) := by
          rw [cond_apply hSm, ← mul_assoc, ENNReal.mul_inv_cancel hS0 hSt, one_mul]
      _ ≤ _ := measure_mono inter_subset_right
  rw [hcp, pi_prod_setOf_fst μ θ
    (fun x => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
      (fun i => (x i).1) (fun i => (x i).2))]
  refine le_trans (le_of_eq ?_) hSA
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, pow_succ]

end KineticRiesz.Impl.LaneG.FailEnt
