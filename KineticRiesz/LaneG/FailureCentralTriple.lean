module

public import KineticRiesz.LaneG.FailureCentralGen
public import KineticRiesz.LaneG.FailureDataAdm
public import KineticRiesz.LaneG.FailureProb
public import KineticRiesz.LaneG.FailureTripleData

/-!
# th:failure, sub-chain (v), node Fv5c (`d = 1`): support facts of the central law of triples

Source l.6139-6212 and l.6380-6388, triples (`d = 1`, `0 < s < 1`). The central phases of the
triples lie (almost surely) in `meanZeroLift '' tsupport χ`, a compact subset of the `lem_perturb`
neighbourhood `tripleNbhd`, so they are collision-free with internal distances bounded below and
positions and velocities bounded above (in internal units). After the scaling `(λ/N)^{1/s}` of the
positions, the internal positions are `o(B)` (`D < 1/s`), so with `8B`-separated centres the
central configuration is collision-free and its group energy is at most
`N (K₁ + K₂ N^{Ds})`; since `Ds/2 < H`, `h √(2NG)/N → 0`. UNCONDITIONAL.

Provenance: `isMeanZero_meanZeroLift`, `continuous_meanZeroLift` (G, staged `LaneG.FailureTripleData`);
`lem_perturb` (sealed; through `tripleNbhd`); `isProbabilityMeasure_cpLaw`, `isProbabilityMeasure_internalLaw`
(G, staged `LaneG.FailureProb`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
open scoped ENNReal

/-- Central phases in the support of `χ` are collision-free (from the `lem_perturb` neighbourhood). -/
theorem noCollision_meanZeroLift {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) {Y : Config 1 2} (hY : Y ∈ tsupport δ.χ) :
    NoCollision (meanZeroLift Y) := by
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, htri, -, hC₀, hR₀, -, -, hDH, -⟩ := hδ
  obtain ⟨-, -, -, -, hsub, -, -⟩ := htri rfl
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have hU : tripleNbhd 1 s = Classical.choose ((lem_perturb 1 s hs').2 rfl) := by
    unfold tripleNbhd
    split_ifs with h
    · rfl
    · exact absurd ⟨hs', rfl⟩ h
  obtain ⟨-, hall⟩ := Classical.choose_spec ((lem_perturb 1 s hs').2 rfl)
  have hX : meanZeroLift Y ∈ tripleNbhd 1 s := hsub ⟨Y, hY, rfl⟩
  rw [hU] at hX
  obtain ⟨w, hw, hw0⟩ := (hall 1 one_pos δ.D δ.H ⟨hDH, fun h => absurd h hs.ne'⟩ δ.ρC δ.ρP δ.C₀ δ.R₀
    δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀ (fun h => absurd h hs.ne') {meanZeroLift Y} isCompact_singleton
    (singleton_subset_iff.mpr hX) (fun X hX' => by
      rw [mem_singleton_iff.mp hX']
      exact isMeanZero_meanZeroLift Y)).1 1 one_pos (meanZeroLift Y) rfl
  intro a b hab heq
  have h0 := hw.1 0 a b hab
  rw [hw0] at h0
  apply h0
  simp only [Nat.cast_one, div_one, Real.one_rpow, one_smul]
  exact heq

/-- A positive continuous function on a compact set has a positive lower bound. -/
theorem exists_pos_le_of_isCompact {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with h | hne
  · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact absurd hx (notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

/-- Uniform bounds for the central phases on the support of `χ`. -/
theorem triple_bounds {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) :
    ∃ m₀ > 0, ∃ M ≥ 0, ∀ Y ∈ tsupport δ.χ,
      (∀ a, ‖(meanZeroLift Y a).1‖ ≤ M ∧ ‖(meanZeroLift Y a).2‖ ≤ M) ∧
      ∀ a b, a ≠ b → m₀ ≤ ‖(meanZeroLift Y a).1 - (meanZeroLift Y b).1‖ := by
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ'
  obtain ⟨-, -, -, hχc, -, -, -⟩ := htri rfl
  have hK : IsCompact (tsupport δ.χ) := hχc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_meanZeroLift.continuousOn
  have hpair : ∀ a b : Fin 3, ∃ m > 0, ∀ Y ∈ tsupport δ.χ, a ≠ b →
      m ≤ ‖(meanZeroLift Y a).1 - (meanZeroLift Y b).1‖ := by
    intro a b
    by_cases hab : a = b
    · exact ⟨1, one_pos, fun _ _ h => absurd hab h⟩
    · obtain ⟨m, hm, hmle⟩ := exists_pos_le_of_isCompact hK
        (f := fun Y => ‖(meanZeroLift Y a).1 - (meanZeroLift Y b).1‖)
        (by
          have := continuous_meanZeroLift (d := 1)
          fun_prop)
        (fun Y hY => norm_pos_iff.mpr (sub_ne_zero.mpr
          (noCollision_meanZeroLift hs hs1 hδ hY a b hab)))
      exact ⟨m, hm, fun Y hY _ => hmle Y hY⟩
  choose m hm hmle using hpair
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 3 × Fin 3 => m p.1 p.2), ?_,
    max M 0, le_max_right _ _, fun Y hY => ⟨fun a => ⟨?_, ?_⟩, fun a b hab => ?_⟩⟩
  · exact (Finset.lt_inf'_iff _).mpr fun p _ => hm p.1 p.2
  · exact ((norm_fst_le _).trans (norm_le_pi_norm (meanZeroLift Y) a)).trans
      ((hM Y hY).trans (le_max_left _ _))
  · exact ((norm_snd_le _).trans (norm_le_pi_norm (meanZeroLift Y) a)).trans
      ((hM Y hY).trans (le_max_left _ _))
  · exact (Finset.inf'_le _ (Finset.mem_univ (a, b))).trans (hmle a b Y hY hab)

/-- Measurability of the group energy (`s > 0`). -/
theorem measurable_groupEnergy {d m : ℕ} {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Measurable (groupEnergy (d := d) (m := m) s c) := by
  have h : ∀ x : Pos d, KineticRiesz.rieszPotential s x = ‖x‖ ^ (-s) / s := fun x => by
    simp [KineticRiesz.rieszPotential, hs.ne']
  unfold groupEnergy
  simp only [h]
  fun_prop

/-- The internal law of triples (`d = 1`) as a push-forward of the density `χ`. -/
theorem internalLaw_one (δ : FailData 1) (s lam : ℝ) (N : ℕ) :
    internalLaw δ s lam N =
      ((volume : Measure (Config 1 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y)).map
        (fun Y => castCfg (by simp [grpSize])
          (fun a => (((lam / N) ^ (1 / s)) • (meanZeroLift Y a).1, (meanZeroLift Y a).2) : Config 1 3)) := by
  unfold internalLaw
  split_ifs with h
  · exact absurd h (by norm_num)
  · rfl

/-- The almost-sure set of the internal law of triples (scale `κ`). -/
@[expose] def tripleSet (κ m₀ M : ℝ) : Set (Config 1 (grpSize 1)) :=
  {X | (∀ a, ‖(X a).1‖ ≤ κ * M ∧ ‖(X a).2‖ ≤ M) ∧ ∀ a b, a ≠ b → κ * m₀ ≤ ‖(X a).1 - (X b).1‖}

theorem measurableSet_tripleSet (κ m₀ M : ℝ) : MeasurableSet (tripleSet κ m₀ M) := by
  have e : tripleSet κ m₀ M =
      (⋂ a, ({X : Config 1 (grpSize 1) | ‖(X a).1‖ ≤ κ * M} ∩ {X | ‖(X a).2‖ ≤ M})) ∩
        ⋂ a, ⋂ b, {X | a ≠ b → κ * m₀ ≤ ‖(X a).1 - (X b).1‖} := by
    ext X
    simp [tripleSet, forall_and]
  rw [e]
  refine (MeasurableSet.iInter fun a => (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_)
  by_cases hab : a = b
  · simp [hab]
  · simpa [hab] using measurableSet_le measurable_const (by fun_prop)

/-- Almost surely the internal phase of a triple lies in `tripleSet` at scale `(λ/N)^{1/s}`. -/
theorem ae_internalLaw_one {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ) {m₀ M : ℝ}
    (hb : ∀ Y ∈ tsupport δ.χ,
      (∀ a, ‖(meanZeroLift Y a).1‖ ≤ M ∧ ‖(meanZeroLift Y a).2‖ ≤ M) ∧
      ∀ a b, a ≠ b → m₀ ≤ ‖(meanZeroLift Y a).1 - (meanZeroLift Y b).1‖)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∀ᵐ X ∂(internalLaw δ s lam N), X ∈ tripleSet ((lam / N) ^ (1 / s)) m₀ M := by
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ'
  obtain ⟨hχs, -, -, -, -, -, -⟩ := htri rfl
  have hκ : 0 ≤ (lam / N) ^ (1 / s) := Real.rpow_nonneg (div_nonneg hlam.le (Nat.cast_nonneg _)) _
  have hψ : Continuous (fun Y : Config 1 2 => castCfg (d := 1) (by simp [grpSize] : 3 = grpSize 1)
      (fun a => (((lam / N) ^ (1 / s)) • (meanZeroLift Y a).1, (meanZeroLift Y a).2) : Config 1 3)) := by
    unfold castCfg
    have := continuous_meanZeroLift (d := 1)
    fun_prop
  rw [internalLaw_one, ae_map_iff (p := fun X => X ∈ tripleSet ((lam / N) ^ (1 / s)) m₀ M)
      hψ.measurable.aemeasurable (measurableSet_tripleSet _ _ _),
    ae_withDensity_iff hχs.continuous.measurable.ennreal_ofReal]
  refine ae_of_all _ fun Y hY => ?_
  have hYs : Y ∈ tsupport δ.χ := by
    apply subset_tsupport
    intro h0
    exact hY (by rw [h0, ENNReal.ofReal_zero])
  obtain ⟨hMb, hmb⟩ := hb Y hYs
  refine ⟨fun a => ⟨?_, ?_⟩, fun a b hab => ?_⟩
  · simp only [castCfg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hMb _).1 hκ
  · simp only [castCfg]
    exact (hMb _).2
  · simp only [castCfg]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left (hmb _ _ fun h => hab ?_) hκ
    exact Fin.cast_injective _ h

/-- The measurable weakening of the allowed predicate used for the central law: separation of the
centres and the boost bound. -/
theorem measurableSet_sepQ {d m n : ℕ} (B ρP : ℝ) :
    MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d m |
      (∀ i l, i ≠ l → 8 * B < ‖(ω i).1.1 - (ω l).1.1‖) ∧ ∀ i, ‖(ω i).1.2‖ ≤ ρP} := by
  have e : {ω : Fin n → (Pos d × Pos d) × Config d m |
      (∀ i l, i ≠ l → 8 * B < ‖(ω i).1.1 - (ω l).1.1‖) ∧ ∀ i, ‖(ω i).1.2‖ ≤ ρP} =
      (⋂ i, ⋂ l, {ω | i ≠ l → 8 * B < ‖(ω i).1.1 - (ω l).1.1‖}) ∩ ⋂ i, {ω | ‖(ω i).1.2‖ ≤ ρP} := by
    ext ω
    simp
  rw [e]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun l => ?_).inter
    (MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const)
  by_cases hil : i = l
  · simp [hil]
  · simpa [hil] using measurableSet_lt measurable_const (by fun_prop)

/-- The number of particles tends to infinity. -/
theorem tendsto_grpN (d : ℕ) :
    Tendsto (fun n : ℕ => ((grpSize d * n : ℕ) : ℝ)) atTop atTop := by
  have hm : 0 < grpSize d := by unfold grpSize; split_ifs <;> norm_num
  exact tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id)

/-- Eventually the scaled internal positions are at most `2B`: `(λ/N)^{1/s} M ≤ 2 N^{-D}` when
`D < 1/s`. -/
theorem eventually_scale_le {s D lam M : ℝ} (hD : D < 1 / s) (hlam : 0 < lam) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (lam / ((grpSize d * n : ℕ) : ℝ)) ^ (1 / s) * M ≤
      2 * sepB D (grpSize d * n) := by
  have ht := (tendsto_rpow_atTop (show 0 < 1 / s - D by linarith)).comp (tendsto_grpN d)
  filter_upwards [ht.eventually_ge_atTop (lam ^ (1 / s) * M / 2), (tendsto_grpN d).eventually_gt_atTop 0]
    with n hn hpos
  simp only [Function.comp] at hn
  set N : ℝ := ((grpSize d * n : ℕ) : ℝ)
  unfold sepB
  have hNs : 0 < N ^ (-(1 / s)) := Real.rpow_pos_of_pos hpos _
  have e1 : (lam / N) ^ (1 / s) = lam ^ (1 / s) * N ^ (-(1 / s)) := by
    rw [Real.div_rpow hlam.le hpos.le, Real.rpow_neg hpos.le, div_eq_mul_inv]
  have e2 : N ^ (1 / s - D) * N ^ (-(1 / s)) = N ^ (-D) := by
    rw [← Real.rpow_add hpos]
    ring_nf
  rw [e1]
  have := mul_le_mul_of_nonneg_right hn hNs.le
  rw [e2] at this
  linarith

/-- The rate for the triple energy bound. -/
theorem tendsto_triple_rate {s D H a b : ℝ} (hs : 0 < s) (hs1 : s < 1) (hD : 0 < D) (hDH : D < H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (lam : ℝ) (m : ℝ) (E₀ V : ℝ)
    (hab : a = V ^ 2 + m * E₀) (hbb : b = lam * 4 ^ (-s) / s) :
    Tendsto (fun n : ℕ => stepH H (grpSize 1 * n) *
      (Real.sqrt (2 * ((grpSize 1 * n : ℕ) : ℝ) *
        (((grpSize 1 * n : ℕ) : ℝ) * (V ^ 2 / 2 + (m * E₀ + lam / ((grpSize 1 * n : ℕ) : ℝ) *
          ((grpSize 1 * n : ℕ) : ℝ) * ((4 * sepB D (grpSize 1 * n)) ^ (-s) / s)) / 2))) /
        ((grpSize 1 * n : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hH : 0 < H := by linarith
  have hDs : D * s / 2 < H := by nlinarith
  refine ((tendsto_rate hH hDs ha hb).comp (tendsto_grpN 1)).congr' ?_
  filter_upwards [(tendsto_grpN 1).eventually_gt_atTop 0] with n hpos
  set N : ℝ := ((grpSize 1 * n : ℕ) : ℝ)
  simp only [Function.comp]
  unfold stepH sepB
  have h4 : (4 * N ^ (-D)) ^ (-s) = 4 ^ (-s) * N ^ (D * s) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
    ring_nf
  have hX : 2 * N * (N * (V ^ 2 / 2 + (m * E₀ + lam / N * N * ((4 * N ^ (-D)) ^ (-s) / s)) / 2)) =
      N ^ 2 * (a + b * N ^ (D * s)) := by
    rw [h4, hab, hbb]
    field_simp
    ring
  rw [hX, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hpos.le, mul_div_cancel_left₀ _ hpos.ne']

/-- **Fv5c, `d = 1` (triples), UNCONDITIONAL.** For the admissible bundle of `d = 1`, `0 < s < 1`,
coupling `λ > 0` and restriction level `j`: there are energy levels `G n` with
`h √(2 N G_n)/N → 0` such that, eventually in `n`, the central law of `failLaw` is supported on
collision-free configurations of group energy at most `G n`. -/
theorem central_support_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    ∃ G : ℕ → ℝ,
      Tendsto (fun n : ℕ => stepH δ.H (grpSize 1 * n) *
        (Real.sqrt (2 * ((grpSize 1 * n : ℕ) : ℝ) * G n) / ((grpSize 1 * n : ℕ) : ℝ))) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize 1 * n))
          (fun C P => IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize 1 * n : ℕ)) X)),
        NoCollision Z ∧ groupEnergy s (lam / ((grpSize 1 * n : ℕ) : ℝ)) Z ≤ G n := by
  obtain ⟨m₀, hm₀, M, hM, hb⟩ := triple_bounds hs hs1 hδ
  have hδ' := hδ
  obtain ⟨-, hρP, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDH, -⟩ := hδ'
  obtain ⟨hD1, hDH, hH1⟩ := hDH hs
  have hD : 0 < δ.D := by
    have : (0 : ℝ) < 1 / ((1 : ℕ) : ℝ) := by norm_num
    linarith
  have hDs : δ.D < 1 / s := lt_trans hDH hH1
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  set E₀ : ℝ := m₀ ^ (-s) / s with hE₀
  have hE₀0 : 0 ≤ E₀ := div_nonneg (Real.rpow_nonneg hm₀.le _) hs.le
  set V : ℝ := δ.ρP + M with hV
  set mm : ℝ := ((grpSize 1 : ℕ) : ℝ)
  refine ⟨fun n => ((grpSize 1 * n : ℕ) : ℝ) * (V ^ 2 / 2 + (mm * E₀ +
      lam / ((grpSize 1 * n : ℕ) : ℝ) * ((grpSize 1 * n : ℕ) : ℝ) *
        ((4 * sepB δ.D (grpSize 1 * n)) ^ (-s) / s)) / 2), ?_, ?_⟩
  · exact tendsto_triple_rate hs hs1 hD hDH (by positivity) (by positivity) lam mm E₀ V rfl rfl
  filter_upwards [eventually_scale_le hDs hlam (M := M) 1,
    (tendsto_grpN 1).eventually_gt_atTop 0] with n hscale hpos
  set N : ℝ := ((grpSize 1 * n : ℕ) : ℝ)
  set c : ℝ := lam / N with hc_def
  have hc : 0 < c := div_pos hlam hpos
  set κ : ℝ := c ^ (1 / s) with hκ_def
  have hκ : 0 < κ := Real.rpow_pos_of_pos hc _
  have hB : 0 < sepB δ.D (grpSize 1 * n) := by unfold sepB; exact Real.rpow_pos_of_pos hpos _
  have := isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw hs' hδ lam (grpSize 1 * n)
  -- the scaled internal pair energy
  have hcE : c * (κ * m₀) ^ (-s) = m₀ ^ (-s) := by
    rw [Real.mul_rpow hκ.le hm₀.le, hκ_def, ← Real.rpow_mul hc.le,
      show 1 / s * -s = -1 by field_simp, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hc.ne',
      one_mul]
  refine ae_centralLaw_of (cpLaw δ j) (internalLaw δ s lam (grpSize 1 * n))
    (fun C P => IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n C P)
    (fun C P => (∀ i l, i ≠ l → 8 * sepB δ.D (grpSize 1 * n) < ‖C i - C l‖) ∧ ∀ i, ‖P i‖ ≤ δ.ρP)
    (measurableSet_sepQ _ _) (fun C P h => ⟨h.2.1, fun i => (h.1 i).2⟩)
    (tripleSet κ m₀ M) (ae_internalLaw_one hδ hb hlam (grpSize 1 * n))
    (fun X => groupOrbitOf s c X) (fun X => groupOrbitOf_apply_zero s c X) _
    ((isOpen_noCollision 1 _).measurableSet.inter
      (measurableSet_le (measurable_groupEnergy hs c) measurable_const)) ?_
  intro C P X ⟨hsep, hP⟩ hX
  refine central_noCollision_energy hs hc hB hE₀0 C P X hsep (fun i a => ?_) (fun i a => ?_)
    (fun i a b hab => ?_) (fun i => groupOrbitOf s c (X i)) (fun i => groupOrbitOf_apply_zero s c (X i))
  · exact ((hX i).1 a).1.trans hscale
  · exact (norm_add_le _ _).trans (add_le_add (hP i) ((hX i).1 a).2)
  · have hd := (hX i).2 a b hab
    have hpos' : 0 < κ * m₀ := mul_pos hκ hm₀
    refine ⟨fun h => ?_, ?_⟩
    · rw [h, sub_self, norm_zero] at hd
      linarith
    · have := rieszPotential_le_of_le hs hpos' hd
      calc c * KineticRiesz.rieszPotential s ((X i a).1 - (X i b).1) ≤ c * ((κ * m₀) ^ (-s) / s) :=
            mul_le_mul_of_nonneg_left this hc.le
        _ = E₀ := by rw [hE₀, ← hcE]; ring

end KineticRiesz.Impl.LaneG.Failure
