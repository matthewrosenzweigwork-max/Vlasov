module

public import KineticRiesz.Impl.LaneG.FailEntDeficitPair
public import KineticRiesz.Impl.LaneG.FailEntCpDeficit
public import KineticRiesz.Impl.LaneG.FailEntAllowedZero
public import KineticRiesz.Impl.LaneG.FailEntLowerPair

/-!
# th:failure (iv), node Fiv3 (part 6): the lower half of I4-J0, CONDITIONAL on I1-log (lane F)

PRD-46 route (accepted by H, Workers/H/REVIEW_PRD46.md), source sec:jointentropy l.6434-6463 at
`s = 0` (pairs, `d ≥ 2`, `N = 2n`): the deficit `entDef` (FailEntDeficit) of `Q°_N` is at most the
deficit of the central law at level `B · N! · 2` (label average `log N!`, endpoint mixture `log 2`,
volume-preserving flow, `S`-transfer); the central law is `n` independent groups `(u_i, z_i)`
conditioned on the allowed event, whose deficit is at most `P(allowed)⁻¹ n (0 + (C₁ - c₁) N)`
(centre/boost deficit `0` at level `b_j`, I1-log internal density `≤ exp(C₁N)` with mean log-density
`≥ c₁N`). Then `KL ≥ log B - Δ - N log‖f°‖∞ ≥ (c₁/4) N²` eventually, using `P(allowed) → 1`
(H's binding condition) and `c := c₁/4` independent of `j`.

* `entDef_failLaw_le` (UNCONDITIONAL): `entDef B Q° ≤ entDef (B · N! · 2) (central law)`;
* `entDef_centralLaw_zero_le` (UNCONDITIONAL, the I1-log density identity for one `N` is an input);
* `eventually_lin_log_le_sq` (UNCONDITIONAL, real asymptotics);
* `klDiv_failLaw_ge_zero_of_I1log` (CONDITIONAL on I1-log, `hI1` = SplitIfaces3 l.75-102 body
  verbatim, and on the a.e. pair-orbit spec of `pairCentral` at `s = 0` for every `N ≥ 1`,
  `hspec`, the text of `internalGrp_le_core`'s premise at `s = 0`). Distinct name; never a provider;
  not counted until sub-chain (i) closes.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat

variable {d : ℕ}

/-- The deficit of `Q°` is at most that of its central law at level `B · N! · 2`. -/
theorem entDef_failLaw_le (δ : FailData d) {s lam : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (j n : ℕ)
    [IsFiniteMeasure (centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X))]
    (hμc : centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X) ≪ volume)
    {B : ℝ} (hB : 0 < B) :
    failLaw δ s j lam n ≪ volume ∧
      entDef volume B (failLaw δ s j lam n) ≤
        entDef volume (B * (Fintype.card (Equiv.Perm (Fin (grpSize d * n))) : ℕ) * (2 : ℕ))
          (centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
            (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
            (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)) := by
  set N := grpSize d * n with hN
  set h := stepH δ.H N with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set μc := centralLaw (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) with hμcdef
  have htm : -h ∈ Icc (-h) h := left_mem_Icc.2 (by linarith)
  have htp : h ∈ Icc (-h) h := right_mem_Icc.2 (by linarith)
  have hcard : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set B₁ : ℝ := B * ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) with hB₁def
  have hB₁ : 0 < B₁ := mul_pos hB hcard
  have hB₂ : 0 < B₁ * ((2 : ℕ) : ℝ) := mul_pos hB₁ (by norm_num)
  obtain ⟨hm1, hm2⟩ := entDef_map_exactFlowAt_le hs hlam hh htm hμc hB₂
  obtain ⟨hp1, hp2⟩ := entDef_map_exactFlowAt_le hs hlam hh htp hμc hB₂
  obtain ⟨hq1, hq2⟩ := entDef_map_phaseMap (srcS d) hp1 hB₂
  have hfm : failMix δ s j lam n = mixLaw (μc.map (exactFlowAt (odeField s lam) (-h) h (-h)))
      ((μc.map (exactFlowAt (odeField s lam) (-h) h h)).map (phaseMap (srcS d))) :=
    failMix_eq_map δ hs hlam j n
  obtain ⟨hx1, hx2⟩ := entDef_mixLaw_le hm1 hq1 hB₁
  rw [← hfm] at hx1 hx2
  have : IsFiniteMeasure (failMix δ s j lam n) := by
    rw [hfm, mixLaw]
    exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 two_ne_zero)
  obtain ⟨hs1, hs2⟩ := entDef_symmLaw_le hx1 hB
  rw [← failLaw_eq_symmLaw_failMix] at hs1 hs2
  refine ⟨hs1, hs2.trans (hx2.trans ?_)⟩
  rw [hq2]
  calc (2 : ℝ≥0∞)⁻¹ * (entDef volume (B₁ * ((2 : ℕ) : ℝ))
          (μc.map (exactFlowAt (odeField s lam) (-h) h (-h))) +
        entDef volume (B₁ * ((2 : ℕ) : ℝ)) (μc.map (exactFlowAt (odeField s lam) (-h) h h)))
      ≤ (2 : ℝ≥0∞)⁻¹ * (entDef volume (B₁ * ((2 : ℕ) : ℝ)) μc +
          entDef volume (B₁ * ((2 : ℕ) : ℝ)) μc) := by gcongr
    _ = entDef volume (B₁ * ((2 : ℕ) : ℝ)) μc := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The deficit of the `s = 0` pair central law: the centre/boost part vanishes at level `b`, the
internal part is at most `L - ℓ₀` for an internal density `ρ ≤ exp L` with mean log-density `≥ ℓ₀`
(the I1-log density identity for this `N` is an input). UNCONDITIONAL. -/
theorem entDef_centralLaw_zero_le (δ : FailData d) {lam : ℝ} (hd : 2 ≤ d)
    (hδ : IsFailData d 0 δ) (j n : ℕ)
    (hspec : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain 0 k ∧
        k.1 = q.1 ∧ pairNMinus 0 k = q.2.1 ∧ pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit 0 lam (grpSize d * n) k w ∧ w 0 = pairCentral 0 lam (grpSize d * n) q)
    {ρ : Phase d → ℝ≥0∞} (hρ : Measurable ρ)
    (hψ : (pairParamLaw δ.π δ.ϑ δ.g).map (fun q => pairCentral 0 lam (grpSize d * n) q 0) =
      (volume : Measure (Phase d)).withDensity ρ)
    {L ℓ₀ : ℝ} (hρL : ∀ z, ρ z ≤ ENNReal.ofReal (Real.exp L)) (hℓ₀ : 0 < ℓ₀)
    (hint : ℓ₀ ≤ ∫ z, Real.log (ρ z).toReal ∂((volume : Measure (Phase d)).withDensity ρ))
    {b : ℝ} (hb : 0 < b) (hb0 : entDef volume b (cpLaw δ j) = 0)
    (hpos : Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
      {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0) :
    centralLaw (cpLaw δ j) (internalLaw δ 0 lam (grpSize d * n))
        (fun C P => IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
        (fun X => groupOrbitOf 0 (lam / (grpSize d * n : ℕ)) X) ≪ volume ∧
      entDef volume ((b * Real.exp L) ^ n / ((2 : ℝ) ^ (2 * d)) ^ n)
        (centralLaw (cpLaw δ j) (internalLaw δ 0 lam (grpSize d * n))
          (fun C P => IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf 0 (lam / (grpSize d * n : ℕ)) X)) ≤
        (Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
          {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
            (fun i => (ω i).1.1) (fun i => (ω i).1.2)})⁻¹ *
          (n * ENNReal.ofReal (L - ℓ₀)) := by
  have hm := grpSize_two hd
  set N := grpSize d * n with hNdef
  set P := pairParamLaw δ.π δ.ϑ δ.g with hPdef
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : NullSingletonClass (volume : Measure (Pos d)) := inferInstance
  have : NullSingletonClass (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  -- AEMeasurability of the central phase (else its law would be a Dirac)
  have hX0m : AEMeasurable (fun q => pairCentral 0 lam N q 0) P := by
    by_contra hne
    by_cases hP : P = 0
    · exact hne (hP ▸ aemeasurable_zero_measure)
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hne hP] at hψ
      have h1 := congrArg (fun μ : Measure (Phase d) => μ {Classical.ofNonempty}) hψ
      rw [Measure.dirac_apply_of_mem (mem_singleton _),
        withDensity_absolutelyContinuous _ _ (measure_singleton _)] at h1
      exact one_ne_zero h1
  have hanti : ∀ᵐ q ∂P, pairCentral 0 lam N q 1 = -pairCentral 0 lam N q 0 := by
    filter_upwards [hspec] with q hq
    obtain ⟨k, -, -, -, -, -, w, hw, hw0⟩ := hq
    obtain ⟨a1, a2⟩ := pair_antisymm hw 0
    rw [hw0] at a1 a2
    exact Prod.ext a1 a2
  have hpcm : AEMeasurable (pairCentral 0 lam N) P := by
    refine AEMeasurable.congr (f := fun q => ![pairCentral 0 lam N q 0, -pairCentral 0 lam N q 0])
      (AEMeasurable.of_eval fun i => ?_) ?_
    · fin_cases i
      · exact hX0m
      · exact hX0m.neg
    · filter_upwards [hanti] with q hq
      funext i
      fin_cases i <;> simp [hq]
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral 0 lam N q)) P :=
    (measurable_castCfg _).comp_aemeasurable hpcm
  have hint' : internalLaw δ 0 lam N = P.map fun q => castCfg hm.symm (pairCentral 0 lam N q) := by
    simp only [internalLaw, hd, dite_true, hPdef]
  have : IsProbabilityMeasure (internalLaw δ 0 lam N) := isProbabilityMeasure_internalLaw_pair hd hδ N
  have : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  have hθz : (internalLaw δ 0 lam N).map (fun X => castCfg hm X 0) =
      (volume : Measure (Phase d)).withDensity ρ := by
    have hgm : Measurable (fun X : Config d (grpSize d) => castCfg hm X 0) :=
      (measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm)
    rw [hint', AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hφm, ← hψ]
    congr 1
  have hanti' : ∀ᵐ X ∂(internalLaw δ 0 lam N), castCfg hm X 1 = -castCfg hm X 0 := by
    rw [hint']
    refine (ae_map_iff hφm (measurableSet_eq_fun (f := fun X : Config d (grpSize d) => castCfg hm X 1)
      (g := fun X : Config d (grpSize d) => -castCfg hm X 0)
      ((measurable_pi_apply (1 : Fin 2)).comp (measurable_castCfg hm))
      ((measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm)).neg)).2 ?_
    filter_upwards [hanti] with q hq
    simpa [castCfg_castCfg] using hq
  obtain ⟨Kc, -, hKc⟩ := exists_cpLaw_le hδ j
  have hcp : cpLaw δ j ≪ volume := Measure.AbsolutelyContinuous.mk fun A hA h0 =>
    le_antisymm ((hKc A hA).trans (by rw [measure_mono_null inter_subset_left h0, mul_zero])) bot_le
  have hA := measurableSet_allowed_zero (d := d) δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
  obtain ⟨hac, hle⟩ := entDef_centralLaw_pair_le hm (cpLaw δ j) hcp (internalLaw δ 0 lam N)
    (by rw [hθz]; exact withDensity_absolutelyContinuous _ _) hanti'
    (fun C P => IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P) hA
    (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) (fun X => groupOrbitOf_zero _ _ X) hpos hb
    (Real.exp_pos L)
  refine ⟨hac, hle.trans ?_⟩
  gcongr
  rw [hb0, zero_add, hθz]
  have : IsProbabilityMeasure ((volume : Measure (Phase d)).withDensity ρ) := by
    rw [← hθz]
    exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm)).aemeasurable).2 inferInstance
  exact entDef_withDensity_le_of_integral volume hρ hρL hℓ₀ hint

/-- `A N + N log N + 1 ≤ c N²` eventually. -/
theorem eventually_lin_log_le_sq {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A * N + N * Real.log N + 1 ≤ c * (N : ℝ) ^ 2 := by
  have hc3 : 0 < c / 3 := by positivity
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c / 3 * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound hc3, eventually_ge_atTop 1] with x hx hx1
    simp only [Real.norm_eq_abs, id] at hx
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    eventually_ge_atTop ⌈3 * |A| / c⌉₊, eventually_ge_atTop ⌈3 / c⌉₊, eventually_ge_atTop 1]
    with N hN1 hN2 hN3 hN4
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN4
  have hA : 3 * |A| / c ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
  have hB : 3 / c ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN3)
  have hA' : |A| ≤ c / 3 * N := by
    rw [div_le_iff₀ hc] at hA; linarith
  have hB' : 1 ≤ c / 3 * N := by
    rw [div_le_iff₀ hc] at hB; linarith
  have e1 : A * N ≤ c / 3 * N * N :=
    (mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hA' (by linarith))
  have e2 : (N : ℝ) * Real.log N ≤ N * (c / 3 * N) := mul_le_mul_of_nonneg_left hN1 (by linarith)
  have e3 : (1 : ℝ) ≤ c / 3 * N * N := by nlinarith
  nlinarith

/-- The final real inequality of the `s = 0` lower bound (`x = n`, `y = N = 2n`). -/
theorem zero_lower_arith {c₁ D p x y Lb LM Lf : ℝ} (dd : ℝ) (hc₁ : 0 < c₁)
    (hy : y = 2 * x) (hx : 0 ≤ x) (hpD : p⁻¹ * D ≤ D + c₁ / 4) (hdd : 0 ≤ dd)
    (hLf : Lf ≤ y * Real.log y)
    (hrate : (|Lb| + 2 * dd + |LM|) * y + y * Real.log y + 1 ≤ c₁ / 8 * y ^ 2) :
    c₁ / 4 * y ^ 2 ≤ x * (Lb + (D + c₁) * y) - x * (2 * dd * Real.log 2) - (Lf + Real.log 2) -
      p⁻¹ * (x * (D * y)) - y * LM := by
  have hy0 : 0 ≤ y := by linarith
  have hxy : x ≤ y := by linarith
  have h1 : p⁻¹ * (x * (D * y)) ≤ (D + c₁ / 4) * (x * y) := by
    have := mul_le_mul_of_nonneg_right hpD (mul_nonneg hx hy0)
    calc p⁻¹ * (x * (D * y)) = p⁻¹ * D * (x * y) := by ring
      _ ≤ _ := this
  have h2 : -(y * |Lb|) ≤ x * Lb := by
    have a := neg_abs_le Lb
    have b := mul_le_mul_of_nonneg_left (abs_nonneg Lb) hx
    nlinarith [mul_le_mul_of_nonneg_right hxy (abs_nonneg Lb), mul_le_mul_of_nonneg_left a hx]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : x * (2 * dd * Real.log 2) ≤ y * (2 * dd) := by
    have : 2 * dd * Real.log 2 ≤ 2 * dd := by nlinarith
    calc x * (2 * dd * Real.log 2) ≤ x * (2 * dd) := mul_le_mul_of_nonneg_left this hx
      _ ≤ y * (2 * dd) := mul_le_mul_of_nonneg_right hxy (by positivity)
  have h4 : y * LM ≤ y * |LM| := mul_le_mul_of_nonneg_left (le_abs_self _) hy0
  have hxy2 : x * y = y ^ 2 / 2 := by rw [hy]; ring
  nlinarith

/-- Fiv3 lower half (CONDITIONAL on I1-log and on the `s = 0` a.e. pair-orbit spec; never a
provider, not counted): `H(Q°_N | (f°)^{⊗N}) ≥ c N²` for every restriction level `j`, eventually in
`n`, with `c = c₁/4` fixed by I1-log before `j` (independent of `j`). -/
theorem klDiv_failLaw_ge_zero_of_I1log (δ : FailData d) {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (hδ : IsFailData d 0 δ)
    (hI1 :
  2 ≤ d →
  ∀ (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) (ε : ℝ) (Kp Ku : Set ℝ),
    Measurable π → Measurable ϑ → (∀ x, 0 ≤ π x) → (∀ x, 0 ≤ ϑ x) →
    (∫ x, π x = 1) → (∫ x, ϑ x = 1) → IsCompact Kp → Kp ⊆ Ioi 0 → IsCompact Ku →
    (∀ x, π x ≠ 0 → x ∈ Kp) → (∀ x, ϑ x ≠ 0 → x ∈ Ku) → (∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) →
    Measurable g → (∀ x, 0 ≤ g x) → (∃ M, ∀ x, g x ≤ M) →
    (∫ x, g x ∂((volume : Measure (Pos d)).toSphere)) = 1 → 0 < ε → 2 * ε < 1 →
    (∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 → |inner ℝ a (srcS d b)| ≤ 2 * ε) →
    ∀ lam : ℝ, 0 < lam →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2,
        (∀ᵐ q ∂(((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))),
          ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧ pairNMinus 0 k = q.2.1 ∧
            pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = Ψ q) →
        ∃ ρ : Phase d → ℝ≥0∞, Measurable ρ ∧
          (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))).map
            (fun q => Ψ q 0) = (volume : Measure (Phase d)).withDensity ρ ∧
          (∀ z, ρ z ≤ ENNReal.ofReal (Real.exp (C * N))) ∧
          c * N ≤ ∫ z, Real.log (ρ z).toReal ∂((volume : Measure (Phase d)).withDensity ρ))
    (hspec : ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧
        pairNMinus 0 k = q.2.1 ∧ pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = pairCentral 0 lam N q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c * ((grpSize d * n : ℕ) : ℝ) ^ 2) ≤
        klDiv (failLaw δ 0 j lam n) (prodLaw (failF δ 0) (grpSize d * n)) := by
  -- the I1-log constants `c₁, C₁` (premises from `IsFailData`; independent of `j`)
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ'
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, hϑs, hϑ0, hϑ1, hϑc, ε₀, hcapd⟩ := hpair hd
  obtain ⟨-, hε₀, hε₂, hgs, hg0, hgU, hg1, -, hcap⟩ := hcapd
  set e := EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)
  have hgc : HasCompactSupport δ.g :=
    HasCompactSupport.intro (isCompact_closedBall e ε₀) fun x hx => by
      by_contra hne
      exact hx (Metric.ball_subset_closedBall (hgU x hne))
  obtain ⟨Cπ, hCπ⟩ := hπs.continuous.bounded_above_of_compact_support hπc
  obtain ⟨Cϑ, hCϑ⟩ := hϑs.continuous.bounded_above_of_compact_support hϑc
  obtain ⟨Cg, hCg⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  obtain ⟨c₁, C₁, hc₁, -, hev⟩ := hI1 hd δ.π δ.ϑ δ.g ε₀ (tsupport δ.π)
    (tsupport δ.ϑ) hπs.continuous.measurable hϑs.continuous.measurable hπ0 hϑ0 hπ1 hϑ1 hπc hπI hϑc
    (fun x hx => subset_tsupport _ hx) (fun x hx => subset_tsupport _ hx)
    ⟨max Cπ Cϑ, fun x => ⟨(le_abs_self _).trans ((hCπ x).trans (le_max_left _ _)),
      (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))⟩⟩
    hgs.continuous.measurable hg0 ⟨Cg, fun x => (le_abs_self _).trans (hCg x)⟩ hg1 hε₀ hε₂
    (fun a b ha hb hga hgb => hcap a b ha hb (hgU a hga) (hgU b hgb)) lam hlam
  refine ⟨c₁ / 4, by positivity, fun j => ?_⟩
  set C' : ℝ := max C₁ c₁ with hC'def
  set D : ℝ := C' - c₁ with hDdef
  have hD : 0 ≤ D := sub_nonneg.2 (le_max_right _ _)
  set η : ℝ := min (1 / 2) (c₁ / (8 * (D + 1))) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη8 : η * (8 * (D + 1)) ≤ c₁ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  -- the centre/boost level `b`, the bound of `f°`
  obtain ⟨b, hb, hb0⟩ := entDef_cpLaw_zero hδ j
  obtain ⟨hf, hfc, -⟩ := failF_pair_isProbDensity (s := 0) hd hδ
  obtain ⟨Mf, hMf⟩ := exists_failF_le (s := 0) hd hδ
  have hMf0 : 0 < Mf := by
    by_contra hM; push Not at hM
    have h0 : ∀ z, failF δ 0 z = 0 := fun z => le_antisymm ((hMf z).trans hM) (hf.1 z)
    have := hf.2.2; simp only [h0, integral_zero] at this; exact zero_ne_one this
  have := isProbabilityMeasure_cpLaw hδ j
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have hNt : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by rw [grpSize_two hd]; norm_num)
  have hpt := (allowed_zero_tendsto hd hδ j).eventually_const_lt
    (show ENNReal.ofReal (1 - η) < 1 by rw [ENNReal.ofReal_lt_one]; linarith)
  filter_upwards [hNt.eventually hev, hpt,
    hNt.eventually (eventually_lin_log_le_sq (show 0 < c₁ / 8 by positivity)
      (|Real.log b| + 2 * (d : ℝ) + |Real.log Mf|)), eventually_ge_atTop 1]
    with n hρn hpn hrn hn1
  set N := grpSize d * n with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by rw [grpSize_two hd]; norm_num)
    (by omega))
  have hNr : (N : ℝ) = 2 * n := by rw [hNdef, grpSize_two hd]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨ρ, hρm, hψ, hρle, hint⟩ := hρn (pairCentral 0 lam N) (hspec N hN1)
  set L : ℝ := C' * N with hLdef
  set ℓ₀ : ℝ := c₁ * N with hℓ₀def
  have hℓ₀ : 0 < ℓ₀ := mul_pos hc₁ hN0
  have hρL : ∀ z, ρ z ≤ ENNReal.ofReal (Real.exp L) := fun z => (hρle z).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le)))
  -- `P(allowed)`
  have := isProbabilityMeasure_internalLaw_pair (lam := lam) hd hδ N
  have hPeq := allowed_zero_prod_eq δ j n (internalLaw δ 0 lam N)
  set Pa := Measure.pi (fun _ : Fin n => cpLaw δ j)
    {x | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
      (fun i => (x i).1) (fun i => (x i).2)} with hPadef
  have hPaT : Pa ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  set p := Pa.toReal with hpdef
  have hp1 : 1 - η < p := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hPaT).1 hpn
  have hp0 : 0 < p := by linarith
  have hPa0 : Pa ≠ 0 := fun h0 => by
    rw [hpdef, h0, ENNReal.toReal_zero] at hp1; linarith
  have hpos : Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam N))
      {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0 := by rw [hPeq]; exact hPa0
  obtain ⟨hac, hcent⟩ := entDef_centralLaw_zero_le δ hd hδ j n (hspec N hN1) hρm hψ hρL hℓ₀ hint
    hb hb0 hpos
  have := isProbabilityMeasure_centralLaw (cpLaw δ j) (internalLaw δ 0 lam N)
    (fun C P => IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) hpos
  have := isProbabilityMeasure_failLaw δ 0 j lam n hpos
  -- the level `B` with `B · N! · 2 = (b e^L)ⁿ / (2^{2d})ⁿ`
  set Bc : ℝ := (b * Real.exp L) ^ n / ((2 : ℝ) ^ (2 * d)) ^ n with hBcdef
  have hBc : 0 < Bc := by positivity
  set k : ℝ := ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) with hkdef
  have hk : k = ((N ! : ℕ) : ℝ) := by simp [hkdef, Fintype.card_perm]
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast N.factorial_pos
  set B : ℝ := Bc / (k * ((2 : ℕ) : ℝ)) with hBdef
  have hB : 0 < B := div_pos hBc (mul_pos hk0 (by norm_num))
  have hBk : B * k * ((2 : ℕ) : ℝ) = Bc := by
    rw [hBdef, mul_assoc, div_mul_cancel₀ _ (mul_pos hk0 (by norm_num)).ne']
  obtain ⟨hQac, hQ⟩ := entDef_failLaw_le δ (Or.inr ⟨rfl, hd⟩) hlam j n hac hB
  rw [hBk] at hQ
  have hLℓ : L - ℓ₀ = D * N := by rw [hLdef, hℓ₀def, hDdef]; ring
  set Δ : ℝ := p⁻¹ * (n * (L - ℓ₀)) with hΔdef
  have hΔ : 0 ≤ Δ := by rw [hΔdef, hLℓ]; positivity
  have hdef : entDef volume B (failLaw δ 0 j lam n) ≤ ENNReal.ofReal Δ := by
    refine hQ.trans (hcent.trans (le_of_eq ?_))
    rw [hPeq, ← ENNReal.ofReal_toReal hPaT, ← hpdef, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hp0.le)]
  -- the reference density
  have hpl := KineticRiesz.Impl.LaneE.Criterion.prodLaw_eq_withDensity hf N
  have hφm : Measurable fun Z : Config d N => ENNReal.ofReal (prodDensity (failF δ 0) Z) := by
    unfold prodDensity
    exact (Finset.measurable_prod _ fun i _ => hfc.measurable.comp (measurable_pi_apply i)).ennreal_ofReal
  have : IsProbabilityMeasure ((volume : Measure (Config d N)).withDensity
      fun Z => ENNReal.ofReal (prodDensity (failF δ 0) Z)) := by
    rw [← hpl]
    have := KineticRiesz.Impl.LaneE.Criterion.hell_densMeas_isProb hf
    unfold prodLaw
    infer_instance
  have hφM : ∀ Z : Config d N, ENNReal.ofReal (prodDensity (failF δ 0) Z) ≤ ENNReal.ofReal (Mf ^ N) :=
    fun Z => ENNReal.ofReal_le_ofReal (by
      have h2 : ∏ i : Fin N, failF δ 0 (Z i) ≤ ∏ _i : Fin N, Mf :=
        Finset.prod_le_prod₀ (fun i _ => hf.1 _) (fun i _ => hMf _)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
      exact h2)
  have hKL := le_klDiv_of_entDef volume hQac hφm (pow_pos hMf0 N) hΔ hφM hdef
  rw [← hpl] at hKL
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hKL
  -- the real inequality
  have hpD : p⁻¹ * D ≤ D + c₁ / 4 := by
    rw [inv_mul_le_iff₀ hp0]
    have h1 : (1 - η) * (D + c₁ / 4) ≤ p * (D + c₁ / 4) :=
      mul_le_mul_of_nonneg_right hp1.le (by positivity)
    nlinarith
  have hlogB : Real.log B = n * (Real.log b + L) - n * (2 * (d : ℝ) * Real.log 2) -
      (Real.log ((N ! : ℕ) : ℝ) + Real.log 2) := by
    have hfac0 : ((N ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    rw [hBdef, hBcdef, Real.log_div hBc.ne' (mul_pos hk0 (by norm_num)).ne',
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, hk,
      Real.log_mul hfac0 (by norm_num)]
    push_cast
    ring
  have hLf : Real.log ((N ! : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast N.factorial_pos) (by exact_mod_cast N.factorial_le_pow)
  rw [hlogB, Real.log_pow, hΔdef, hLℓ, hLdef]
  have := zero_lower_arith (c₁ := c₁) (D := D) (p := p) (x := n) (y := N) (Lb := Real.log b)
    (LM := Real.log Mf) (Lf := Real.log ((N ! : ℕ) : ℝ)) (d : ℝ) hc₁ hNr (Nat.cast_nonneg _)
    hpD (Nat.cast_nonneg _) hLf hrn
  have hC' : C' = D + c₁ := by rw [hDdef]; ring
  rw [hC']
  linarith

end KineticRiesz.Impl.LaneG.FailEnt
