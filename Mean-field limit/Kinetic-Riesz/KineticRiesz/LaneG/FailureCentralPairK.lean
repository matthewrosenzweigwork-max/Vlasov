module

public import KineticRiesz.LaneG.FailureTimeI5Pair
public import KineticRiesz.LaneG.TailsPos
public import KineticRiesz.Impl.LaneD.PairCompact

/-!
# th:failure, sub-chain (v), Fv5c/Fv5d pairs (`d ≥ 2`, `0 < s < d`) via I1-K and I1-M (PRD-57, accepted)

The staged conditional helpers `central_support_pair_of_I1pos` / `i5T_failLaw_pair_of_I1pos` used
I1-pos (`hI1`) for two facts: a uniform bound on the scaled central phase, and the a.e.-measurability
of `pairCentral` (in Mathlib a push-forward by a map that is not a.e.-measurable is `0` for the zero
measure and a Dirac measure otherwise, `Measure.map_of_not_aemeasurable_of_ne_zero`, so the internal
law would be meaningless without it). Here the bound comes from D's staged I1-K (`pairCentral_compact`)
with eq:tails at `t = 0` (`pairOrbit_tails_pos`, parts 1 and 3), and the measurability from the
accepted I1-M statement, taken as the premise `hI1M` (text byte-identical to
Workers/G/shared/I1M.lean.txt 4ee5efad, R-M2). CONDITIONAL on `hI1M` (distinct names, R-M1). The
conclusions are byte-copied from the staged conditional helpers (generator Workers/G/tools/mk_pairK.py).

* `pair_K_bounds`: uniform phase bounds at `t = 0` on `K`;
* `ae_internalLaw_pair_core_K`: the internal law is carried by `pairSet` (premise: AEMeasurable `pairCentral`);
* `central_support_pair_of_I1M` (Fv5c pairs) and `i5T_failLaw_pair_of_I1M` (Fv5d pairs).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.PairCompact
open scoped ENNReal

variable {d : ℕ}

/-- eq:tails at `t = 0`, uniformly on a compact `K`: positions `≤ N^{-1/s} R`, velocities `≤ R`. -/
theorem pair_K_bounds {s lam H : ℝ} (hs : 0 < s) (hlam : 0 < lam) (hH : 0 < H) (hHs : H < 1 / s)
    {K : Set (PairParam d)} (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2, IsPairOrbit s lam N k w →
      ‖(w 0 0).1‖ ≤ ((N : ℝ) ^ (1 / s))⁻¹ * R ∧ ‖(w 0 0).2‖ ≤ R := by
  obtain ⟨⟨C₁, h1⟩, -, c₃, C₃, -, h3⟩ := pairOrbit_tails_pos hs hlam hH hHs hK hKdom
  refine ⟨max (max C₁ C₃) 0, le_max_right _ _, ?_⟩
  filter_upwards [h1, h3] with N hN1 hN3
  intro k hk w hw
  have hx0 : 0 ≤ ((N : ℝ) ^ (1 / s))⁻¹ := inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have e : (N : ℝ) ^ (-1 / s) = ((N : ℝ) ^ (1 / s))⁻¹ := by
    rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]
  have hC₃ : C₃ ≤ max (max C₁ C₃) 0 := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁ : C₁ ≤ max (max C₁ C₃) 0 := (le_max_left _ _).trans (le_max_left _ _)
  constructor
  · have := (hN3 k hk w hw 0).2
    rw [abs_zero, add_zero, e] at this
    calc ‖(w 0 0).1‖ ≤ C₃ * ((N : ℝ) ^ (1 / s))⁻¹ := this
      _ ≤ max (max C₁ C₃) 0 * ((N : ℝ) ^ (1 / s))⁻¹ := mul_le_mul_of_nonneg_right hC₃ hx0
      _ = ((N : ℝ) ^ (1 / s))⁻¹ * max (max C₁ C₃) 0 := mul_comm _ _
  · have := hN1 k hk w hw 0 (by rw [abs_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith

/-- Fv5c pairs core via I1-K: the internal law at `N` is carried by `pairSet`. -/
theorem ae_internalLaw_pair_core_K (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hlam : 0 < lam) {K : Set (PairParam d)} (hKdom : ∀ k ∈ K, IsPairParamDomain s k) {N : ℕ}
    (hN : 1 ≤ N) {R : ℝ}
    (hRK : ∀ k ∈ K, ∀ w : ℝ → Config d 2, IsPairOrbit s lam N k w →
      ‖(w 0 0).1‖ ≤ ((N : ℝ) ^ (1 / s))⁻¹ * R ∧ ‖(w 0 0).2‖ ≤ R)
    (hπm : Measurable δ.π) {Pm : ℝ} (hPm : ∀ x, δ.π x ≠ 0 → x ≤ Pm)
    (hpcm : AEMeasurable (pairCentral s lam N) (pairParamLaw δ.π δ.ϑ δ.g))
    (hspec : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k ∈ K, k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q) :
    ∀ᵐ X ∂(internalLaw δ s lam N),
      X ∈ pairSet s (lam / N) ((N : ℝ) ^ (1 / s))⁻¹ R (2 * Pm ^ 2) := by
  have hm := grpSize_two hd
  have hN0 : 0 < N := hN
  have hc : 0 < lam / N := div_pos hlam (Nat.cast_pos.2 hN)
  set P := pairParamLaw δ.π δ.ϑ δ.g with hPdef
  have hint : internalLaw δ s lam N = P.map fun q => castCfg hm.symm (pairCentral s lam N q) := by
    simp only [internalLaw, hd, dite_true, hPdef]
  rw [hint]
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral s lam N q)) P :=
    (measurable_castCfg _).comp_aemeasurable hpcm
  have hπ := ae_pairParamLaw_fst_le (ϑ := δ.ϑ) (g := δ.g) hπm hPm
  rw [ae_map_iff (p := fun X => X ∈ pairSet s (lam / N) ((N : ℝ) ^ (1 / s))⁻¹ R (2 * Pm ^ 2)) hφm
    (measurableSet_pairSet hs _ _ _ _)]
  filter_upwards [hspec, hπ] with q hq hq1
  obtain ⟨k, hkK, hk1, -, -, -, w, hw, hw0⟩ := hq
  have hk := hKdom k hkK
  obtain ⟨a1, a2⟩ := pair_antisymm hw 0
  rw [hw0] at a1 a2
  have hE : groupEnergy s (lam / N) (pairCentral s lam N q) = k.1 ^ 2 := by
    rw [← hw0]; exact isPairOrbit_groupEnergy hs hlam hN0 hk hw 0
  have hk0 : 0 < k.1 := hk.1
  have hkP : k.1 ^ 2 ≤ Pm ^ 2 := by
    rw [hk1] at hk0 ⊢
    exact pow_le_pow_left₀ hk0.le hq1 2
  have hbq := hRK k hkK w hw
  rw [hw0] at hbq
  have hnorm : ∀ a : Fin 2, ‖(pairCentral s lam N q a).1‖ = ‖(pairCentral s lam N q 0).1‖ ∧
      ‖(pairCentral s lam N q a).2‖ = ‖(pairCentral s lam N q 0).2‖ := by
    intro a
    fin_cases a
    · exact ⟨rfl, rfl⟩
    · simp only [Fin.mk_one, Fin.isValue]
      rw [a1, a2, norm_neg, norm_neg]
      exact ⟨rfl, rfl⟩
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · simp only [castCfg]
    rw [(hnorm _).1, (hnorm _).2]
    exact hbq
  · simp only [castCfg]
    have hab' : Fin.cast hm a ≠ Fin.cast hm b := fun h => hab (Fin.cast_injective _ h)
    have hnc := hw.1.1 0 _ _ hab'
    rw [hw0] at hnc
    refine ⟨hnc, ?_⟩
    have h1 := (energy_bounds hs hc (pairCentral s lam N q)).2 _ _ hab'
    rw [hE] at h1
    linarith

/-- **Fv5c, pairs (`d ≥ 2`, `0 < s < d`), via I1-K + I1-M** (PRD-57, accepted; CONDITIONAL on `hI1M`):
the conclusion of the staged conditional `central_support_pair_of_I1pos`, byte for byte, with `hI1` and
`hspec` replaced by D's staged `pairCentral_compact` and the I1-M premise. -/
theorem central_support_pair_of_I1M (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ)
    (hI1M :
  ∀ (d : ℕ) (s : ℝ) (δ : FailData d), 2 ≤ d → ((0 < s ∧ s < d) ∨ s = 0) → IsFailData d s δ →
    ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
      AEMeasurable (pairCentral s lam N) (pairParamLaw δ.π δ.ϑ δ.g))
    (j : ℕ) :
    ∃ G : ℕ → ℝ,
      Tendsto (fun n : ℕ => stepH δ.H (grpSize d * n) *
        (Real.sqrt (2 * ((grpSize d * n : ℕ) : ℝ) * G n) / ((grpSize d * n : ℕ) : ℝ))) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)),
        NoCollision Z ∧ groupEnergy s (lam / ((grpSize d * n : ℕ) : ℝ)) Z ≤ G n := by
  have hδ' := hδ
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, hpair, -, -, hC₀, hR₀, -, -, hDH, -⟩ := hδ'
  obtain ⟨hπs, -, -, hπc, -, -, -, -, -, -, -⟩ := hpair hd
  -- I1-K (D's staged `pairCentral_compact`, R168): one compact parameter set `K`
  obtain ⟨K, hK, hKdom, hspecK⟩ := pairCentral_compact d s δ hd (Or.inl ⟨hs, hsd⟩) hδ
  obtain ⟨Pm, hPm'⟩ := hπc.isCompact.bddAbove
  have hPm : ∀ x, δ.π x ≠ 0 → x ≤ Pm := fun x hx => hPm' (subset_tsupport _ hx)
  -- scales
  obtain ⟨hD1, hDH', hH1⟩ := hDH hs
  have hdpos : (0 : ℝ) < d := hs.trans hsd
  have hD : 0 < δ.D := lt_trans (by positivity) hD1
  have hDs1 : δ.D < 1 / s := lt_trans hDH' hH1
  have hDs : δ.D * s < 1 := by rw [lt_div_iff₀ hs] at hDs1; linarith
  have hH : 0 < δ.H := hD.trans hDH'
  -- uniform bounds on `K` (eq:tails at `t = 0`): positions `≤ N^{-1/s} R`, velocities `≤ R`
  obtain ⟨R, hR0, hRK⟩ := pair_K_bounds hs hlam hH hH1 hK hKdom
  have hR₀ : 0 < δ.R₀ := by linarith
  have hds : 0 < (d : ℝ) - s := by linarith
  -- constants
  set mm : ℝ := ((grpSize d : ℕ) : ℝ) with hmm
  have hmm0 : 0 ≤ mm := Nat.cast_nonneg _
  set E₀ : ℝ := 2 * Pm ^ 2 with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  set V : ℝ := δ.ρP + R with hV
  set Kc : ℝ := d / (d - s) * δ.C₀ * δ.R₀ ^ ((d : ℝ) - s) + δ.C₀ * (2 / (1 - δ.D * s)) with hKc
  have hKc0 : 0 ≤ Kc := by
    have : 0 < 1 - δ.D * s := by linarith
    positivity
  set K : ℝ := V ^ 2 / 2 + (mm * E₀ + mm * 2 ^ s / s * (lam * Kc)) / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun n => ((grpSize d * n : ℕ) : ℝ) * K, ?_, ?_⟩
  · -- the rate `N^{-H} √(2K) → 0`
    have ht := ((tendsto_rpow_neg_atTop hH).comp (tendsto_grpN d)).mul_const (Real.sqrt (2 * K))
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [(tendsto_grpN d).eventually_gt_atTop 0] with n hpos
    simp only [Function.comp, stepH]
    set N : ℝ := ((grpSize d * n : ℕ) : ℝ)
    have : 2 * N * (N * K) = N ^ 2 * (2 * K) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hpos.le, mul_div_cancel_left₀ _ hpos.ne']
  have hBR := ((tendsto_rpow_neg_atTop hD).comp (tendsto_grpN d)).eventually (eventually_le_nhds hR₀)
  have hgN : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by simp [grpSize, hd]))
      tendsto_id
  filter_upwards [eventually_scale_le hDs1 one_pos (M := R) d, eventually_ge_atTop 1, hBR,
    hgN.eventually hRK] with n hscale hn1 hBRn hRKn
  simp only [Function.comp] at hBRn
  have hm2 : grpSize d = 2 := grpSize_two hd
  have hNn : 1 ≤ grpSize d * n := by rw [hm2]; omega
  have hN1 : (1 : ℝ) ≤ ((grpSize d * n : ℕ) : ℝ) := by exact_mod_cast hNn
  set N : ℝ := ((grpSize d * n : ℕ) : ℝ) with hNdef
  have hpos : 0 < N := by linarith
  set c : ℝ := lam / N with hc_def
  have hc : 0 < c := div_pos hlam hpos
  set B : ℝ := sepB δ.D (grpSize d * n) with hBdef
  have hB : 0 < B := Real.rpow_pos_of_pos hpos _
  have hBR' : B ≤ δ.R₀ := hBRn
  set S : ℝ := d / (d - s) * (δ.C₀ * N) * δ.R₀ ^ ((d : ℝ) - s) + δ.C₀ * Real.log N * B ^ (-s)
    with hS
  have hsd' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have := isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw hsd' hδ lam (grpSize d * n)
  -- the internal law is carried by `pairSet`
  have hθ := ae_internalLaw_pair_core_K δ hd hs hlam hKdom hNn hRKn hπs.continuous.measurable hPm
    (hI1M d s δ hd (Or.inl ⟨hs, hsd⟩) hδ lam hlam _ hNn)
    (hspecK lam hlam _ hNn)
  have hκ : ((N : ℝ) ^ (1 / s))⁻¹ * R ≤ 2 * B := by
    have e1 : (1 / N) ^ (1 / s) = (N ^ (1 / s))⁻¹ := by
      rw [one_div N, Real.inv_rpow hpos.le]
    rw [← e1]
    exact hscale
  -- `c S ≤ λ Kc`
  have hcS : c * S ≤ lam * Kc := by
    have h1 := log_mul_rpow_div_le hDs hN1
    have hB' : B = N ^ (-δ.D) := rfl
    have e2 : c * S = lam * (d / (d - s) * δ.C₀ * δ.R₀ ^ ((d : ℝ) - s)) +
        lam * δ.C₀ * (Real.log N * (N ^ (-δ.D)) ^ (-s) / N) := by
      rw [hc_def, hS, hB']
      field_simp
    rw [e2, hKc, mul_add]
    have : lam * δ.C₀ * (Real.log N * (N ^ (-δ.D)) ^ (-s) / N) ≤
        lam * δ.C₀ * (2 / (1 - δ.D * s)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam.le hC₀.le)
    linarith
  refine ae_centralLaw_of (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun C P => ((∀ i l, i ≠ l → 8 * B < ‖C i - C l‖) ∧ ∀ i, ‖P i‖ ≤ δ.ρP) ∧
      ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖C l - C i‖ ^ (-s) ≤ S)
    ?_ ?_ (pairSet s c ((N : ℝ) ^ (1 / s))⁻¹ R E₀) hθ
    (fun X => groupOrbitOf s c X) (fun X => groupOrbitOf_apply_zero s c X) _
    ((isOpen_noCollision d _).measurableSet.inter
      (measurableSet_le (measurable_groupEnergy hs c) measurable_const)) ?_
  · -- measurability of the weakened allowed predicate
    have e3 : {ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) |
        ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} =
        ⋂ i, {ω | ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} := by
      ext ω; simp
    have hm3 : MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) |
        ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} := by
      rw [e3]
      exact MeasurableSet.iInter fun i => measurableSet_le (Finset.measurable_sum _ fun l _ => by
        fun_prop) measurable_const
    exact (measurableSet_sepQ (m := grpSize d) B δ.ρP).inter hm3
  · -- allowed centres satisfy the weakening (eq:count)
    intro C P h
    refine ⟨⟨h.2.1, fun i => (h.1 i).2⟩, fun i => ?_⟩
    refine sum_cross_le hs hsd hB hBR' hC₀.le (grpSize d * n) C h.2.1 (fun i l => ?_) (fun i R hR => ?_) i
    · calc ‖C l - C i‖ ≤ ‖C l‖ + ‖C i‖ := norm_sub_le _ _
        _ ≤ δ.ρC + δ.ρC := add_le_add (h.1 l).1 (h.1 i).1
        _ ≤ δ.R₀ := by linarith
    · have := h.2.2.1 hs i R hR
      simpa using this
  · -- the deterministic step
    rintro C P X ⟨⟨hsep, hP⟩, hSi⟩ hX
    have hposX : ∀ i a, ‖(X i a).1‖ ≤ 2 * B := fun i a => ((hX i).1 a).1.trans hκ
    have hvel : ∀ i a, ‖P i + (X i a).2‖ ≤ V := fun i a =>
      (norm_add_le _ _).trans (add_le_add (hP i) ((hX i).1 a).2)
    have hin := fun i => (hX i).2
    refine ⟨(central_noCollision_energy hs hc hB hE₀0 C P X hsep hposX hvel hin
      (fun i => groupOrbitOf s c (X i)) (fun i => groupOrbitOf_apply_zero s c (X i))).1, ?_⟩
    refine (central_energy_cross hs hc hB hE₀0 C P X hsep hposX hvel hin hSi
      (fun i => groupOrbitOf s c (X i)) (fun i => groupOrbitOf_apply_zero s c (X i))).trans ?_
    rw [← hmm]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have : c * mm * (2 ^ s * S / s) = mm * 2 ^ s / s * (c * S) := by ring
    rw [this, hK]
    have : mm * 2 ^ s / s * (c * S) ≤ mm * 2 ^ s / s * (lam * Kc) :=
      mul_le_mul_of_nonneg_left hcS (by positivity)
    linarith

/-- **Fv5d, pairs (`d ≥ 2`, `0 < s < d`), via I1-K + I1-M** (PRD-57; CONDITIONAL on `hI1M`): the I5-T interface for `failLaw δ s`,
conclusion byte-identical to the staged conditional `i5T_failLaw_pair_of_I1pos`. -/
theorem i5T_failLaw_pair_of_I1M (δ : FailData d) {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hδ : IsFailData d s δ)
    (hI1M :
  ∀ (d : ℕ) (s : ℝ) (δ : FailData d), 2 ≤ d → ((0 < s ∧ s < d) ∨ s = 0) → IsFailData d s δ →
    ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
      AEMeasurable (pairCentral s lam N) (pairParamLaw δ.π δ.ϑ δ.g)) :
    (fun (d m : ℕ) (s : ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ φ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x, φ x + φ (srcS d x) ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ᵐ Z ∂(P j lam n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j lam n) ∧
      ∀ i : Fin (m * n), ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j lam n) ≤ 1 / 2 + ε)
      d (grpSize d) s (failLaw δ s) :=
  i5T_of_support hs hsd hδ fun _ hlam j => central_support_pair_of_I1M δ hd hs hsd hlam hδ hI1M j

end KineticRiesz.Impl.LaneG.Failure
