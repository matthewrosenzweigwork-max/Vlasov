module

public import KineticRiesz.Impl.LaneC.FailIII.PairGoodAE
public import KineticRiesz.Impl.LaneC.FailIII.PairMember
public import KineticRiesz.Impl.LaneC.FailIII.MemberCore
public import KineticRiesz.Impl.LaneC.FailIII.AvgLemma
public import KineticRiesz.Impl.LaneC.FailIII.BranchPair
public import KineticRiesz.Impl.LaneC.FailIII.MixApply

/-!
# th:failure (iii), node Fiii5 (5e, pairs `d ≥ 2`): the per-selection bound

For one injective group choice `g`, the member-sum over all member choices `a` of the label-`secIdx g a` marginals of the endpoint
mixture is bounded by `(Z_j^{-k} (1+ε₁)^k mm) 2^k prodLaw (f°) k B` (eventually in `n`, uniformly in `g` and `B`).
Route: `failMix_map_le_sepOff` (E1+E2) with `sel = range g`; `branch_pair_minus/plus` (`T = B`, resp. its `S`-preimage); change of
variables `x = phaseMap S y` in the `+h` branch; `sum_branch_le_gen` (push to the parameter law, `PairGoodAE.pair_internal_data`,
`PairMember.pair_kernel_minus/plus`).
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory ProbabilityTheory Set Filter Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal

variable {d : ℕ}

theorem card_sel_le {n k : ℕ} (g : Fin k → Fin n) [DecidablePred fun i : Fin n => ∃ l, g l = i] :
    Fintype.card {i : Fin n // ∃ l, g l = i} ≤ k := by
  calc Fintype.card {i : Fin n // ∃ l, g l = i} ≤ Fintype.card (Fin k) :=
        Fintype.card_le_of_surjective (fun l => ⟨g l, l, rfl⟩) fun ⟨i, l, hl⟩ => ⟨l, Subtype.ext hl⟩
    _ = k := Fintype.card_fin k

theorem internalLaw_pair_eq {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (lam : ℝ) (N : ℕ) :
    internalLaw δ s lam N = (pairParamLaw δ.π δ.ϑ δ.g).map
      (fun q => castCfg (grpSize_two hd).symm (pairCentral s lam N q)) := by
  simp only [internalLaw, hd, dite_true]

theorem measurable_kernel_uncurry {Q : Type*} [MeasurableSpace Q] {δ : FailData d}
    (hCs : Continuous fun x : Pos d => δ.rC ‖x‖) (hPs : Continuous fun v : Pos d => δ.rP ‖v‖)
    (E : Q → Pos d) (hE : Measurable E) :
    Measurable (Function.uncurry fun (q : Q) (y : Phase d) =>
      ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - E q‖)) := by
  have h1 : Measurable fun p : Q × Phase d => δ.rC ‖p.2.1‖ :=
    hCs.measurable.comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun p : Q × Phase d => δ.rP ‖p.2.2 - E p.1‖ :=
    hPs.measurable.comp ((measurable_snd.comp measurable_snd).sub (hE.comp measurable_fst))
  exact ENNReal.measurable_ofReal.comp (h1.mul h2)

/-- The `S`-pushforward of the `+h` integrand: `|S x.2 - c (p n₊)| = |x.2 - c (p S n₊)|`. -/
theorem srcS_kernel_eq {δ : FailData d} (hd : 2 ≤ d) (x : Phase d) (b : Fin 2) (p : ℝ) (n : Pos d) :
    ENNReal.ofReal (δ.rC ‖srcS d x.1‖ * δ.rP ‖srcS d x.2 - pairSgn b • (p • n)‖) =
      ENNReal.ofReal (δ.rC ‖x.1‖ * δ.rP ‖x.2 - pairSgn b • (p • srcS d n)‖) := by
  have h1 : ‖srcS d x.1‖ = ‖x.1‖ := (srcS d).norm_map _
  have h2 : srcS d x.2 - pairSgn b • (p • n) = srcS d (x.2 - pairSgn b • (p • srcS d n)) := by
    rw [map_sub, map_smul, map_smul, srcS_srcS]
  rw [h1, h2, (srcS d).norm_map]

theorem pair_per_g {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {δ : FailData d} (hd : 2 ≤ d)
    (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {mm : ℝ≥0} (hmm : 1 < mm) (k j : ℕ) {ε₀ ε₁ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Fin k → Fin n, Function.Injective g → ∀ B : Set (Config d k),
      MeasurableSet B →
      ENNReal.ofReal (1 - ε₀) *
          ∑ a : Fin k → Fin (grpSize d), ((failMix δ s j lam n).map (pick (secIdx g a))) B ≤
        (ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
          (ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞))) * (grpSize d : ℝ≥0∞) ^ k *
          prodLaw (failF δ s) k B := by
  classical
  have hm := grpSize_two hd
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := hs.imp id And.left
  obtain ⟨K, hK, hKdom, hdata⟩ := pair_internal_data δ hd hsr hδ
  haveI hprob : ∀ N, IsProbabilityMeasure (internalLaw δ s lam N) := fun N =>
    isProbabilityMeasure_internalLaw hs hδ lam N
  have hθ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ X ∂(internalLaw δ s lam N),
      ∃ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ w 0 = castCfg hm X := fun N hN =>
    (hdata lam hlam N hN).1
  obtain ⟨hπm, hπpos, hgm, hπ0, hπ1, hϑ0, hϑ1, hg0, hg1⟩ := pair_data_facts hd hδ
  have hδ' := hδ
  obtain ⟨-, -, hCs, hPs, -⟩ := hδ'
  obtain ⟨hfpd, hfc, -⟩ := failF_pair_isProbDensity hd hδ
  have hcm : Measurable fun y : Phase d => ENNReal.ofReal (failF δ s y) :=
    ENNReal.measurable_ofReal.comp hfc.measurable
  filter_upwards [failMix_map_le_sepOff hs hδ hlam j k hε₀ (α := Config d k),
    branch_pair_minus hm hd hs hδ hlam hK hKdom hmm k j hε₁ (internalLaw δ s lam) hθ,
    branch_pair_plus hm hd hs hδ hlam hK hKdom hmm k j hε₁ (internalLaw δ s lam) hθ,
    eventually_ge_atTop 1] with n hn hm1 hm2 hn1
  intro g hg B hB
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k with hC₁
  set C₂ : ℝ≥0∞ := ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞) with hC₂
  have hC₁t : C₁ ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC₂t : C₂ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  set N := grpSize d * n with hN
  have hN1 : 1 ≤ N := by
    rw [hN, hm]; omega
  set μ := pairParamLaw δ.π δ.ϑ δ.g with hμ
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_pairParamLaw hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  obtain ⟨-, hspec, hmeas⟩ := hdata lam hlam N hN1
  set G : ℝ × Pos d × Pos d × ℝ → Config d (grpSize d) :=
    fun q => castCfg hm.symm (pairCentral s lam N q) with hG
  have hint : internalLaw δ s lam N = μ.map G := internalLaw_pair_eq hd lam N
  -- the kernels
  set Φm : Fin 2 → (ℝ × Pos d × Pos d × ℝ) → Phase d → ℝ≥0∞ := fun b q y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • (q.1 • q.2.1)‖) with hΦm
  set Φp : Fin 2 → (ℝ × Pos d × Pos d × ℝ) → Phase d → ℝ≥0∞ := fun b q y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • (q.1 • srcS d q.2.2.1)‖) with hΦp
  have hmeasE : ∀ b : Fin 2, Measurable fun q : ℝ × Pos d × Pos d × ℝ => pairSgn b • (q.1 • q.2.1) :=
    fun b => by
      have := (measurable_fst.smul (measurable_fst.comp measurable_snd) :
        Measurable fun q : ℝ × Pos d × Pos d × ℝ => q.1 • q.2.1).const_smul (pairSgn b)
      exact this
  have hmeasEp : ∀ b : Fin 2,
      Measurable fun q : ℝ × Pos d × Pos d × ℝ => pairSgn b • (q.1 • srcS d q.2.2.1) :=
    fun b => by
      have := (measurable_fst.smul ((srcS d).continuous.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))) :
        Measurable fun q : ℝ × Pos d × Pos d × ℝ => q.1 • srcS d q.2.2.1).const_smul (pairSgn b)
      exact this
  have hΦmm : ∀ b, Measurable (Function.uncurry (Φm b)) := fun b =>
    measurable_kernel_uncurry hCs.continuous hPs.continuous _ (hmeasE b)
  have hΦpm : ∀ b, Measurable (Function.uncurry (Φp b)) := fun b =>
    measurable_kernel_uncurry hCs.continuous hPs.continuous _ (hmeasEp b)
  -- θ-level integrands
  set Ξm : Fin 2 → Config d (grpSize d) → Phase d → ℝ≥0∞ := fun b θ y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • ((phaseParam s lam N (castCfg hm θ)).1 •
      pairNMinus s (phaseParam s lam N (castCfg hm θ)))‖) with hΞm
  set Ξp : Fin 2 → Config d (grpSize d) → Phase d → ℝ≥0∞ := fun b θ x =>
    ENNReal.ofReal (δ.rC ‖srcS d x.1‖ * δ.rP ‖srcS d x.2 - pairSgn b • ((phaseParam s lam N (castCfg hm θ)).1 •
      pairNPlus s (phaseParam s lam N (castCfg hm θ)))‖) with hΞp
  have haeM : ∀ᵐ q ∂μ, ∀ b y, Ξm b (G q) y = Φm b q y := by
    filter_upwards [hspec] with q hq b y
    obtain ⟨h1, h2, h3⟩ := hq
    simp only [hΞm, hΦm, hG, castCfg_castCfg, h1, h2]
  have haeP : ∀ᵐ q ∂μ, ∀ b y, Ξp b (G q) y = Φp b q y := by
    filter_upwards [hspec] with q hq b y
    obtain ⟨h1, h2, h3⟩ := hq
    simp only [hΞp, hΦp, hG, castCfg_castCfg, h1, h3]
    exact srcS_kernel_eq (δ := δ) hd y b q.1 q.2.2.1
  have hAm := sum_branch_le_gen μ hmeas k 2 hC₁t hC₂t Ξm Φm hΦmm haeM
    (fun y => ENNReal.ofReal (failF δ s y)) hcm 2 (fun y => pair_kernel_minus hd hδ y) hB
  have hAp := sum_branch_le_gen μ hmeas k 2 hC₁t hC₂t Ξp Φp hΦpm haeP
    (fun y => ENNReal.ofReal (failF δ s y)) hcm 2 (fun y => pair_kernel_plus hd hδ y) hB
  have hPL : prodLaw (failF δ s) k B =
      ∫⁻ ys in B, ∏ l, ENNReal.ofReal (failF δ s (ys l)) ∂(volume : Measure (Config d k)) :=
    prodLaw_apply hfpd.1 hfc.measurable k hB
  -- the per-member bounds
  have hper : ∀ a : Fin k → Fin 2,
      ENNReal.ofReal (1 - ε₀) * ((failMix δ s j lam n).map
          (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B ≤
        2⁻¹ * ((∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => internalLaw δ s lam N)) +
          ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => internalLaw δ s lam N)) := by
    intro a
    have hsel := @hn (fun i : Fin n => ∃ l, g l = i) (Classical.decPred _) (@card_sel_le n k g (Classical.decPred _))
      (pick (secIdx g (fun l => Fin.cast hm.symm (a l)))) (measurable_pick _) B hB
    refine hsel.trans ?_
    gcongr
    · exact hm1 g hg a B hB
    · have := hm2 g hg a (phaseMap (srcS d) ⁻¹' B) (measurableSet_phaseMap_preimage _ hB)
      refine this.trans (le_of_eq ?_)
      refine lintegral_congr fun θs => ?_
      rw [lintegral_phaseMap_preimage (srcS d) (srcS_srcS d)]
      rfl
  simp only [hint] at hper
  have hsum : ∑ a' : Fin k → Fin (grpSize d), ((failMix δ s j lam n).map (pick (secIdx g a'))) B =
      ∑ a : Fin k → Fin 2, ((failMix δ s j lam n).map
        (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B :=
    sum_cast hm (fun a' => ((failMix δ s j lam n).map (pick (secIdx g a'))) B)
  have h2k : (grpSize d : ℝ≥0∞) = 2 := by rw [hm]; norm_num
  rw [hsum, Finset.mul_sum, h2k]
  calc ∑ a : Fin k → Fin 2, ENNReal.ofReal (1 - ε₀) * ((failMix δ s j lam n).map
          (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B
      ≤ ∑ a : Fin k → Fin 2, 2⁻¹ * ((∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) +
          ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) :=
        Finset.sum_le_sum fun a _ => hper a
    _ = 2⁻¹ * ((∑ a : Fin k → Fin 2, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) +
          ∑ a : Fin k → Fin 2, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2⁻¹ * (C₁ * (C₂ * (2 ^ k * ∫⁻ y in B, ∏ l, ENNReal.ofReal (failF δ s (y l))
              ∂(volume : Measure (Config d k)))) +
          C₁ * (C₂ * (2 ^ k * ∫⁻ y in B, ∏ l, ENNReal.ofReal (failF δ s (y l))
              ∂(volume : Measure (Config d k))))) := by gcongr
    _ = C₁ * C₂ * 2 ^ k * prodLaw (failF δ s) k B := by
        rw [hPL, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul]
        ring

end KineticRiesz.Impl.LaneC.FailIII
