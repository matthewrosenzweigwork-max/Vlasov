module

public import KineticRiesz.Impl.LaneD.PairI1M0
public import KineticRiesz.Impl.LaneG.FailEntInternal
public import KineticRiesz.Impl.LaneC.FailIII.IncomingVel

/-!
# th:failure (iii), node Fiii5 (5e, pairs): the internal phases lie on pair orbits with parameters in one compact set, a.e.

`branch_pair_minus/plus` (BranchPair) take the hypothesis `∀ᵐ X ∂(θ N), ∃ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ w 0 = castCfg hm X`,
a predicate that is not known to be measurable, so it cannot be transferred from the parameters `q` along the a.e.
measurable map `pairCentral` by `ae_map_iff`. Here it is proved for `θ = internalLaw δ s lam` by exhibiting a compact
(hence measurable) subset: the image of `Q' = qParam '' kSet` under the continuous map `pairCentral` (D's continuity of
`pairCentral` on `Q'` in `PairI1M.i1m_pos`/`PairI1M0.i1m_zero`, re-derived below with the same lemmas).

* `pair_good_data`: the compact data (`Q'`, `kSet`), both regimes (`0 < s < d` and `s = 0`);
* `ae_internalLaw_pair_orbit`: the a.e. orbit statement for `internalLaw` (input of `branch_pair_*`);
* `ae_pairParamLaw_spec`: a.e. in `q`, the orbit parameter of the central phase is the one with `qParam = q`.
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneD.PairInverse KineticRiesz.Impl.LaneD.PairForward
  KineticRiesz.Impl.LaneD.PairMeas KineticRiesz.Impl.LaneD

variable {d : ℕ}

/-- The compact data of the pair parameters, `0 < s`. -/
theorem pair_good_data_pos (δ : FailData d) (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hδ : IsFailData d s δ) :
    ∃ K : Set (PairParam d), IsCompact K ∧ (∀ k ∈ K, IsPairParamDomain s k) ∧
      IsCompact (qParam s '' K) ∧ (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), q ∈ qParam s '' K) ∧
      ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
        ContinuousOn (pairCentral s lam N) (qParam s '' K) ∧
        ∀ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ pairCentral s lam N (qParam s k) = w 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, -, -, hπc, hπI, hϑs, -, -, hϑc, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, hε₂, hgs, -, hgU, -, -, hcap⟩ := hcapd
  have hKp := hπc.isCompact
  have hKu := hϑc.isCompact
  have hπK : ∀ x, δ.π x ≠ 0 → x ∈ tsupport δ.π := fun x hx => subset_tsupport _ hx
  have hϑK : ∀ x, δ.ϑ x ≠ 0 → x ∈ tsupport δ.ϑ := fun x hx => subset_tsupport _ hx
  obtain ⟨a, b, ha, hb, hab⟩ := PairCompact.exists_Icc_pos hs hε₂
  have hae := PairLaw.ae_mem_Q (d := d) hs hπs.continuous.measurable hϑs.continuous.measurable
    hπI hπK hϑK hgs.continuous.measurable hε₂
    (fun a' b' ha' hb' hga hgb => hcap a' b' ha' hb' (hgU _ hga) (hgU _ hgb)) hab
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hπI hKu
  refine ⟨kSet d (tsupport δ.π) (tsupport δ.ϑ) a b, isCompact_kSet hKp hKu a b,
    fun k hk => domain_of_mem_kSet hs hπI ha hb hk,
    PairMeas.isCompact_Q hs hKp hKu ha hb, hae, fun lam hlam N hN => ⟨?_, fun k hk => ?_⟩⟩
  · obtain ⟨Lf, hLf⟩ := central_fwd_lip (d := d) (lam := lam) (N := N) hs hlam (by omega)
      (pmax := pmax) (U := U) hpmin ha hb
    refine PairI1M.continuousOn_of_qParam hs hKp hπI hKu ha hb (L := Lf) fun k hkK k' hkK' => ?_
    have hk := domain_of_mem_kSet hs hπI ha hb hkK
    have hk' := domain_of_mem_kSet hs hπI ha hb hkK'
    obtain ⟨hp, he, -, -, hu, -⟩ := mem_kSet.1 hkK
    obtain ⟨hp', he', -, -, hu', -⟩ := mem_kSet.1 hkK'
    obtain ⟨w, hw, hcw⟩ := PairI1M.pairCentral_qParam hs hlam hN hk
    obtain ⟨w', hw', hcw'⟩ := PairI1M.pairCentral_qParam hs hlam hN hk'
    rw [hcw, hcw']
    exact (PairI1M.dist_config_le hw hw' 0).trans
      (hLf k k' w w' hk hk' hw hw' (hKpI hp) he (hKuU _ hu) (hKpI hp') he' (hKuU _ hu'))
  · exact PairI1M.pairCentral_qParam hs hlam hN (domain_of_mem_kSet hs hπI ha hb hk)

/-- The compact data of the pair parameters, `s = 0`. -/
theorem pair_good_data_zero (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ) :
    ∃ K : Set (PairParam d), IsCompact K ∧ (∀ k ∈ K, IsPairParamDomain 0 k) ∧
      IsCompact (qParam 0 '' K) ∧ (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), q ∈ qParam 0 '' K) ∧
      ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
        ContinuousOn (pairCentral 0 lam N) (qParam 0 '' K) ∧
        ∀ k ∈ K, ∃ w, IsPairOrbit 0 lam N k w ∧ pairCentral 0 lam N (qParam 0 k) = w 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, -, -, hπc, hπI, hϑs, -, -, hϑc, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, hε₂, hgs, -, hgU, -, -, hcap⟩ := hcapd
  have hKp := hπc.isCompact
  have hKu := hϑc.isCompact
  have hπK : ∀ x, δ.π x ≠ 0 → x ∈ tsupport δ.π := fun x hx => subset_tsupport _ hx
  have hϑK : ∀ x, δ.ϑ x ≠ 0 → x ∈ tsupport δ.ϑ := fun x hx => subset_tsupport _ hx
  obtain ⟨a, b, ha, hab⟩ := PairCompact.exists_Icc_zero hε₂
  have hae := PairI1M0.ae_mem_Q0 (d := d) hπs.continuous.measurable hϑs.continuous.measurable
    hπI hπK hϑK hgs.continuous.measurable hε₂
    (fun a' b' ha' hb' hga hgb => hcap a' b' ha' hb' (hgU _ hga) (hgU _ hgb)) hab
  refine ⟨kSet d (tsupport δ.π) (tsupport δ.ϑ) a b, isCompact_kSet hKp hKu a b,
    fun k hk => PairI1M0.domain0 hπI ha hk,
    (isCompact_kSet hKp hKu a b).image_of_continuousOn (PairI1M0.continuousOn_qParam0 ha), hae, fun lam hlam N hN => ⟨?_, fun k hk => ?_⟩⟩
  · obtain ⟨Lf, hLf⟩ := PairI1M0.central_fwd_lip0 (d := d) (lam := lam) (N := N) hlam (by omega) hKp hπI hKu
      (b := b) ha
    refine PairI1M0.continuousOn_of_qParam0 hKp hπI hKu ha (L := Lf) fun k hkK k' hkK' => ?_
    obtain ⟨w, hw, hcw⟩ := PairI1M0.pairCentral_qParam0 hlam hN (PairI1M0.domain0 hπI ha hkK)
    obtain ⟨w', hw', hcw'⟩ := PairI1M0.pairCentral_qParam0 hlam hN (PairI1M0.domain0 hπI ha hkK')
    rw [hcw, hcw']
    exact (PairI1M.dist_config_le hw hw' 0).trans (hLf k hkK k' hkK' w w' hw hw')
  · exact PairI1M0.pairCentral_qParam0 hlam hN (PairI1M0.domain0 hπI ha hk)

/-- The compact data of the pair parameters, both regimes of the range. -/
theorem pair_good_data (δ : FailData d) (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0)
    (hδ : IsFailData d s δ) :
    ∃ K : Set (PairParam d), IsCompact K ∧ (∀ k ∈ K, IsPairParamDomain s k) ∧
      IsCompact (qParam s '' K) ∧ (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), q ∈ qParam s '' K) ∧
      ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
        ContinuousOn (pairCentral s lam N) (qParam s '' K) ∧
        ∀ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ pairCentral s lam N (qParam s k) = w 0 := by
  rcases hsr with ⟨hs, -⟩ | rfl
  · exact pair_good_data_pos δ hd hs hδ
  · exact pair_good_data_zero δ hd hδ

theorem continuous_castCfg {a b : ℕ} (h : a = b) : Continuous (castCfg (d := d) h) := by
  unfold castCfg
  exact continuous_pi fun i => continuous_apply _

theorem castCfg_castCfg {a b : ℕ} (h : a = b) (Z : Config d b) : castCfg h (castCfg h.symm Z) = Z := by
  funext i
  simp [castCfg]

/-- The internal phases of the pairs lie, a.e., on pair orbits with parameters in the compact set `K`
(input `hθ` of `branch_pair_minus/plus` for `θ = internalLaw δ s lam`, at `m := grpSize d`), and, a.e. in the
parameters `q`, the orbit parameter `phaseParam` of the central phase `pairCentral q` has `qParam = q`. -/
theorem pair_internal_data (δ : FailData d) (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0)
    (hδ : IsFailData d s δ) :
    ∃ K : Set (PairParam d), IsCompact K ∧ (∀ k ∈ K, IsPairParamDomain s k) ∧
      ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
        (∀ᵐ X ∂(internalLaw δ s lam N),
          ∃ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ w 0 = castCfg (grpSize_two hd) X) ∧
        (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g),
          (phaseParam s lam N (pairCentral s lam N q)).1 = q.1 ∧
          pairNMinus s (phaseParam s lam N (pairCentral s lam N q)) = q.2.1 ∧
          pairNPlus s (phaseParam s lam N (pairCentral s lam N q)) = q.2.2.1) ∧
        AEMeasurable (fun q => castCfg (grpSize_two hd).symm (pairCentral s lam N q))
          (pairParamLaw δ.π δ.ϑ δ.g) := by
  obtain ⟨K, hK, hKdom, hQc, hae, hcont⟩ := pair_good_data δ hd hsr hδ
  refine ⟨K, hK, hKdom, fun lam hlam N hN => ?_⟩
  obtain ⟨hc, horb⟩ := hcont lam hlam N hN
  have hm := grpSize_two hd
  have hint : internalLaw δ s lam N = (pairParamLaw δ.π δ.ϑ δ.g).map
      (fun q => castCfg hm.symm (pairCentral s lam N q)) := by
    simp only [internalLaw, hd, dite_true]
  have hF : ContinuousOn (fun q => castCfg hm.symm (pairCentral s lam N q)) (qParam s '' K) :=
    (continuous_castCfg hm.symm).comp_continuousOn hc
  have hMc : IsCompact ((fun q => castCfg hm.symm (pairCentral s lam N q)) '' (qParam s '' K)) :=
    hQc.image_of_continuousOn hF
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral s lam N q))
      (pairParamLaw δ.π δ.ϑ δ.g) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hF.aemeasurable hQc.isClosed.measurableSet
  refine ⟨?_, ?_, hφm⟩
  · have hMae : ∀ᵐ X ∂(internalLaw δ s lam N),
        X ∈ (fun q => castCfg hm.symm (pairCentral s lam N q)) '' (qParam s '' K) := by
      rw [hint]
      refine (ae_map_iff (p := fun X => X ∈ (fun q => castCfg hm.symm (pairCentral s lam N q)) ''
        (qParam s '' K)) hφm hMc.isClosed.measurableSet).2 ?_
      filter_upwards [hae] with q hq
      exact ⟨q, hq, rfl⟩
    filter_upwards [hMae] with X hX
    obtain ⟨q, ⟨k', hk', rfl⟩, rfl⟩ := hX
    obtain ⟨w, hw, hcw⟩ := horb k' hk'
    refine ⟨k', hk', w, hw, ?_⟩
    simp only [hcw, castCfg_castCfg]
  · have hs0 : 0 ≤ s := by rcases hsr with ⟨h, -⟩ | rfl <;> linarith
    filter_upwards [hae] with q hq
    obtain ⟨k', hk', rfl⟩ := hq
    obtain ⟨w, hw, hcw⟩ := horb k' hk'
    rw [hcw, phaseParam_eq hs0 hlam (by omega) (hKdom k' hk') hw]
    exact ⟨rfl, rfl, rfl⟩

end KineticRiesz.Impl.LaneC.FailIII
