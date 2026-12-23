module
public import KineticRiesz.Pro.CovPlaneSupport
public import KineticRiesz.Impl.LaneC.FailIII.PairGoodAE
public import KineticRiesz.Impl.LaneD.PairCompact
public import KineticRiesz.Impl.LaneD.PairMeas
public import KineticRiesz.Impl.LaneD.PairI1M

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneD.PairCentralSpec
open KineticRiesz.Impl.LaneD.PairCompact KineticRiesz.Impl.LaneD.PairLaw
open KineticRiesz.Impl.LaneD.PairForward
open KineticRiesz.Impl.LaneD.PairMeas KineticRiesz.Impl.LaneD.PairInverse
open KineticRiesz.Impl.LaneD.PairI1M KineticRiesz.Impl.LaneC.FailIII
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal
variable {d : ℕ}
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)

theorem pair_good_data_pos_iso (δ : FailData d) {s : ℝ} (hs : 0 < s)
    (hπs : Continuous δ.π) (hπc : HasCompactSupport δ.π) (hπI : tsupport δ.π ⊆ Ioi 0)
    (hϑs : Continuous δ.ϑ) (hϑc : HasCompactSupport δ.ϑ)
    {ε : ℝ} {U : Set (Pos d)} {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)}
    (hcapd : IsSec5CapData S δ.g ε U Gr) :
    ∃ K : Set (PairParam d), IsCompact K ∧ (∀ k ∈ K, IsPairParamDomain s k) ∧
      IsCompact (qParam s '' K) ∧ (∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), q ∈ qParam s '' K) ∧
      ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
        ContinuousOn (pairCentral s lam N) (qParam s '' K) ∧
        ∀ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ pairCentral s lam N (qParam s k) = w 0 := by
  obtain ⟨-, -, hε₂, hgs, -, hgU, -, -, hcap⟩ := hcapd
  have hKp := hπc.isCompact
  have hKu := hϑc.isCompact
  have hπK : ∀ x, δ.π x ≠ 0 → x ∈ tsupport δ.π := fun x hx => subset_tsupport _ hx
  have hϑK : ∀ x, δ.ϑ x ≠ 0 → x ∈ tsupport δ.ϑ := fun x hx => subset_tsupport _ hx
  obtain ⟨a, b, ha, hb, hab⟩ := KineticRiesz.Impl.LaneD.PairCompact.exists_Icc_pos hs hε₂
  have hae := ae_mem_Q_iso S (d := d) hs hπs.measurable hϑs.measurable
    hπI hπK hϑK hgs.continuous.measurable hε₂
    (fun a' b' ha' hb' hga hgb => hcap a' b' ha' hb' (hgU _ hga) (hgU _ hgb)) hab
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hπI hKu
  refine ⟨kSet d (tsupport δ.π) (tsupport δ.ϑ) a b, isCompact_kSet hKp hKu a b,
    fun k hk => domain_of_mem_kSet hs hπI ha hb hk,
    KineticRiesz.Impl.LaneD.PairMeas.isCompact_Q hs hKp hKu ha hb, hae, fun lam hlam N hN => ⟨?_, fun k hk => ?_⟩⟩
  · obtain ⟨Lf, hLf⟩ := central_fwd_lip (d := d) (lam := lam) (N := N) hs hlam (by omega)
      (pmax := pmax) (U := U) hpmin ha hb
    refine KineticRiesz.Impl.LaneD.PairI1M.continuousOn_of_qParam hs hKp hπI hKu ha hb (L := Lf) fun k hkK k' hkK' => ?_
    have hk := domain_of_mem_kSet hs hπI ha hb hkK
    have hk' := domain_of_mem_kSet hs hπI ha hb hkK'
    obtain ⟨hp, he, -, -, hu, -⟩ := mem_kSet.1 hkK
    obtain ⟨hp', he', -, -, hu', -⟩ := mem_kSet.1 hkK'
    obtain ⟨w, hw, hcw⟩ := KineticRiesz.Impl.LaneD.PairI1M.pairCentral_qParam hs hlam hN hk
    obtain ⟨w', hw', hcw'⟩ := KineticRiesz.Impl.LaneD.PairI1M.pairCentral_qParam hs hlam hN hk'
    rw [hcw, hcw']
    exact (KineticRiesz.Impl.LaneD.PairI1M.dist_config_le hw hw' 0).trans
      (hLf k k' w w' hk hk' hw hw' (hKpI hp) he (hKuU _ hu) (hKpI hp') he' (hKuU _ hu'))
  · exact KineticRiesz.Impl.LaneD.PairI1M.pairCentral_qParam hs hlam hN (domain_of_mem_kSet hs hπI ha hb hk)


theorem pair_internal_data_iso (δ : FailData d) (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hπs : Continuous δ.π) (hπc : HasCompactSupport δ.π) (hπI : tsupport δ.π ⊆ Ioi 0)
    (hϑs : Continuous δ.ϑ) (hϑc : HasCompactSupport δ.ϑ)
    {ε : ℝ} {U : Set (Pos d)} {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)}
    (hcapd : IsSec5CapData S δ.g ε U Gr) :
    ∃ K : Set (PairParam d), IsCompact K ∧ (∀ k ∈ K, IsPairParamDomain s k) ∧
      ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
        (∀ᵐ X ∂(internalLawIso S hd δ s lam N),
          ∃ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ w 0 = castCfg (grpSize_two hd) X) ∧
        (∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g),
          (phaseParam s lam N (pairCentral s lam N q)).1 = q.1 ∧
          pairNMinus s (phaseParam s lam N (pairCentral s lam N q)) = q.2.1 ∧
          pairNPlus s (phaseParam s lam N (pairCentral s lam N q)) = q.2.2.1) ∧
        AEMeasurable (fun q => castCfg (grpSize_two hd).symm (pairCentral s lam N q))
          (pairParamLawIso S δ.π δ.ϑ δ.g) := by
  obtain ⟨K, hK, hKdom, hQc, hae, hcont⟩ := pair_good_data_pos_iso S δ hs hπs hπc hπI hϑs hϑc hcapd
  refine ⟨K, hK, hKdom, fun lam hlam N hN => ?_⟩
  obtain ⟨hc, horb⟩ := hcont lam hlam N hN
  have hm := grpSize_two hd
  have hint : internalLawIso S hd δ s lam N = (pairParamLawIso S δ.π δ.ϑ δ.g).map
      (fun q => castCfg hm.symm (pairCentral s lam N q)) := by
    rfl
  have hF : ContinuousOn (fun q => castCfg hm.symm (pairCentral s lam N q)) (qParam s '' K) :=
    (continuous_castCfg hm.symm).comp_continuousOn hc
  have hMc : IsCompact ((fun q => castCfg hm.symm (pairCentral s lam N q)) '' (qParam s '' K)) :=
    hQc.image_of_continuousOn hF
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral s lam N q))
      (pairParamLawIso S δ.π δ.ϑ δ.g) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hF.aemeasurable hQc.isClosed.measurableSet
  refine ⟨?_, ?_, hφm⟩
  · have hMae : ∀ᵐ X ∂(internalLawIso S hd δ s lam N),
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
    dsimp only
    rw [hcw]
    exact (KineticRiesz.Impl.LaneC.FailIII.castCfg_castCfg hm (w 0)).symm
  · have hs0 : 0 ≤ s := hs.le
    filter_upwards [hae] with q hq
    obtain ⟨k', hk', rfl⟩ := hq
    obtain ⟨w, hw, hcw⟩ := horb k' hk'
    rw [hcw, phaseParam_eq hs0 hlam (by omega) (hKdom k' hk') hw]
    exact ⟨rfl, rfl, rfl⟩



end KineticRiesz.Pro.CovPlane
