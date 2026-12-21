module
public import KineticRiesz.Pro.CovPlanePairLaw
public import KineticRiesz.Pro.CovPlaneGeometry
public import KineticRiesz.LaneG.FailureProb

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneD.PairCentralSpec KineticRiesz.Impl.LaneD.PairScale KineticRiesz.Impl.LaneD.PairLaw
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal
variable {d : ℕ}
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)

theorem pairParamLawIso_congr_sphere (π ϑ : ℝ → ℝ) {g g' : Pos d → ℝ}
    (heq : ∀ n : sphere (0 : Pos d) 1, g n = g' n) :
    pairParamLawIso S π ϑ g = pairParamLawIso S π ϑ g' := by
  unfold pairParamLawIso
  have e : (fun n : sphere (0 : Pos d) 1 => ENNReal.ofReal (g n)) =
      (fun n : sphere (0 : Pos d) 1 => ENNReal.ofReal (g' n)) :=
    funext fun n => congrArg ENNReal.ofReal (heq n)
  rw [e]

theorem isProbabilityMeasure_pairParamLawIso (π ϑ : ℝ → ℝ) (g : Pos d → ℝ)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∫ x, π x = 1) (hϑ0 : ∀ x, 0 ≤ ϑ x) (hϑ1 : ∫ x, ϑ x = 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) :
    IsProbabilityMeasure (pairParamLawIso S π ϑ g) := by
  have := isProbabilityMeasure_withDensity_ofReal (volume : Measure ℝ) hπ0 hπ1
  have := isProbabilityMeasure_withDensity_ofReal (volume : Measure ℝ) hϑ0 hϑ1
  have := isProbabilityMeasure_withDensity_ofReal ((volume : Measure (Pos d)).toSphere)
    (f := fun n => g n) (fun x => hg0 x) hg1
  rw [pairParamLawIso]
  infer_instance

theorem pairCentral_spec_ae_iso (δ : FailData d) {s lam : ℝ} (hs : 0 ≤ s)
    (hlam : 0 < lam) (hπs : Continuous δ.π) (hπI : tsupport δ.π ⊆ Ioi 0)
    {ε : ℝ} {U : Set (Pos d)} {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)}
    (hcapd : IsSec5CapData S δ.g ε U Gr) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧
        k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q := by
  obtain ⟨-, -, hε₂, hgs, -, hgU, -, -, hcap⟩ := hcapd
  have hg : Continuous δ.g := hgs.continuous
  have h1 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), 0 < q.1 := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_fst.ae (ae_pos_of_tsupport hπs hπI)
  have h2 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), ‖q.2.1‖ = 1 ∧ δ.g q.2.1 ≠ 0 := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm hg.measurable))
  have h3 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g),
      ‖S.symm q.2.2.1‖ = 1 ∧ δ.g (S.symm q.2.2.1) ≠ 0 := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm_iso S hg.measurable)))
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  obtain ⟨hm, hgm⟩ := hq2
  obtain ⟨hn', hgn'⟩ := hq3
  have hS : S (S.symm q.2.2.1) = q.2.2.1 := S.apply_symm_apply _
  have hpl : ‖q.2.2.1‖ = 1 := by rw [← hS, LinearIsometryEquiv.norm_map, hn']
  have hin : |inner ℝ q.2.1 q.2.2.1| < 1 := by
    have := hcap q.2.1 (S.symm q.2.2.1) hm hn' (hgU _ hgm) (hgU _ hgn')
    rw [hS] at this
    linarith
  obtain ⟨k, hk, hk1, hk2, hk3, hk4⟩ := exists_pairParam (u₀ := q.2.2.2) hs hq1 hm hpl hin
  obtain ⟨w, hw⟩ := exists_isPairOrbit (N := N) hs hlam (by omega) k hk
  have hex : ∃ z : Config d 2, ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
      pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
      ∃ w, IsPairOrbit s lam N k w ∧ w 0 = z :=
    ⟨w 0, k, hk, hk1, hk2, hk3, hk4, w, hw, rfl⟩
  have heq : pairCentral s lam N q = Classical.choose hex := by
    unfold pairCentral
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact Classical.choose_spec hex



theorem actual_plane_pair_density (hd : 4 ≤ d) {s lam : ℝ} (hs : 0 < s ∧ s < d) (hlam : 0 < lam)
    {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d)) :
    let δ := data hd s g
    ∃ ρ₀ : Phase d → ℝ, Measurable ρ₀ ∧ (∃ M, ∀ z, ρ₀ z ∈ Icc 0 M) ∧ HasCompactSupport ρ₀ ∧
      ∀ N : ℕ, 1 ≤ N →
        (pairParamLawIso (planeS d) δ.π δ.ϑ δ.g).map
          (fun q => (((N : ℝ) ^ (1 / s)) • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) =
          (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) := by
  dsimp only
  have hd₂ : 2 ≤ d := by omega
  let δ := data hd s g
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := isFailData_pairBundle hd₂ (s := s) (Or.inl hs)
  obtain ⟨hπs, -, -, hπc, hπI, hϑs, -, -, hϑc, -⟩ := hpair hd₂
  have hcapData := hcap
  obtain ⟨-, -, hε₂, hg, -, hgU, -, -, hangle⟩ := hcapData
  obtain ⟨Cπ, hCπ⟩ := hπs.continuous.bounded_above_of_compact_support hπc
  obtain ⟨Cϑ, hCϑ⟩ := hϑs.continuous.bounded_above_of_compact_support hϑc
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Pos d) 1).exists_bound_of_continuousOn hg.continuous.continuousOn
  let Cg := max C 0
  let ĝ : Pos d → ℝ := fun n => min (g n) Cg
  have hgĝ (n : Pos d) (hn : ‖n‖ = 1) : g n = ĝ n := by
    symm
    apply min_eq_left
    exact (le_abs_self _).trans ((hC n (mem_sphere_zero_iff_norm.2 hn)).trans (le_max_left _ _))
  have hsame : pairParamLawIso (planeS d) δ.π δ.ϑ δ.g =
      pairParamLawIso (planeS d) δ.π δ.ϑ ĝ :=
    pairParamLawIso_congr_sphere (planeS d) _ _ (fun n => hgĝ n (norm_eq_of_mem_sphere n))
  have hangle' : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → ĝ a ≠ 0 → ĝ b ≠ 0 →
      |inner ℝ a (planeS d b)| ≤ 2 * kap := by
    intro a b ha hb hga hgb
    exact hangle a b ha hb (hgU a ((hgĝ a ha).symm ▸ hga)) (hgU b ((hgĝ b hb).symm ▸ hgb))
  have hM : ∃ M, ∀ x, δ.π x ≤ M ∧ δ.ϑ x ≤ M := by
    refine ⟨max Cπ Cϑ, fun x => ⟨?_, ?_⟩⟩
    · exact (le_abs_self _).trans ((hCπ x).trans (le_max_left _ _))
    · exact (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))
  obtain ⟨ρ₀, hρm, hρM, hρc, hρeq⟩ := map_centralOneIso_eq (planeS d) hs.1
    (π := δ.π) (ϑ := δ.ϑ) (g := ĝ)
    hπs.continuous.measurable hϑs.continuous.measurable hπc hπI hϑc
    (fun x hx => subset_tsupport _ hx) (fun x hx => subset_tsupport _ hx)
    hM (hg.continuous.measurable.min measurable_const) ⟨Cg, fun n => min_le_right (g n) Cg⟩ hε₂ hangle' hlam
  refine ⟨ρ₀, hρm, hρM, hρc, fun N hN => ?_⟩
  rw [← hρeq, ← hsame]
  exact map_centralScaled_eq hs.1 hlam hN (pairParamLawIso (planeS d) δ.π δ.ϑ δ.g) _
    (pairCentral_spec_ae_iso (planeS d) δ hs.1.le hlam hπs.continuous hπI hcap N hN)

end KineticRiesz.Pro.CovPlane
