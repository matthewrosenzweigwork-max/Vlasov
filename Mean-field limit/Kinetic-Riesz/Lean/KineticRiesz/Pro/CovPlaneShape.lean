module
public import KineticRiesz.Pro.CovPlaneSupport
public import KineticRiesz.Impl.LaneC.FailIII.I3SCore

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneD.PairCentralSpec
open KineticRiesz.Impl.LaneD.PairCompact KineticRiesz.Impl.LaneD.PairLaw
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal
variable {d : ℕ}

theorem plane_density_base (hd : 4 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d)) :
    IsCcProbDensity (failF (data hd s g) s) := by
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨-, -, hCsm, hPsm, hCp, hC0, hPp, hP0, hC1, hP1, hpair, -⟩ :=
    isFailData_pairBundle hd₂ (s := s) (Or.inl hs)
  obtain ⟨hπs, hπ0, hπ1, hπcs, hπsupp, -⟩ := hpair hd₂
  rw [failF_of_two_le _ _ hd₂]
  exact isCcProbDensity_fcircDens (by omega) hCsm hPsm hCp hC0 hPp hP0 hC1 hP1
    hπs.continuous hπcs hπ0 (fun r hr => hπsupp (subset_tsupport _ (Function.mem_support.2 hr))) hπ1
    hcap.2.2.2.1.continuous hcap.2.2.2.2.1 hcap.2.2.2.2.2.2.1

theorem actual_plane_lower_carrier (hd : 4 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d)) :
    let δ := data hd s g
    ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ᵐ Z ∂(planeLaunch hd δ s j lam n), ∀ i, b ≤ failF δ s (Z i) := by
  let δ := data hd s g
  have hd₂ : 2 ≤ d := by omega
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := Or.inl hs
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl hs
  have hbase := isFailData_pairBundle hd₂ (s := s) (Or.inl hs)
  have hbase_parts := hbase
  obtain ⟨hρC, hρP, -, hrPs, hrCpos, -, hrPpos, hrP0, -, -, hpair, -, -, hC₀, hR₀, -, h4', hDH, hDH0⟩ := hbase_parts
  have h4 : s = 0 → 0 < δ.ρ₄ ∧ 0 < δ.r ∧ δ.r + δ.ρ₄ < δ.ρC / 2 ∧ 0 < δ.c₄ := fun h => by
    obtain ⟨a, b, c, e, -⟩ := h4' h
    exact ⟨a,b,c,e⟩
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, hϑs, hϑ0, hϑ1, hϑc, -⟩ := hpair hd₂
  have hgs := hcap.2.2.2.1
  have hg0 := hcap.2.2.2.2.1
  have hg1 := hcap.2.2.2.2.2.2.1
  have hfc := plane_density_base hd hs hcap
  have hm : grpSize d = 2 := grpSize_two hd₂
  obtain ⟨K, hK, hKdom, hspec⟩ := pairCentral_compact_iso (planeS d) s δ hs.1.le
    hπs.continuous hπc hπI hϑs.continuous hϑc hcap
  dsimp only
  intro j lam hlam
  obtain ⟨ρ₀, -, -, -, hρ⟩ := actual_plane_pair_density hd hs hlam hcap
  set G : Set (Phase d) := closedBall (0 : Pos d) (radOut j δ.ρC) ×ˢ
    cthickening (radOut j δ.ρP) (closure (pairUGood δ)) with hGdef
  have hr₂ : 0 ≤ radOut j δ.ρP := by
    unfold radOut
    have : 1 / (2 * ((j : ℝ) + 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact mul_nonneg (by linarith) hρP.le
  obtain ⟨b, hb, hlow⟩ := exists_failF_lower_pair_iso (δ := δ) (s := s) hπc hfc.1.continuous
    (failF_pos_pair_iso (δ := δ) (s := s) hd₂ hrPs.continuous hrCpos hrPpos hrP0 hπs.continuous hπ0 hπc hgs.continuous hg0) (radOut_lt hρC) hr₂ (radOut_lt hρP)
  have hKU := isCompact_closure_pairUGood_iso (δ := δ) hπc
  have hGb : ∀ z ∈ G, b ≤ failF δ s z := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    change v ∈ cthickening (radOut j δ.ρP) (closure (pairUGood δ)) at hv
    rw [hKU.cthickening_eq_biUnion_closedBall hr₂] at hv
    obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 hv
    rw [mem_closedBall, dist_zero_right] at hx
    rw [mem_closedBall, dist_eq_norm] at hvu
    exact hlow x v u hx hu hvu
  have hGc : IsClosed G := isClosed_closedBall.prod isClosed_cthickening
  refine ⟨b, hb, ?_⟩
  filter_upwards [endpoint_pair_m_iso (planeS d) hm hd₂ hsr (δ := δ) hρC hρP hC₀ hR₀ h4 hDH hDH0 hlam hK hKdom j, eventually_ge_atTop 1]
    with n hn hn1
  set N := grpSize d * n with hNdef
  have hN1 : 1 ≤ N := by rw [hNdef, hm]; omega
  set T : Set (Config d N) := {Z | ∀ i, Z i ∈ G} with hTdef
  have hT : MeasurableSet T := by
    have : T = ⋂ i, (fun Z : Config d N => Z i) ⁻¹' G := by ext Z; simp [hTdef]
    rw [this]
    exact (isClosed_iInter fun i => hGc.preimage (continuous_apply i)).measurableSet
  suffices hae : ∀ᵐ Z ∂(planeLaunch hd δ s j lam n), Z ∈ T by
    filter_upwards [hae] with Z hZ i using hGb _ (hZ i)
  have hh : 0 ≤ stepH δ.H N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEm := measurable_exactFlowAt (N := N) hs' hlam hh (left_mem_Icc.2 (by linarith))
  have hEp := measurable_exactFlowAt (N := N) hs' hlam hh (right_mem_Icc.2 (by linarith))
  have hSEp : Measurable (fun Z : Config d N => fun i =>
      (planeS d (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).1,
        planeS d (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).2)) :=
    (measurable_phaseMap (N := N) (planeS d)).comp hEp
  -- the central law: both endpoint images lie in `T` almost surely
  have hπprob := isProbabilityMeasure_pairParamLawIso (planeS d) δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have hcp1 : IsProbabilityMeasure (cpLaw δ j) := by
    have hcp := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hbase j
    exact hcp
  have hint : internalLawIso (planeS d) hd₂ δ s lam N = (pairParamLawIso (planeS d) δ.π δ.ϑ δ.g).map
      (fun q => castCfg hm.symm (pairCentral s lam N q)) := by
    rfl
  have hcent : ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLawIso (planeS d) hd₂ δ s lam N)
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)),
      exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (-stepH δ.H N) Z ∈ T ∧
      (fun i => (planeS d (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).1,
        planeS d (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).2)) ∈ T := by
    rw [hint]
    refine ae_centralLaw_map (cpLaw δ j) (pairParamLawIso (planeS d) δ.π δ.ϑ δ.g)
      ((measurable_castCfg hm.symm).comp_aemeasurable
        (pairCentralIso_aemeasurable (planeS d) δ hd₂ hN1
          (pairCentral_spec_ae_iso (planeS d) δ hs.1.le hlam hπs.continuous hπI hcap N hN1) (hρ N hN1))) _
      (measurableSet_allowed_fst hsr _ _ _ _ _ _ _ _ _ n) _ (fun X => groupOrbitOf_zero s _ X) _
      ((hEm hT).inter (hSEp hT)) ?_
    have hcoord : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod (pairParamLawIso (planeS d) δ.π δ.ϑ δ.g)),
        ∀ i, (‖(ω i).1.1‖ ≤ radIn j δ.ρC ∧ ‖(ω i).1.2‖ ≤ radIn j δ.ρP) ∧
          ((0 < (ω i).2.1 ∧ 0 < δ.π (ω i).2.1 ∧ ‖(ω i).2.2.1‖ = 1 ∧ 0 < δ.g (ω i).2.2.1 ∧
            ‖planeS d (ω i).2.2.2.1‖ = 1 ∧ 0 < δ.g (planeS d (ω i).2.2.2.1)) ∧
          ∃ k ∈ K, k.1 = (ω i).2.1 ∧ pairNMinus s k = (ω i).2.2.1 ∧
            pairNPlus s k = (ω i).2.2.2.1 ∧ k.2.2.2.2 = (ω i).2.2.2.2 ∧
            ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N (ω i).2) := by
      rw [ae_all_iff]
      intro i
      have hf : ∀ᵐ x ∂((cpLaw δ j).prod (pairParamLawIso (planeS d) δ.π δ.ϑ δ.g)),
          (‖x.1.1‖ ≤ radIn j δ.ρC ∧ ‖x.1.2‖ ≤ radIn j δ.ρP) ∧
          ((0 < x.2.1 ∧ 0 < δ.π x.2.1 ∧ ‖x.2.2.1‖ = 1 ∧ 0 < δ.g x.2.2.1 ∧
            ‖planeS d x.2.2.2.1‖ = 1 ∧ 0 < δ.g (planeS d x.2.2.2.1)) ∧
          ∃ k ∈ K, k.1 = x.2.1 ∧ pairNMinus s k = x.2.2.1 ∧
            pairNPlus s k = x.2.2.2.1 ∧ k.2.2.2.2 = x.2.2.2.2 ∧
            ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N x.2) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cpLaw_ball δ j),
          Measure.quasiMeasurePreserving_snd.ae (ae_pairParamLaw_good_iso (planeS d) (δ := δ) hπs.continuous hπ0 hπI hcap),
          Measure.quasiMeasurePreserving_snd.ae (hspec lam hlam N hN1)] with x h1 h2 h3
        exact ⟨h1, h2, h3⟩
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => (cpLaw δ j).prod (pairParamLawIso (planeS d) δ.π δ.ϑ δ.g)) (i := i)).eventually hf
    filter_upwards [hcoord] with ω hω hall
    have hgood : ∀ i, ∃ k ∈ K, k.1 • pairNMinus s k ∈ pairUGood δ ∧
        k.1 • planeS d (pairNPlus s k) ∈ pairUGood δ ∧
        ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧ w 0 = pairCentral s lam N (ω i).2 := by
      intro i
      obtain ⟨-, ⟨hq1, hπq, hn1, hgn1, hn2, hgn2⟩, k, hk, hk1, hk2, hk3, -, hw⟩ := hω i
      refine ⟨k, hk, ?_, ?_, hw⟩
      · rw [hk1, hk2]; exact ⟨_, _, hq1, hπq, hn1, hgn1, Or.inl rfl⟩
      · rw [hk1, hk3]; exact ⟨_, _, hq1, hπq, hn2, hgn2, Or.inl rfl⟩
    have := hn (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => pairCentral s lam N (ω i).2)
      hall (fun i => (hω i).1) hgood
    exact ⟨fun jj => (this jj).1, fun jj => (this jj).2⟩

  unfold planeLaunch centralIso
  exact eqTwoLaw_ae_mem (planeS d) _ hEm.aemeasurable hEp.aemeasurable hT
    (by intro Z σ; constructor
        · intro h i; simpa using h (σ.symm i)
        · intro h i; exact h (σ i))
    (hcent.mono fun Z hZ => hZ.1) (hcent.mono fun Z hZ => hZ.2)

theorem planeLaunch_eq_symmLaw (hd : 4 ≤ d) {s lam : ℝ} (hs : 0 < s ∧ s < d) (hlam : 0 < lam)
    (δ : FailData d) (j n : ℕ) :
    planeLaunch hd δ s j lam n = symmLaw (failMixIso (planeS d) (by omega) δ s lam j n) := by
  let N := grpSize d * n
  set h := stepH δ.H N
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp := measurable_exactFlowAt (N := N) (Or.inl hs) hlam hh (right_mem_Icc.2 (by linarith))
  let μ : Measure (Config d N) := centralIso (planeS d) (by omega) δ s lam j n
  let fm : Config d N → Config d N := exactFlowAt (odeField s lam) (-h) h (-h)
  let fp : Config d N → Config d N := exactFlowAt (odeField s lam) (-h) h h
  change symmLaw (mixLaw (μ.map fm) (μ.map ((phaseMap (planeS d)) ∘ fp))) =
    symmLaw (mixLaw (μ.map fm) ((μ.map fp).map (phaseMap (planeS d))))
  have hmap : (μ.map fp).map (phaseMap (planeS d)) = μ.map ((phaseMap (planeS d)) ∘ fp) :=
    Measure.map_map (measurable_phaseMap' (planeS d)) hp
  rw [hmap]

theorem actual_plane_I3S (hd : 4 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d)) :
    let δ := data hd s g
    ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∀ᶠ n : ℕ in atTop,
      ∃ g' : Config d (grpSize d * n) → ℝ, Measurable g' ∧ (∃ C : ℝ, ∀ Z, g' Z ∈ Icc 0 C) ∧
        planeLaunch hd δ s j lam n =
          (prodLaw (failF δ s) (grpSize d * n)).withDensity fun Z => ENNReal.ofReal (g' Z) := by
  let δ := data hd s g
  dsimp only
  intro j lam hlam
  have hfc := plane_density_base hd hs hcap
  have hf : IsProbDensity (failF δ s) :=
    ⟨hfc.2.2.1, hfc.1.continuous.integrable_of_hasCompactSupport hfc.2.1, hfc.2.2.2⟩
  obtain ⟨b, hb, hevb⟩ := actual_plane_lower_carrier hd hs hcap j lam hlam
  obtain ⟨c₁, M, -, -, hev⟩ := exists_planeMix_le_pair hd hs.1 hs.2 hlam hcap j
  filter_upwards [hevb, hev] with n hn hK
  let C : ℝ := 2 * (((((1 : ℝ) / 2) ^ (n + 1))⁻¹) *
    (c₁ * (M * ((((grpSize d * n : ℕ) : ℝ) ^ (1 / s)) ^ d)) / 2 ^ (2 * d)) ^ n)
  have hdom : ∀ A : Set (Config d (grpSize d * n)), MeasurableSet A →
      failMixIso (planeS d) (by omega) δ s lam j n A ≤ ENNReal.ofReal C * volume A := by
    intro A hA
    simpa only [C,inter_univ] using hK.2 A hA
  refine exists_relDens_of_ae (K := C) hf hb (fun A hA => ?_) hn
  rw [planeLaunch_eq_symmLaw hd hs hlam]
  exact symmLaw_le_of_le hdom A hA

end KineticRiesz.Pro.CovPlane
