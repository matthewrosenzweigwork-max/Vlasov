module
public import KineticRiesz.Pro.CovPlaneEndpoint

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

section
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)

theorem endpoint_pair_m_iso {m : ℕ} (hm : m = 2) (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0)
    {δ : FailData d} (hρC : 0 < δ.ρC) (hρP : 0 < δ.ρP) (hC₀ : 0 < δ.C₀) (hR₀ : 2 * δ.ρC < δ.R₀)
    (h4 : s = 0 → 0 < δ.ρ₄ ∧ 0 < δ.r ∧ δ.r + δ.ρ₄ < δ.ρC / 2 ∧ 0 < δ.c₄)
    (hDH : 0 < s → 1 / (d : ℝ) < δ.D ∧ δ.D < δ.H ∧ δ.H < 1 / s)
    (hDH0 : s = 0 → δ.D = 3 ∧ δ.H = 1000) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos d) (Y : Fin n → Config d 2),
      IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ m n Cc P →
      (∀ i, ‖Cc i‖ ≤ radIn j δ.ρC ∧ ‖P i‖ ≤ radIn j δ.ρP) →
      (∀ i, ∃ k ∈ K, k.1 • pairNMinus s k ∈ pairUGood δ ∧
        k.1 • S (pairNPlus s k) ∈ pairUGood δ ∧
        ∃ w, IsPairOrbit s lam (m * n) k w ∧ w 0 = Y i) →
      ∀ jj : Fin (m * n),
        exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n)) (-stepH δ.H (m * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (castCfg hm.symm (Y i))) 0)
            jj ∈ closedBall (0 : Pos d) (radOut j δ.ρC) ×ˢ
              cthickening (radOut j δ.ρP) (closure (pairUGood δ)) ∧
        ((S (exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n))
            (stepH δ.H (m * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (castCfg hm.symm (Y i))) 0)
            jj).1,
          S (exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n))
            (stepH δ.H (m * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (castCfg hm.symm (Y i))) 0)
            jj).2) : Phase d) ∈ closedBall (0 : Pos d) (radOut j δ.ρC) ×ˢ
              cthickening (radOut j δ.ρP) (closure (pairUGood δ)) := by
  subst hm
  filter_upwards [endpoint_pair_iso S hd hsr hρC hρP hC₀ hR₀ h4 hDH hDH0 hlam hK hKdom j (pairUGood δ)
    (fun u hu => neg_mem_pairUGood hu)] with n hn
  intro Cc P Y hall hCP hY jj
  simp only [castCfg_rfl]
  obtain ⟨⟨h1, u, hu, h2⟩, ⟨h3, u', hu', h4⟩⟩ := hn Cc P Y hall hCP hY jj
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_closedBall, dist_zero_right]; exact h1
  · exact mem_cthickening_of_dist_le _ u _ _ (subset_closure hu) (by rw [dist_eq_norm]; exact h2)
  · rw [mem_closedBall, dist_zero_right]; exact h3
  · exact mem_cthickening_of_dist_le _ u' _ _ (subset_closure hu') (by rw [dist_eq_norm]; exact h4)

/-- Parameter-level a.e. facts of the pair law: `p > 0`, `π p > 0`, unit caps with positive density. -/

theorem ae_pairParamLaw_good_iso {δ : FailData d}
    (hπs : Continuous δ.π) (hπ0 : ∀ x, 0 ≤ δ.π x) (hπI : tsupport δ.π ⊆ Ioi 0)
    {ε₀ : ℝ} {U : Set (Pos d)} {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)}
    (hcapd : IsSec5CapData S δ.g ε₀ U Gr) :
    ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), 0 < q.1 ∧ 0 < δ.π q.1 ∧ ‖q.2.1‖ = 1 ∧ 0 < δ.g q.2.1 ∧
      ‖S q.2.2.1‖ = 1 ∧ 0 < δ.g (S q.2.2.1) := by
  obtain ⟨hSinv, -, -, hgs, hg0, -⟩ := hcapd
  have hg : Continuous δ.g := hgs.continuous
  have hπm : Measurable fun x : ℝ => ENNReal.ofReal (δ.π x) :=
    ENNReal.measurable_ofReal.comp hπs.measurable
  have h1 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), 0 < q.1 ∧ δ.π q.1 ≠ 0 := by
    have h1' : ∀ᵐ x ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.π x)),
        0 < x ∧ δ.π x ≠ 0 := by
      have hπpos : ∀ᵐ x ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.π x)),
          0 < x := (ae_mem_tsupport hπs).mono fun x hx => hπI hx
      filter_upwards [hπpos,
        (ae_withDensity_iff (p := fun x => δ.π x ≠ 0) hπm).2 (Eventually.of_forall fun x hx => by
          intro h; exact hx (by simp [h]))] with x hx1 hx2 using ⟨hx1, hx2⟩
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_fst.ae h1'
  have h2 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), ‖q.2.1‖ = 1 ∧ δ.g q.2.1 ≠ 0 := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm hg.measurable))
  have h3 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g),
      ‖S.symm q.2.2.1‖ = 1 ∧ δ.g (S.symm q.2.2.1) ≠ 0 := by
    unfold pairParamLawIso
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm_iso S hg.measurable)))
  have hsymm : ∀ y : Pos d, S.symm y = S y := fun y => by
    conv_lhs => rw [← hSinv y]
    exact S.symm_apply_apply _
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  rw [hsymm] at hq3
  exact ⟨hq1.1, lt_of_le_of_ne (hπ0 _) (Ne.symm hq1.2), hq2.1,
    lt_of_le_of_ne (hg0 _) (Ne.symm hq2.2), hq3.1, lt_of_le_of_ne (hg0 _) (Ne.symm hq3.2)⟩

theorem pairCentralIso_aemeasurable (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d)
    {N : ℕ} (hN : 1 ≤ N) {ρ₀ : Phase d → ℝ}
    (hspec : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧
        k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q)
    (hψ : (pairParamLawIso S δ.π δ.ϑ δ.g).map
        (fun q => (((N : ℝ) ^ (1 / s)) • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z)) :
    AEMeasurable (pairCentral s lam N) (pairParamLawIso S δ.π δ.ϑ δ.g) := by
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  set P := pairParamLawIso S δ.π δ.ϑ δ.g with hPdef
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : NullSingletonClass (volume : Measure (Pos d)) := inferInstance
  have : NullSingletonClass (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  -- AEMeasurability of the rescaled central phase (else its law would be a Dirac)
  have hψm : AEMeasurable (fun q => (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) P := by
    by_contra hne
    by_cases hP : P = 0
    · exact hne (hP ▸ aemeasurable_zero_measure)
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hne hP] at hψ
      have h1 := congrArg (fun μ : Measure (Phase d) => μ {Classical.ofNonempty}) hψ
      rw [Measure.dirac_apply_of_mem (mem_singleton _),
        withDensity_absolutelyContinuous _ _ (measure_singleton _)] at h1
      exact one_ne_zero h1
  have hX0m : AEMeasurable (fun q => pairCentral s lam N q 0) P :=
    ((measurable_smulFst L⁻¹).comp_aemeasurable hψm).congr (ae_of_all _ fun q => by
      simp [smulFst, smul_smul, inv_mul_cancel₀ hL.ne'])
  have hanti : ∀ᵐ q ∂P, pairCentral s lam N q 1 = -pairCentral s lam N q 0 := by
    filter_upwards [hspec] with q hq
    obtain ⟨k, -, -, -, -, -, w, hw, hw0⟩ := hq
    obtain ⟨a1, a2⟩ := pair_antisymm hw 0
    rw [hw0] at a1 a2
    exact Prod.ext a1 a2
  have hpcm : AEMeasurable (pairCentral s lam N) P := by
    refine AEMeasurable.congr (f := fun q => ![pairCentral s lam N q 0, -pairCentral s lam N q 0])
      (AEMeasurable.of_eval fun i => ?_) ?_
    · fin_cases i
      · exact hX0m
      · exact hX0m.neg
    · filter_upwards [hanti] with q hq
      funext i
      fin_cases i <;> simp [hq]
  exact hpcm

end

theorem failF_pos_pair_iso (hd : 2 ≤ d) {s : ℝ} {δ : FailData d}
    (hrPs : Continuous fun x : Pos d => δ.rP ‖x‖)
    (hrCpos : ∀ x : Pos d, ‖x‖ < δ.ρC → 0 < δ.rC ‖x‖)
    (hrPpos : ∀ x : Pos d, ‖x‖ < δ.ρP → 0 < δ.rP ‖x‖)
    (hrP0 : ∀ x : Pos d, δ.ρP ≤ ‖x‖ → δ.rP ‖x‖ = 0)
    (hπc : Continuous δ.π) (hπ0 : ∀ x, 0 ≤ δ.π x) (hπcs : HasCompactSupport δ.π)
    (hgc : Continuous δ.g) (hg0 : ∀ x, 0 ≤ δ.g x)
    {x v u : Pos d} (hx : ‖x‖ < δ.ρC) (hu : u ∈ closure (pairUGood δ)) (hv : ‖v - u‖ < δ.ρP) :
    0 < failF δ s (x, v) := by
  have hrPc := hrPs
  -- a good velocity inside the open ball `B(v, ρP)`
  obtain ⟨u₀, hu₀b, hu₀⟩ := mem_closure_iff.1 hu (ball v δ.ρP) isOpen_ball
    (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hv)
  have hu₀0 : u₀ ≠ 0 := by
    obtain ⟨p, hp, -, hn⟩ := norm_of_mem_pairUGood hu₀
    intro h; rw [h, norm_zero] at hn; linarith
  set F : Pos d → ℝ := fun w => δ.rP ‖v - w‖ * pairVelDens δ.π δ.g w with hF
  have hFc : ContinuousAt F u₀ :=
    ((hrPc.comp (continuous_const.sub continuous_id)).continuousAt).mul
      (continuousAt_pairVelDens hπc hgc hu₀0)
  have hFpos : 0 < F u₀ := by
    refine mul_pos (hrPpos _ ?_) (pairVelDens_pos hπ0 hg0 hu₀)
    rw [mem_ball, dist_comm, dist_eq_norm] at hu₀b
    exact hu₀b
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hFc.eventually (lt_mem_nhds hFpos))
  -- integrability: bounded continuous factor times the integrable density of `U₋`
  have hπi : Integrable δ.π := hπc.integrable_of_hasCompactSupport hπcs
  have hvi : Integrable (pairVelDens δ.π δ.g) :=
    integrable_pairVelDens (by omega) hπc.measurable hπ0 hg0 hπi hgc
  have hrPcs : HasCompactSupport fun w : Pos d => δ.rP ‖w‖ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) δ.ρP) fun w hw => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hw
    exact hrP0 w hw.le
  obtain ⟨B, hB⟩ := hrPcs.exists_bound_of_continuous hrPc
  have hFi : Integrable F := by
    refine hvi.bdd_mul (c := B)
      ((hrPc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun w => hB (v - w))
  have hF0 : 0 ≤ F := fun w =>
    mul_nonneg (by
      by_cases h : ‖v - w‖ < δ.ρP
      · exact (hrPpos _ h).le
      · rw [hrP0 _ (not_lt.1 h)]) (pairVelDens_nonneg hπ0 hg0 w)
  have hint : 0 < ∫ w, F w := by
    rw [integral_pos_iff_support_of_nonneg hF0 hFi]
    refine lt_of_lt_of_le (measure_ball_pos volume u₀ hη) (measure_mono fun w hw => ?_)
    exact (hball w hw).ne'
  rw [failF_of_two_le δ s hd]
  exact mul_pos (hrCpos x hx) hint

theorem isCompact_closure_pairUGood_iso {δ : FailData d} (hπcs : HasCompactSupport δ.π) : IsCompact (closure (pairUGood δ)) := by
  obtain ⟨R, hR⟩ := hπcs.isCompact.isBounded.subset_closedBall 0
  refine isCompact_of_isClosed_isBounded isClosed_closure
    ((isBounded_closedBall (x := (0 : Pos d)) (r := R)).subset ?_)
  refine closure_minimal (fun u hu => ?_) isClosed_closedBall
  obtain ⟨p, -, hπ, hn⟩ := norm_of_mem_pairUGood hu
  have hp := hR (subset_tsupport _ (Function.mem_support.2 hπ.ne'))
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hp
  rw [mem_closedBall, dist_zero_right, hn]
  exact (le_abs_self p).trans hp

/-- The positivity compact set (l.6372-6378): a uniform lower bound for `f°` on
`{|x| ≤ r₁} × {v : |v - u| ≤ r₂, u ∈ closure (pairUGood δ)}` when `r₁ < ρC`, `r₂ < ρP`. -/
theorem exists_failF_lower_pair_iso {s : ℝ} {δ : FailData d}
    (hπcs : HasCompactSupport δ.π) (hcont : Continuous (failF δ s))
    (hpos : ∀ {x v u : Pos d}, ‖x‖ < δ.ρC → u ∈ closure (pairUGood δ) → ‖v - u‖ < δ.ρP →
      0 < failF δ s (x,v))
    {r₁ r₂ : ℝ} (h₁ : r₁ < δ.ρC) (h₂0 : 0 ≤ r₂) (h₂ : r₂ < δ.ρP) :
    ∃ b : ℝ, 0 < b ∧ ∀ x v u : Pos d, ‖x‖ ≤ r₁ → u ∈ closure (pairUGood δ) → ‖v - u‖ ≤ r₂ →
      b ≤ failF δ s (x, v) := by
  have hKU := isCompact_closure_pairUGood_iso hπcs
  set K : Set (Phase d) := closedBall (0 : Pos d) r₁ ×ˢ cthickening r₂ (closure (pairUGood δ))
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hKU.cthickening
  have hmem : ∀ x v u : Pos d, ‖x‖ ≤ r₁ → u ∈ closure (pairUGood δ) → ‖v - u‖ ≤ r₂ →
      ((x, v) : Phase d) ∈ K := fun x v u hx hu hv =>
    ⟨by rw [mem_closedBall, dist_zero_right]; exact hx,
      mem_cthickening_of_dist_le v u r₂ _ hu (by rw [dist_eq_norm]; exact hv)⟩
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun x v u hx hu hv => ?_⟩
    have := hmem x v u hx hu hv
    rw [hKe] at this
    exact absurd this (notMem_empty _)
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  refine ⟨failF δ s z₀, ?_, fun x v u hx hu hv => hmin (hmem x v u hx hu hv)⟩
  obtain ⟨hz1, hz2⟩ := hz₀
  rw [hKU.cthickening_eq_biUnion_closedBall h₂0] at hz2
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hz2
  rw [mem_closedBall, dist_eq_norm] at hzu
  rw [mem_closedBall, dist_zero_right] at hz1
  exact hpos (lt_of_le_of_lt hz1 h₁) hu (lt_of_le_of_lt hzu h₂)



end KineticRiesz.Pro.CovPlane
