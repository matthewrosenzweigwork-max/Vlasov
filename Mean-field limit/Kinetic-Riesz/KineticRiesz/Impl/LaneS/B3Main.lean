module

public import KineticRiesz.Impl.LaneS.B3Fiber
public import KineticRiesz.Impl.LaneS.B3SphereLaw

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): the bounded density of the chart variables (assembly)

Source l.6713-6722. `B3Main` is the [B3] statement of REP_SPLIT c74a0b96 (Workers/D/shared/REP_SPLIT.lean.txt); its
body is a byte copy (by script, see Workers/S/probes/B3_ByteCompare.log). Choices: `K = kSet` of the supports with the
`b`-interval of `PairCompact.exists_Icc_zero`, `R = ρC + ρP`, `p₀ = pmin`, `c = 0`, and `M` from the block bound.
* (i): `b3_part_i` (B3Good);
* (ii): `b3_part_ii`: `P(T ∩ goodSet) ≤ P(T ∩ WB ∩ ThetaB⁻¹ Bset)`, `P = (pi μ).map Gpi`, a.e. parameters in `Q`,
  `Bset ⊆ split⁻¹ (Comb⁻¹ ·)`, the domination `dom_le` (B3Vol), the slice bound `prod_le_mul_iSup`, the fibres
  `fiber_sub` (B3Fiber), and the linear change of coordinates `exists_addHaar_preimage_eq` (D).
Uses no smallness of the `p`- or `u₀`-supports and not `2ρ₄ < r` (PRD-79).

Author S; reviewer B (route reviewer Q).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.PairInverse
  KineticRiesz.Impl.LaneD.PairMeas KineticRiesz.Impl.LaneD.Fiv5
open scoped ENNReal NNReal

variable {d : ℕ}

theorem restrDens_bdd (q : ℝ → ℝ) (r : ℝ) (hq : Continuous fun x : Pos d => q ‖x‖) :
    ∃ C : ℝ, ∀ x : Pos d, restrDens q r x ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Pos d) r).exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max M 0 / |∫ y in closedBall (0 : Pos d) r, q ‖y‖|, fun x => ?_⟩
  unfold restrDens
  set Z := ∫ y in closedBall (0 : Pos d) r, q ‖y‖ with hZ
  by_cases hx : x ∈ closedBall (0 : Pos d) r
  · rw [indicator_of_mem hx]
    have h1 : |q ‖x‖| ≤ max M 0 := by
      have := hM x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    calc q ‖x‖ / Z ≤ |q ‖x‖ / Z| := le_abs_self _
      _ = |q ‖x‖| / |Z| := abs_div _ _
      _ ≤ max M 0 / |Z| := div_le_div_of_nonneg_right h1 (abs_nonneg _)
  · rw [indicator_of_notMem hx]
    exact div_nonneg (le_max_right _ _) (abs_nonneg _)

theorem densLaw_le {f : Pos d → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C) :
    densLaw f ≤ C.toNNReal • (volume : Measure (Pos d)) := by
  rw [densLaw]
  calc (volume : Measure (Pos d)).withDensity (fun z => ENNReal.ofReal (f z))
      ≤ (volume : Measure (Pos d)).withDensity (fun _ => ((C.toNNReal : ℝ≥0) : ℝ≥0∞)) :=
        withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hf x))
    _ = C.toNNReal • (volume : Measure (Pos d)) := by rw [withDensity_const]; rfl

theorem finite_of_prod_univ {μ ν : Measure (Pos d)} [SFinite ν] (h : (μ.prod ν) univ = 1) :
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ μ univ * ν univ = 1 := by
  rw [← univ_prod_univ, Measure.prod_prod] at h
  have h1 : μ univ ≠ ⊤ := fun ht => by
    rw [ht] at h
    rcases eq_or_ne (ν univ) 0 with h0 | h0
    · rw [h0, mul_zero] at h; exact zero_ne_one h
    · rw [ENNReal.top_mul h0] at h; exact ENNReal.top_ne_one h
  have h2 : ν univ ≠ ⊤ := fun ht => by
    rw [ht] at h
    rcases eq_or_ne (μ univ) 0 with h0 | h0
    · rw [h0, zero_mul] at h; exact zero_ne_one h
    · rw [ENNReal.mul_top h0] at h; exact ENNReal.top_ne_one h
  exact ⟨⟨lt_top_iff_ne_top.2 h1⟩, ⟨lt_top_iff_ne_top.2 h2⟩, h⟩

theorem smul_mono_nnreal {X : Type*} [MeasurableSpace X] {c c' : ℝ≥0} (h : c ≤ c') (m : Measure X) :
    c • m ≤ c' • m :=
  Measure.le_iff'.2 fun s => by
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
      smul_eq_mul]
    gcongr

/-- **[B3] (ii)** with constants uniform in `n`, `σ`, `l`. -/
theorem b3_part_ii (hd : 2 ≤ d) {δ : FailData d} (hδ : IsFailData d 0 δ) {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk : 2 ≤ k) (j : ℕ) {a b : ℝ} (ha : 0 < a) (hKp : IsCompact (tsupport δ.π))
    (hKp0 : tsupport δ.π ⊆ Ioi 0) (hKu : IsCompact (tsupport δ.ϑ))
    (hae : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), q ∈ qParam 0 '' kSet d (tsupport δ.π) (tsupport δ.ϑ) a b)
    (δa : ℝ) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ hkn : k ≤ n, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ l : Fin n, k - 1 ≤ l.val →
      ∀ T : Set (Fin n → (Pos d × Pos d) × Config d (grpSize d)), MeasurableSet T →
        Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
            (T ∩ goodSet lam hd hk l σ (kSet d (tsupport δ.π) (tsupport δ.ϑ) a b) (δ.ρC + δ.ρP) δa) ≤
          ENNReal.ofReal (M * (n : ℝ) ^ (0 : ℕ)) *
            ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
              volume {x ∈ fiv5S hk l σ ρ pr (kSet d (tsupport δ.π) (tsupport δ.ϑ) a b) (δ.ρC + δ.ρP) δa |
                chartOmega lam hd l σ ρ pr (fiv5InE d k hk x) ∈ T} := by
  set K := kSet d (tsupport δ.π) (tsupport δ.ϑ) a b with hKdef
  set Q := qParam 0 '' K with hQdef
  set R := δ.ρC + δ.ρP with hRdef
  have hδ' := hδ
  obtain ⟨-, -, hCs, hPs, -, -, -, -, -, -, hpair, -⟩ := hδ'
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -, -⟩ := hcapd
  -- centre / boost laws
  set cC := densLaw (restrDens δ.rC ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC)) with hcC
  set cP := densLaw (restrDens δ.rP ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP)) with hcP
  have hcp : cpLaw δ j = cC.prod cP := cpLaw_eq_densLaw hδ j
  have hcpP := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
  have : SFinite cP := by rw [hcP, densLaw]; infer_instance
  obtain ⟨hCf, hPf, hCP1⟩ := finite_of_prod_univ (μ := cC) (ν := cP) (by rw [← hcp]; exact measure_univ)
  obtain ⟨C1, hC1⟩ := restrDens_bdd (d := d) δ.rC ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) hCs.continuous
  obtain ⟨C2, hC2⟩ := restrDens_bdd (d := d) δ.rP ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) hPs.continuous
  have hcCle : cC ≤ C1.toNNReal • volume := densLaw_le hC1
  have hcPle : cP ≤ C2.toNNReal • volume := densLaw_le hC2
  -- pair parameter law
  set pPL := pairParamLaw δ.π δ.ϑ δ.g with hpPL
  have hpP : IsProbabilityMeasure pPL :=
    KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  set θd := (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.ϑ x) with hθd
  have hθP : IsProbabilityMeasure θd := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_withDensity_ofReal _ hϑ0 hϑ1
  set ν0 := (tauS d).prod θd with hν0
  obtain ⟨Cp, hCp⟩ := map_pairParamLaw_le hd hδ (Or.inl rfl) (capRef d 1)
  obtain ⟨Cm, hCm⟩ := map_pairParamLaw_le hd hδ (Or.inr rfl) (capRef d (-1))
  set C0 : ℝ≥0 := Cp + Cm
  have h0σ : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      pPL.map (fun q => (wOf σ q, (nPP (capRef d σ) σ q, q.2.2.2))) ≤ C0 • (volume : Measure (Pos d)).prod ν0 := by
    rintro σ (rfl | rfl)
    · exact hCp.trans (smul_mono_nnreal le_self_add _)
    · exact hCm.trans (smul_mono_nnreal le_add_self _)
  set c1 := C1.toNNReal
  set c2 := C2.toNNReal
  set c : ℝ≥0 := max (max (c1 * c2 * C0) (c1 * c2)) (max c1 1) with hcdef
  have hc0 : c1 * c2 * C0 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hc1 : c1 * c2 ≤ c := le_max_of_le_left (le_max_right _ _)
  have hcl : c1 ≤ c := le_max_of_le_right (le_max_left _ _)
  have hc : 1 ≤ c := le_max_of_le_right (le_max_right _ _)
  -- masses
  have hν0f : ν0 univ ≠ ⊤ := measure_ne_top _ _
  have hcPf : cP univ ≠ ⊤ := measure_ne_top _ _
  set V : ℝ≥0 := max 1 (max (ν0 univ).toNNReal (cP univ).toNNReal) with hVdef
  have hV1 : (1 : ℝ≥0∞) ≤ V := ENNReal.one_le_coe_iff.2 (le_max_left _ _)
  have hVν : ν0 univ ≤ V := by
    rw [← ENNReal.coe_toNNReal hν0f]
    exact ENNReal.coe_le_coe.2 (le_max_of_le_right (le_max_left _ _))
  have hVp : pPL univ ≤ V := by rw [measure_univ (μ := pPL)]; exact hV1
  have hVl : cP univ * pPL univ ≤ V := by
    rw [measure_univ (μ := pPL), mul_one, ← ENNReal.coe_toNNReal hcPf]
    exact ENNReal.coe_le_coe.2 (le_max_of_le_right (le_max_right _ _))
  have hVg : cC univ * cP univ * pPL univ ≤ 1 := by rw [hCP1, measure_univ (μ := pPL), mul_one]
  -- coordinates
  have hH1 : ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hH2 : (Measure.pi fun _ : Fin (k - 1) =>
      (volume : Measure (Pos d)).prod (volume : Measure (Pos d))).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hHaar : (volF d k).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hS1 : SigmaFinite ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))) := inferInstance
  have hS2 : SigmaFinite (Measure.pi fun _ : Fin (k - 1) =>
      (volume : Measure (Pos d)).prod (volume : Measure (Pos d))) := inferInstance
  have hVsf : SFinite (volF d k) := by
    have : SigmaFinite (volF d k) := Measure.prod.instSigmaFinite
    infer_instance
  obtain ⟨cE, hcE⟩ := KineticRiesz.Impl.LaneD.Fiv5.exists_addHaar_preimage_eq (volF d k)
    (volume : Measure (Fin (2 * d * k) → ℝ)) (fiv5InE d k hk).symm
  refine ⟨((c ^ k * V ^ k * cE : ℝ≥0) : ℝ), ?_⟩
  intro n hkn σ hσ l hl T hT
  have hn : 1 ≤ n := by omega
  have hg2 : grpSize d = 2 := by simp [grpSize, hd]
  have hN : 1 ≤ grpSize d * n := by rw [hg2]; omega
  obtain ⟨ι, hιm, hι⟩ := exists_measurable_leftInv (d := d) hlam hN hKp hKp0 hKu ha (b := b)
  set e := capRef d σ with hedef
  set μ := (cC.prod cP).prod pPL with hμ
  set P0 := Measure.pi fun _ : Fin n => μ with hP0
  have hfP : Measurable (fP hd lam (grpSize d * n) Q) := measurable_fP hd hlam hN hKp hKp0 hKu (b := b) ha
  have hGm := measurable_Gpi (n := n) hd hfP
  -- the law of the group data
  have hint : internalLaw δ 0 lam (grpSize d * n) = pPL.map (fP hd lam (grpSize d * n) Q) := by
    have h1 : internalLaw δ 0 lam (grpSize d * n) = pPL.map (cenF hd lam (grpSize d * n)) := by
      simp only [internalLaw, dif_pos hd]; rfl
    rw [h1]
    refine Measure.map_congr ?_
    filter_upwards [hae] with q hq
    exact (fP_of_mem hd lam _ hq).symm
  have hlaw : Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n))) =
      P0.map (Gpi hd lam Q) := by
    have hpm := Measure.map_prod_map (cC.prod cP) pPL measurable_id hfP
    rw [Measure.map_id] at hpm
    rw [hint, hcp]
    have hpi : (Measure.pi fun _ : Fin n => (cC.prod cP).prod (pPL.map (fP hd lam (grpSize d * n) Q))) =
        Measure.pi fun _ : Fin n => μ.map (Prod.map id (fP hd lam (grpSize d * n) Q)) := by
      congr 1; funext _; exact hpm
    refine hpi.trans ?_
    rw [hP0, ← Measure.pi_map_pi (fun _ => (measurable_id.prodMap hfP).aemeasurable)]
    rfl
  -- a.e. parameters in `Q`
  have hAQ : ∀ᵐ A ∂P0, ∀ i, (A i).2 ∈ Q := by
    have h1 : ∀ᵐ x ∂μ, x.2 ∈ Q := Measure.quasiMeasurePreserving_snd.ae hae
    rw [ae_all_iff]
    intro i
    filter_upwards [Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i) h1] with A hA using hA
  -- measurable sets
  have hBm := measurableSet_Bset hkn hk l σ (isCompact_qSet (d := d) (b := b) hKp hKu ha).isClosed.measurableSet R δa
  have hS2 : MeasurableSet (WB hd lam n Q ∩ ThetaB hd ι ⁻¹' Bset hkn hk l σ Q R δa) :=
    (measurableSet_WB hd hlam hn hKp hKp0 hKu ha).inter ((measurable_ThetaB hd hιm) hBm)
  set Sx : Set (Fiv5In d k × (Fin n → GA d)) :=
    (fun p => Comb k l σ e p.1 p.2) ⁻¹' (Gpi hd lam Q ⁻¹' T ∩ Bset hkn hk l σ Q R δa) with hSx
  have hSxm : MeasurableSet Sx := (measurable_Comb k l σ e) ((hGm hT).inter hBm)
  set Split : (Fin n → GA d) → Fiv5In d k × (Fin n → GA d) :=
    fun A => (Jp hkn hk l (fun i => (psiB k l σ e i (A i)).1), fun i => (psiB k l σ e i (A i)).2) with hSplit
  have hSplitm : Measurable Split :=
    ((measurable_Jp hkn hk l).comp (measurable_pi_iff.2 fun i =>
      ((measurable_psiB k l σ e i).comp (measurable_pi_apply i)).fst)).prodMk
      (measurable_pi_iff.2 fun i => ((measurable_psiB k l σ e i).comp (measurable_pi_apply i)).snd)
  have hdom := dom_le hkn hk l hl e cC cP pPL ν0 hcCle hcPle (h0σ σ hσ) hc0 hc1 hcl hc
  have hmass := pi_nuB_univ_le hk l hl cC cP pPL ν0 hV1 hVν hVp hVl hVg
  -- the slices
  have hslice : ∀ y : Fin n → GA d, volF d k {z | (z, y) ∈ Sx} ≤ (cE : ℝ≥0∞) *
      ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
        volume {x ∈ fiv5S hk l σ ρ pr K R δa | chartOmega lam hd l σ ρ pr (fiv5InE d k hk x) ∈ T} := by
    intro y
    set Ay := {z : Fiv5In d k | z ∈ fiv5SIn hk l σ (rhoY K y) (prY (by omega) e a b y) K R δa ∧
      chartOmega lam hd l σ (rhoY K y) (prY (by omega) e a b y) z ∈ T} with hAy
    have hsub : {z | (z, y) ∈ Sx} ⊆ Ay := fun z hz =>
      fiber_sub hd hkn hk l hl hσ hKp0 T z y hz
    have hpre : (fiv5InE d k hk).symm ⁻¹' ((fiv5InE d k hk) ⁻¹' Ay) = Ay := by
      ext z; simp
    calc volF d k {z | (z, y) ∈ Sx} ≤ volF d k Ay := measure_mono hsub
      _ = (cE : ℝ≥0∞) * volume ((fiv5InE d k hk) ⁻¹' Ay) := by rw [← hcE, hpre]
      _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le (f := fun ρ pr => volume {x ∈ fiv5S hk l σ ρ pr K R δa |
          chartOmega lam hd l σ ρ pr (fiv5InE d k hk x) ∈ T}) (rhoY K y) (prY (by omega) e a b y) le_rfl
  set X := ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
    volume {x ∈ fiv5S hk l σ ρ pr K R δa | chartOmega lam hd l σ ρ pr (fiv5InE d k hk x) ∈ T} with hX
  -- the chain
  have hstep1 : Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
      (T ∩ goodSet lam hd hk l σ K R δa) ≤ P0 (Split ⁻¹' Sx) := by
    calc _ ≤ Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
          (T ∩ (WB hd lam n Q ∩ ThetaB hd ι ⁻¹' Bset hkn hk l σ Q R δa)) :=
          measure_mono (inter_subset_inter_right _
            (goodSet_subset hd hkn hk l hl hσ hKp0 hι R δa))
      _ = P0 (Gpi hd lam Q ⁻¹' (T ∩ (WB hd lam n Q ∩ ThetaB hd ι ⁻¹' Bset hkn hk l σ Q R δa))) := by
          rw [hlaw, Measure.map_apply hGm (hT.inter hS2)]
      _ ≤ P0 (Split ⁻¹' Sx) := by
          refine measure_mono_ae ?_
          filter_upwards [hAQ] with A hA hmem
          obtain ⟨hAT, -, hAB⟩ := hmem
          have hTh : ThetaB hd ι (Gpi hd lam Q A) = A := ThetaB_Gpi hd hι hA
          have hAB' : A ∈ Bset hkn hk l σ Q R δa := by
            have : ThetaB hd ι (Gpi hd lam Q A) ∈ Bset hkn hk l σ Q R δa := hAB
            rwa [hTh] at this
          show Comb k l σ e (Split A).1 (Split A).2 ∈ Gpi hd lam Q ⁻¹' T ∩ Bset hkn hk l σ Q R δa
          rw [hSplit]
          simp only
          rw [Comb_split hkn hk l hl hσ e hKp0 hAB']
          exact ⟨hAT, hAB'⟩
  calc _ ≤ P0 (Split ⁻¹' Sx) := hstep1
    _ = (P0.map Split) Sx := (Measure.map_apply hSplitm hSxm).symm
    _ ≤ (((c : ℝ≥0∞) ^ k) • (volF d k).prod (Measure.pi (nuB k l cC cP pPL ν0))) Sx := hdom Sx
    _ = ((c : ℝ≥0∞) ^ k) * (volF d k).prod (Measure.pi (nuB k l cC cP pPL ν0)) Sx := rfl
    _ ≤ ((c : ℝ≥0∞) ^ k) * (Measure.pi (nuB k l cC cP pPL ν0) univ *
          ⨆ y : Fin n → GA d, volF d k {z | (z, y) ∈ Sx}) := by
        gcongr
        exact prod_le_mul_iSup _ _ hSxm
    _ ≤ ((c : ℝ≥0∞) ^ k) * (((V : ℝ≥0∞) ^ k) * ((cE : ℝ≥0∞) * X)) := by
        gcongr
        exact iSup_le hslice
    _ = ENNReal.ofReal (((c ^ k * V ^ k * cE : ℝ≥0) : ℝ) * (n : ℝ) ^ (0 : ℕ)) * X := by
        rw [pow_zero, mul_one, ENNReal.ofReal_coe_nnreal]
        push_cast
        ring

/-- **[B3]** (REP_SPLIT c74a0b96, byte copy of the statement). -/
theorem B3Main (d : ℕ) (δ : FailData d) :
  ∀ hd : 2 ≤ d, IsFailData d 0 δ → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ j : ℕ,
  ∃ K : Set (PairParam d), ∃ R p₀ : ℝ, IsCompact K ∧ (∀ κ ∈ K, IsPairParamDomain 0 κ) ∧ 0 < p₀ ∧
  ∀ δa : ℝ, 0 < δa → ∃ M : ℝ, ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ hkn : k ≤ n, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    (∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n))),
      IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2) →
        ∃ w : Pos d, ‖‖w‖⁻¹ • w - capRef d σ‖ ≤ 1 / 2 ∧ p₀ ≤ ‖w‖ ∧
          ∀ l : Fin n, k - 1 ≤ l.val → δa < ‖(ω ⟨0, by omega⟩).1.1 - (ω l).1.1‖ →
            δa < |inner ℝ ((ω ⟨0, by omega⟩).1.1 - (ω l).1.1) w| → ω ∈ goodSet lam hd hk l σ K R δa) ∧
    ∀ l : Fin n, k - 1 ≤ l.val → ∀ T : Set (Fin n → (Pos d × Pos d) × Config d (grpSize d)), MeasurableSet T →
      Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
          (T ∩ goodSet lam hd hk l σ K R δa) ≤
        ENNReal.ofReal (M * (n : ℝ) ^ c) * ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
          volume {x ∈ fiv5S hk l σ ρ pr K R δa | chartOmega lam hd l σ ρ pr (fiv5InE d k hk x) ∈ T} := by
  intro hd hδ lam hlam k hk j
  obtain ⟨ε, a, b, pmin, ha, hpmin0, hε, hKp, hKp0, hKu, hpmin, hae⟩ := b3_data hd hδ
  refine ⟨kSet d (tsupport δ.π) (tsupport δ.ϑ) a b, δ.ρC + δ.ρP, pmin, isCompact_kSet hKp hKu a b,
    fun κ hκ => KineticRiesz.Impl.LaneD.PairI1M0.domain0 hKp0 ha hκ, hpmin0, ?_⟩
  intro δa hδa
  have haeQ : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g),
      q ∈ qParam 0 '' kSet d (tsupport δ.π) (tsupport δ.ϑ) a b := by
    filter_upwards [hae] with q hq
    exact hq.1
  obtain ⟨M, hM⟩ := b3_part_ii hd hδ hlam hk j ha hKp hKp0 hKu haeQ δa
  refine ⟨M, 0, Filter.Eventually.of_forall fun n hkn σ hσ => ⟨?_, fun l hl T hT => hM n hkn σ hσ l hl T hT⟩⟩
  exact b3_part_i hd hδ hlam hk j ha hε hKp hKp0 hKu hpmin hae δa hkn hσ

end KineticRiesz.Impl.LaneS.B3
