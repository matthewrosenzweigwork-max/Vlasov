module

public import KineticRiesz.Impl.LaneH.GavgIdealSupp
public import KineticRiesz.Impl.LaneH.GavgMeanBranch
public import KineticRiesz.Impl.LaneH.GavgParams

/-! # Lane H checked helper: lem:gavg chain, node G7 (the mean), assembled
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
`gavg_mean`: the pointwise mean bound `E_{P_L} g(z) ≤ (1+ε) f°(z)` for every `z` (l.7787-7834), in the iterated
order `ε → η₀ → η → A₀ → A → L` of the anchor. The bound is stated for EVERY family `sol = (1/L) Σ comp_j` that
satisfies the eq:ideal clauses with some `ε_L → 0` (the `IdealMajorant` fields 2, 3, 5 and 6), so that the
assembly can use the `sol` that `IdealMajorant` provides. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem integral_p_le {μ : Measure (Pos d)} [IsProbabilityMeasure μ] {p : Pos d → ℝ}
    (hpc : Continuous p) (hpnn : ∀ y, 0 ≤ p y) {Mp : ℝ} (hpM : ∀ y, p y ≤ Mp) (v : Pos d) :
    0 ≤ ∫ y, p (v - y) ∂μ ∧ ∫ y, p (v - y) ∂μ ≤ Mp := by
  have hpint : Integrable (fun y => p (v - y)) μ :=
    (integrable_const Mp).mono' (hpc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hpnn _)]; exact hpM _)
  refine ⟨integral_nonneg fun y => hpnn _, ?_⟩
  calc ∫ y, p (v - y) ∂μ ≤ ∫ _y, Mp ∂μ := integral_mono hpint (integrable_const Mp) fun y => hpM _
    _ = Mp := by simp

theorem err_small {x W e : ℝ} (hW : 0 ≤ W) (hx : x ≤ e / (W + 1)) (hx0 : 0 ≤ x) :
    x * W ≤ e := by
  have h1 : x * (W + 1) ≤ e := by rwa [le_div_iff₀ (by linarith)] at hx
  nlinarith

theorem gavg_mean (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} {Uplus Uminus : Phase d → Pos d}
    (hG0 : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hM : ∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUp : TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)))
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)))
    (hUpm : AEMeasurable Uplus (densMeas (G 0))) (hUmi : Integrable Uminus (densMeas (G 0)))
    (hlaw : (densMeas (G 0)).map Uminus =
      (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)))
    {positiveKind : Bool} {c p : Pos d → ℝ} (hc : RadialKind positiveKind c)
    (hp : RadialKind positiveKind p) {D : ℝ} (hD : 1 / (d : ℝ) < D) {C₀ : ℝ → ℝ}
    (hC₀ : ∀ η, KineticRiesz.Impl.Deletion.delC₀ (etaBound positiveKind c η) d ≤ C₀ η) :
    ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ εL : ℕ → ℝ, Tendsto εL atTop (𝓝 0) →
        ∀ᶠ L : ℕ in atTop, ∀ (sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ)
          (comp : (Fin L → Pos d × Pos d) → Fin L → ℝ → Phase d → ℝ),
          let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
          let h : ℝ := A * ℓ
          let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
            (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
            (2 * restrictRadius positiveKind η + 1)
          Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
            sol q.1 q.2.1 q.2.2) →
          (∀ᵐ ϖ ∂π, ∀ t ∈ Icc (-h) h, ∀ z, sol ϖ t z = (1 / (L : ℝ)) * ∑ j, comp ϖ j t z) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d),
            |ℓ ^ d * comp ϖ j (u * ℓ) (ℓ • y, v) - G u (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)|
              ≤ εL L) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d), comp ϖ j (u * ℓ) (ℓ • y, v) ≠ 0 →
            ∃ w ∈ tsupport (G u),
              ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ εL L) →
          ∀ z, ∫⁻ ϖ, ENNReal.ofReal
              ((if ϖ.2 then (fun z => sol ϖ.1 h (swapPhase hd z)) else sol ϖ.1 (-h)) z)
              ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) ≤
            ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z) := by
  intro ε hε
  set ε₁ := min ε 1 with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  -- η₀ : the restriction normalizers
  have hZlim : Tendsto (fun η => 1 / (restrictNorm (restrictRadius positiveKind η) c *
      restrictNorm (restrictRadius positiveKind η) p)) (𝓝[>] 0) (𝓝 1) := by
    have := (hc.tendsto_norm.mul hp.tendsto_norm).inv₀ (by norm_num)
    simpa [one_div] using this
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), 1 / (restrictNorm (restrictRadius positiveKind η) c *
      restrictNorm (restrictRadius positiveKind η) p) ≤ 1 + ε₁ / 8 :=
    (hZlim.eventually (gt_mem_nhds (by linarith))).mono fun _ h => h.le
  obtain ⟨u0, hu0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨min u0 1, lt_min hu0 one_pos, min_le_right _ _, fun η hη0 hηlt => ?_⟩
  have hη1 : η < 1 := lt_of_lt_of_le hηlt (min_le_right _ _)
  have hZη : 1 / (restrictNorm (restrictRadius positiveKind η) c *
      restrictNorm (restrictRadius positiveKind η) p) ≤ 1 + ε₁ / 8 :=
    hsub ⟨hη0, lt_of_lt_of_le hηlt (min_le_left _ _)⟩
  set r := restrictRadius positiveKind η with hrdef
  have hr0 : 0 < r := hc.restrictRadius_pos hη0 hη1
  set Zc := restrictNorm r c
  set Zp := restrictNorm r p
  have hZc : 0 < Zc := restrictNorm_pos hc.1 hr0 (hc.pos_of_lt hη0)
  have hZp : 0 < Zp := restrictNorm_pos hp.1 hr0 (hp.pos_of_lt hη0)
  -- K_η and the lower bound m of f° on it
  obtain ⟨K, hK, hKpos, A₀, hA₀, hsupp⟩ :=
    ideal_support hd hs hG0 hG hM hUp hUm hUpm hUmi hlaw hc hp hη0 hη1
  have hG0m : Measurable (G 0) := hG0.1.continuous.measurable
  have hG0nn : ∀ z, 0 ≤ G 0 z := hG0.2.2.1
  have := isProbabilityMeasure_densMeas hG0.2.2
  have hUma : AEMeasurable Uminus (densMeas (G 0)) := hUmi.aemeasurable
  have : IsProbabilityMeasure ((densMeas (G 0)).map Uminus) :=
    (Measure.isProbabilityMeasure_map_iff hUma).2 inferInstance
  have : IsProbabilityMeasure ((densMeas (G 0)).map Uplus) :=
    (Measure.isProbabilityMeasure_map_iff hUpm).2 inferInstance
  obtain ⟨Mc, hMc⟩ := hc.bdd
  obtain ⟨Mp, hMp⟩ := hp.bdd
  have hMc0 : 0 ≤ Mc := (hc.1.1 0).trans (hMc 0)
  have hMp0 : 0 ≤ Mp := (hp.1.1 0).trans (hMp 0)
  obtain ⟨m, hm0, hmK⟩ := exists_pos_le_fCirc hG0m hG0nn hUma hc.continuous hp.continuous
    (C := Mp) (fun y => by rw [abs_of_nonneg (hp.1.1 y)]; exact hMp y) hK hKpos
  set ω0 := min 1 (ε₁ * m / 8 / (Mc + Mp + 1))
  have hω0 : 0 < ω0 := lt_min one_pos (by positivity)
  have hω1 : ω0 ≤ 1 := min_le_left _ _
  have hωM : ω0 * (Mc + Mp + 1) ≤ ε₁ * m / 8 := by
    have h := min_le_right 1 (ε₁ * m / 8 / (Mc + Mp + 1))
    rwa [le_div_iff₀ (by linarith)] at h
  -- A₀ : scattering
  obtain ⟨T1, hT1⟩ := eventually_atBot.1 (omega_p_eventually hp.uniformContinuous hUm hω0)
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 (omega_p_eventually hp.uniformContinuous hUp hω0)
  refine ⟨max A₀ (max (-T1) T2), lt_of_lt_of_le hA₀ (le_max_left _ _), fun A hA εL hεL => ?_⟩
  have hAA₀ : A₀ ≤ A := (le_max_left _ _).trans hA
  have hA1 : -A ≤ T1 := by have := (le_max_left _ _).trans ((le_max_right _ _).trans hA); linarith
  have hA2 : T2 ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
  have hA0 : 0 < A := by linarith
  have hS := hsupp A hAA₀ εL hεL
  -- constants for this A
  obtain ⟨Rm, hRm0, hRm⟩ := packet_tsupport_bdd hs hG0.2.1 hG (-A)
  obtain ⟨Rp, hRp0, hRp⟩ := packet_tsupport_bdd hs hG0.2.1 hG A
  set κ := A * r + max Rm Rp + 1
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨RΦ, hRΦ⟩ := isBounded_iff_forall_norm_le.1
    ((hG0.2.1.image (packet_flow_continuous hs hG (-A))).union
      (hG0.2.1.image (packet_flow_continuous hs hG A))).isBounded
  obtain ⟨RK, hRK⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  obtain ⟨ρ, hρ, hρc⟩ := omega_c_small hc.uniformContinuous hω0
  set Q := A * (RK + RΦ) + RΦ
  set Mη := etaBound positiveKind c η
  have hMη : ∀ y, restrictDensity r c y ≤ Mη := etaBound_spec hc η
  have hMη0 : 0 ≤ Mη := ((hc.isProbDens_restrict hη0 hη1).1 0).trans (hMη 0)
  set V := (volume (Metric.closedBall (0 : Pos d) 1)).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set W := Mη * κ ^ d * V
  have hW0 : 0 ≤ W := by positivity
  -- eventually in L
  have E2 := KineticRiesz.Impl.Deletion.paramLaw_map_firstK_le_of_le (by omega : 1 ≤ d)
    (restrictDensity r c) (restrictDensity r p) (hc.isProbDens_restrict hη0 hη1)
    (hp.isProbDens_restrict hη0 hη1) hMη D hD (2 * r + 1) (hC₀ η) 1
    (ε := ε₁ / 16) (by positivity)
  have E3 : ∀ᶠ L : ℕ in atTop, εL L ≤ min 1 (ε₁ * m / 8 / (W + 1)) :=
    (hεL.eventually (gt_mem_nhds (lt_min one_pos (by positivity)))).mono fun _ h => h.le
  have E4 : ∀ᶠ L : ℕ in atTop, (L : ℝ) ^ (-1 / s) * Q ≤ ρ := by
    have := (tendsto_ell hs.1).mul_const Q
    rw [zero_mul] at this
    exact (this.eventually (gt_mem_nhds hρ)).mono fun _ h => h.le
  filter_upwards [hS, E2, E3, E4, eventually_ge_atTop 1] with L hSL hdelL hεLL hQL hL
    sol comp ℓ h π hmeas hsum hclose hsupp6 z
  have hℓ : 0 < ℓ := ell_pos hL s
  set εm := max (εL L) 0
  have hεm0 : 0 ≤ εm := le_max_right _ _
  have hεm1 : εm ≤ 1 := max_le ((hεLL.trans (min_le_left _ _))) zero_le_one
  have hεmW : εm * W ≤ ε₁ * m / 8 := err_small hW0
    (max_le (hεLL.trans (min_le_right _ _)) (by positivity)) hεm0
  have hcηm : Measurable (restrictDensity r c) := measurable_restrictDensity hc.continuous r
  have hpηm : Measurable (restrictDensity r p) := measurable_restrictDensity hp.continuous r
  have hcle : ∀ x, restrictDensity r c x ≤ c x / Zc := restrictDensity_le_div hc.1.1 hZc
  have hple : ∀ x, restrictDensity r p x ≤ p x / Zp := restrictDensity_le_div hp.1.1 hZp
  have hball := ae_paramLaw_ball (L := L) r c p ((L : ℝ) ^ (-D)) (C₀ η) (2 * r + 1)
  have hsolm : ∀ t (ht : t ∈ Icc (-h) h) z, Measurable fun ϖ => sol ϖ t z := fun t ht z =>
    hmeas.comp (f := fun ϖ => (ϖ, ((⟨t, ht⟩ : Icc (-h) h), z))) (measurable_id.prodMk measurable_const)
  have hth : h ∈ Icc (-h) h := ⟨by simp only [h, neg_le_self_iff]; positivity, le_rfl⟩
  have hmh : -h ∈ Icc (-h) h := ⟨le_rfl, by simp only [h, neg_le_self_iff]; positivity⟩
  have hF : Measurable fun q : (Fin L → Pos d × Pos d) × Bool => ENNReal.ofReal
      ((if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h)) z) := by
    refine measurable_from_prod_countable_left fun b => ?_
    cases b
    · simpa using (hsolm (-h) hmh z).ennreal_ofReal
    · simpa using (hsolm h hth (swapPhase hd z)).ennreal_ofReal
  have : SFinite π := by
    have := sigmaFinite_densLaw (restrictDensity r c)
    have := sigmaFinite_densLaw (restrictDensity r p)
    show SFinite (ProbabilityTheory.cond _ _)
    unfold ProbabilityTheory.cond
    infer_instance
  rw [lintegral_prod_uniformBool π hF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hfnn : 0 ≤ fCirc c p (G 0) Uminus z := fCirc_nonneg hc.1.1 hp.1.1 hG0nn z
  -- the two branches
  have hS' := hSL _ _ _ sol comp hsum hsupp6
  have hmA : -A ∈ Icc (-A) A := ⟨le_rfl, by linarith⟩
  have hpA : A ∈ Icc (-A) A := ⟨by linarith, le_rfl⟩
  have hδ : ε₁ / 16 ≤ ε₁ / 8 := by linarith
  have hfin : (1 + ε₁) * fCirc c p (G 0) Uminus z ≤ (1 + ε) * fCirc c p (G 0) Uminus z :=
    mul_le_mul_of_nonneg_right (by linarith) hfnn
  have Bm : ∫⁻ ϖ, ENNReal.ofReal (sol ϖ (-h) z) ∂π ≤
      ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z) := by
    by_cases hz : z ∈ K
    swap
    · have h0 : ∫⁻ ϖ, ENNReal.ofReal (sol ϖ (-h) z) ∂π = 0 := by
        rw [lintegral_eq_zero_iff (hsolm (-h) hmh z).ennreal_ofReal]
        filter_upwards [hS'] with ϖ hϖ
        rw [Pi.zero_apply, image_eq_zero_of_notMem_tsupport (fun h' => hz (hϖ.1 h')),
          ENNReal.ofReal_zero]
      rw [h0]; exact bot_le
    have ht : -A * ℓ = -h := by simp only [h, neg_mul]
    rw [← ht]
    have hfz := fCirc_eq (c := c) hG0m hG0nn hUma hp.continuous z
    obtain ⟨hP0, hPM⟩ := integral_p_le (μ := (densMeas (G 0)).map Uminus) hp.continuous hp.1.1 hMp z.2
    refine (branch_bound hs hG0m hG0nn hG hA0 hmA hL hℓ hcηm (hp.isProbDens_restrict hη0 hη1) hpηm
      hZc hZp hcle hple hMη hMη0 (by positivity) (hdelL hL)
      (sol := fun ϖ => sol ϖ (-A * ℓ)) (comp := fun ϖ j => comp ϖ j (-A * ℓ)) hεm0 hκ0
      ?_ ?_ ?_ hUma hp.continuous hp.1.1 hMp z hω0.le ?_ ?_ hε₁ hε₁1 hZη hδ (hc.1.1 _)
      (herr_of (hMc _) hPM hω0.le hω1 hωM) hεmW (hfz ▸ hmK z hz)).trans ?_
    · filter_upwards [hsum] with ϖ hϖ z'
      exact hϖ _ (ht ▸ hmh) z'
    · filter_upwards [hclose] with ϖ hϖ j y v
      exact (hϖ j (-A) hmA y v).trans (le_max_left _ _)
    · filter_upwards [hsupp6, hball] with ϖ hϖ hb j z' hne
      have := comp_loc (u := -A) (ε := εm) hℓ (hRm) (hb j).2
        (fun y v hne' => by
          obtain ⟨w, hw, hwd⟩ := hϖ j (-A) hmA y v hne'
          exact ⟨w, hw, hwd.trans (le_max_left _ _)⟩) z' hne
      refine this.trans ?_
      rw [mul_comm κ ℓ]
      refine mul_le_mul_of_nonneg_left ?_ hℓ.le
      rw [abs_neg, abs_of_pos hA0]
      have : Rm ≤ max Rm Rp := le_max_left _ _
      linarith
    · intro w hw
      refine hρc z.1 _ ?_
      have hΦw : ‖Φ (-A) w‖ ≤ RΦ := hRΦ _ (Or.inl ⟨w, hw, rfl⟩)
      have h1 : ‖(Φ (-A) w).1‖ ≤ RΦ := (norm_fst_le _).trans hΦw
      have h2 : ‖(Φ (-A) w).2‖ ≤ RΦ := (norm_snd_le _).trans hΦw
      have hz2 : ‖z.2‖ ≤ RK := (norm_snd_le _).trans (hRK z hz)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
      refine le_trans ?_ hQL
      refine mul_le_mul_of_nonneg_left ?_ hℓ.le
      calc ‖(-A) • (z.2 - (Φ (-A) w).2) + (Φ (-A) w).1‖
          ≤ ‖(-A) • (z.2 - (Φ (-A) w).2)‖ + ‖(Φ (-A) w).1‖ := norm_add_le _ _
        _ ≤ A * (‖z.2‖ + ‖(Φ (-A) w).2‖) + ‖(Φ (-A) w).1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hA0]
            gcongr
            exact norm_sub_le _ _
        _ ≤ Q := by simp only [Q]; gcongr
    · intro w hw
      exact hT1 (-A) hA1 w hw z.2
    · rw [← hfz]; exact ENNReal.ofReal_le_ofReal hfin
  have Bp : ∫⁻ ϖ, ENNReal.ofReal (sol ϖ h (swapPhase hd z)) ∂π ≤
      ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z) := by
    by_cases hz : z ∈ K
    swap
    · have h0 : ∫⁻ ϖ, ENNReal.ofReal (sol ϖ h (swapPhase hd z)) ∂π = 0 := by
        rw [lintegral_eq_zero_iff (hsolm h hth _).ennreal_ofReal]
        filter_upwards [hS'] with ϖ hϖ
        rw [Pi.zero_apply, image_eq_zero_of_notMem_tsupport (f := fun z => sol ϖ h (swapPhase hd z))
          (fun h' => hz (hϖ.2 h')), ENNReal.ofReal_zero]
      rw [h0]; exact bot_le
    have hSw := swapFirstTwo_isometry hd
    set z' := swapPhase hd z
    have hz'1 : z'.1 = swapFirstTwo hd z.1 := rfl
    have hz'2 : z'.2 = swapFirstTwo hd z.2 := rfl
    have hfz : c z'.1 * ∫ y, p (z'.2 - y) ∂((densMeas (G 0)).map Uplus) =
        fCirc c p (G 0) Uminus z := by
      rw [← integral_G0_eq_map hG0m hG0nn hUpm hp.continuous, hz'1, hz'2]
      exact fCirc_swap hd hG0m hG0nn hUma hUpm hlaw hc.2.1 hp.2.1 hp.continuous z.1 z.2
    obtain ⟨hP0, hPM⟩ := integral_p_le (μ := (densMeas (G 0)).map Uplus) hp.continuous hp.1.1 hMp z'.2
    refine (branch_bound hs hG0m hG0nn hG hA0 hpA hL hℓ hcηm (hp.isProbDens_restrict hη0 hη1) hpηm
      hZc hZp hcle hple hMη hMη0 (by positivity) (hdelL hL)
      (sol := fun ϖ => sol ϖ (A * ℓ)) (comp := fun ϖ j => comp ϖ j (A * ℓ)) hεm0 hκ0
      ?_ ?_ ?_ hUpm hp.continuous hp.1.1 hMp z' hω0.le ?_ ?_ hε₁ hε₁1 hZη hδ (hc.1.1 _)
      (herr_of (hMc _) hPM hω0.le hω1 hωM) hεmW (hfz ▸ hmK z hz)).trans ?_
    · filter_upwards [hsum] with ϖ hϖ z''
      exact hϖ _ hth z''
    · filter_upwards [hclose] with ϖ hϖ j y v
      exact (hϖ j A hpA y v).trans (le_max_left _ _)
    · filter_upwards [hsupp6, hball] with ϖ hϖ hb j z'' hne
      have := comp_loc (u := A) (ε := εm) hℓ (hRp) (hb j).2
        (fun y v hne' => by
          obtain ⟨w, hw, hwd⟩ := hϖ j A hpA y v hne'
          exact ⟨w, hw, hwd.trans (le_max_left _ _)⟩) z'' hne
      refine this.trans ?_
      rw [mul_comm κ ℓ]
      refine mul_le_mul_of_nonneg_left ?_ hℓ.le
      rw [abs_of_pos hA0]
      have : Rp ≤ max Rm Rp := le_max_right _ _
      linarith
    · intro w hw
      refine hρc z'.1 _ ?_
      have hΦw : ‖Φ A w‖ ≤ RΦ := hRΦ _ (Or.inr ⟨w, hw, rfl⟩)
      have h1 : ‖(Φ A w).1‖ ≤ RΦ := (norm_fst_le _).trans hΦw
      have h2 : ‖(Φ A w).2‖ ≤ RΦ := (norm_snd_le _).trans hΦw
      have hz2 : ‖z'.2‖ ≤ RK := by
        rw [hz'2, hSw.1]; exact (norm_snd_le _).trans (hRK z hz)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
      refine le_trans ?_ hQL
      refine mul_le_mul_of_nonneg_left ?_ hℓ.le
      calc ‖A • (z'.2 - (Φ A w).2) + (Φ A w).1‖
          ≤ ‖A • (z'.2 - (Φ A w).2)‖ + ‖(Φ A w).1‖ := norm_add_le _ _
        _ ≤ A * (‖z'.2‖ + ‖(Φ A w).2‖) + ‖(Φ A w).1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA0]
            gcongr
            exact norm_sub_le _ _
        _ ≤ Q := by simp only [Q]; gcongr
    · intro w hw
      exact hT2 A hA2 w hw z'.2
    · rw [hfz]; exact ENNReal.ofReal_le_ofReal hfin
  calc 2⁻¹ * (∫⁻ ϖ, ENNReal.ofReal (sol ϖ h (swapPhase hd z)) ∂π +
        ∫⁻ ϖ, ENNReal.ofReal (sol ϖ (-h) z) ∂π)
      ≤ 2⁻¹ * (ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z) +
        ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z)) := by gcongr
    _ = ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z) := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]

end KineticRiesz.Impl.LaneH
