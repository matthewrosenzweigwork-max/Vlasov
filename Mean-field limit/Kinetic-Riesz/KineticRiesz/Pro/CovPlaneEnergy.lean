module
public import KineticRiesz.Pro.CovPlaneEntropy
public import KineticRiesz.Pro.CovPlaneEndpoint
public import KineticRiesz.LaneG.FailureNearFieldMean

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneD.PairCentralSpec
open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneC
open MeasureTheory Set Filter Topology Metric ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
variable {d : ℕ}

theorem lintegral_eqTwoLaw_centralMap (S : Pos d ≃ₗᵢ[ℝ] Pos d) {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {s lam H : ℝ}
    (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hlam : 0 < lam) (hH : 0 ≤ stepH H (m * n))
    (cp : Measure (Pos d × Pos d)) [IsProbabilityMeasure cp] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (φ φ' : Ξ → Config d m) (hφ' : Measurable φ')
    (hpi : Measure.pi (fun _ : Fin n => cp.prod (ν.map φ)) =
      Measure.pi (fun _ : Fin n => cp.prod (ν.map φ')))
    (hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cp.prod ν), ∀ i, φ' (ω i).2 = φ (ω i).2)
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (hAt : MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d m |
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)})
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X)
    {G : Config d (m * n) → ℝ≥0∞} (hG : Measurable G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (m * n))) (Z : Config d (m * n)), G (Z ∘ σ) = G Z)
    (hS : ∀ Z : Config d (m * n), G (fun i => (S (Z i).1, S (Z i).2)) = G Z) :
    ∫⁻ Z, G Z ∂(eqTwoLaw S (centralLaw cp (ν.map φ) allowed W)
        (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (-stepH H (m * n)))
        (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (stepH H (m * n)))) =
      (Measure.pi (fun _ : Fin n => cp.prod ν)
        {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)})⁻¹ *
      ∫⁻ ω in {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)},
        (2 : ℝ≥0∞)⁻¹ *
          (G (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (-stepH H (m * n))
              (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (φ (ω i).2)) 0)) +
           G (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (stepH H (m * n))
              (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (φ (ω i).2)) 0)))
        ∂(Measure.pi fun _ : Fin n => cp.prod ν) := by
  have hΦm : Measurable (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
      (-stepH H (m * n)) : Config d (m * n) → Config d (m * n)) :=
    KineticRiesz.Impl.LaneG.FailEnt.measurable_exactFlowAt hs' hlam hH ⟨le_rfl, by linarith⟩
  have hΦp : Measurable (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
      (stepH H (m * n)) : Config d (m * n) → Config d (m * n)) :=
    KineticRiesz.Impl.LaneG.FailEnt.measurable_exactFlowAt hs' hlam hH ⟨by linarith, le_rfl⟩
  set Φm := (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
      (-stepH H (m * n)) : Config d (m * n) → Config d (m * n)) with hΦmdef
  set Φp := (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
      (stepH H (m * n)) : Config d (m * n) → Config d (m * n)) with hΦpdef
  have hGm : Measurable fun Z => G (Φm Z) := hG.comp hΦm
  have hGp : Measurable fun Z => G (Φp Z) := hG.comp hΦp
  -- step 1: failLawGen → centralLaw
  have h1 : ∀ μ : Measure (Config d (m * n)),
      ∫⁻ Z, G Z ∂(eqTwoLaw S μ Φm Φp) = ∫⁻ Z, (2 : ℝ≥0∞)⁻¹ * (G (Φm Z) + G (Φp Z)) ∂μ := by
    intro μ
    unfold eqTwoLaw
    rw [lintegral_symmLaw hG hperm]
    unfold mixLaw
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_map hG hΦm,
      lintegral_map hG (show Measurable (fun Z i => (S (Φp Z i).1, S (Φp Z i).2)) from
        (measurable_phaseMap' S).comp hΦp)]
    simp only [hS, smul_eq_mul]
    rw [lintegral_const_mul _ (show Measurable fun Z => G (Φm Z) + G (Φp Z) from hGm.add hGp),
      lintegral_add_left hGm]
  -- step 2: the central law as a map of the parameter product law
  set μs := Measure.pi (fun _ : Fin n => cp.prod ν) with hμs
  set Ψ' : (Fin n → (Pos d × Pos d) × Ξ) → (Fin n → (Pos d × Pos d) × Config d m) :=
    fun ω i => ((ω i).1, φ' (ω i).2) with hΨ'def
  have hΨ' : Measurable Ψ' := by
    rw [hΨ'def]
    exact Measurable.of_eval fun i => (measurable_pi_apply i).fst.prodMk
      (hφ'.comp (measurable_pi_apply i).snd)
  have hmap : Measure.pi (fun _ : Fin n => cp.prod (ν.map φ')) = μs.map Ψ' := by
    have e1 : cp.prod (ν.map φ') = (cp.prod ν).map (Prod.map id φ') := by
      rw [← Measure.map_prod_map cp ν measurable_id hφ', Measure.map_id]
    have : IsProbabilityMeasure ((cp.prod ν).map (Prod.map id φ')) := inferInstance
    rw [e1]
    exact (Measure.pi_map_pi (fun _ => (measurable_id.prodMap hφ').aemeasurable)).symm
  have hGc := measurable_grpConfig_zero (n := n) W hW0
  set Gc := (fun ω : Fin n → (Pos d × Pos d) × Config d m =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) with hGcdef
  set At := {ω : Fin n → (Pos d × Pos d) × Config d m |
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hAtdef
  set As := {ω : Fin n → (Pos d × Pos d) × Ξ |
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hAsdef
  have hpre : Ψ' ⁻¹' At = As := rfl
  have hcen : centralLaw cp (ν.map φ) allowed W = ((μs As)⁻¹ • μs.restrict As).map (Gc ∘ Ψ') := by
    unfold centralLaw
    rw [hpi, hmap]
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_map hΨ' hAt, Measure.map_apply hΨ' hAt, hpre,
      Measure.map_smul _ hGc.aemeasurable, Measure.map_map hGc hΨ',
      Measure.map_smul _ (hGc.comp hΨ').aemeasurable]
  have hF : Measurable fun Z => (2 : ℝ≥0∞)⁻¹ * (G (Φm Z) + G (Φp Z)) :=
    measurable_const.mul (hGm.add hGp)
  rw [h1, hcen, lintegral_map hF (hGc.comp hΨ'), lintegral_smul_measure, smul_eq_mul]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun ω hω => ?_))
  simp only [Function.comp, hGcdef, hΨ'def, hω]

theorem nearField_functional_props_iso {N : ℕ} (s r L : ℝ) (S : Pos d ≃ₗᵢ[ℝ] Pos d) :
    Measurable (fun Z : Config d N => ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)) ∧
    (∀ (σ : Equiv.Perm (Fin N)) (Z : Config d N),
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          |rieszPotential s (((Z ∘ σ) p.1).1 - ((Z ∘ σ) p.2).1) -
            potTr s r L ((Z ∘ σ) p.1, (Z ∘ σ) p.2)|) =
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)) ∧
    (∀ Z : Config d N,
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          |rieszPotential s (S (Z p.1).1 - S (Z p.2).1) -
            potTr s r L ((S (Z p.1).1, S (Z p.1).2), (S (Z p.2).1, S (Z p.2).2))|) =
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)) := by
  refine ⟨?_, fun σ Z => ?_, fun Z => ?_⟩
  · refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_))
    have hp : Measurable fun Z : Config d N => (Z p.1, Z p.2) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (((measurable_rieszPotential_diff (d := d) s).comp hp).sub
      ((measurable_potTr (d := d) s r L).comp hp)).abs
  · congr 2
    exact sum_filter_lt_comp_perm
      (fun a b => |rieszPotential s ((Z a).1 - (Z b).1) - potTr s r L (Z a, Z b)|)
      (fun a b => by
        simp only [rieszPotential, potTr]
        rw [norm_sub_rev (Z a).1 (Z b).1]) σ
  · congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [rieszPotential, potTr, ← map_sub, LinearIsometryEquiv.norm_map]

theorem nearField_lintegral_plane_pos (hd₄ : 4 ≤ d) {s : ℝ} (hs' : 0 < s ∧ s < d)
    {g₀ : Pos d → ℝ} (hcap : IsSec5CapData (planeS d) g₀ kap (planeBand d kap) (bandGroup d))
    {lam : ℝ} (hlam : 0 < lam) :
    let δ := data hd₄ s g₀
    ∃ c : ℝ, 0 < c ∧ ∀ r L : ℝ, 0 < r → r ≤ 1 → 2 * r ≤ δ.R₀ → 2 * δ.ρC + 4 ≤ L → ∀ j : ℕ,
    ∀ᶠ n : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize d * n) × Fin (grpSize d * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)
          ∂(planeLaunch hd₄ δ s j lam n) ≤
        ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          (((grpSize d : ℕ) : ℝ) ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize d * n))| +
            n * (2 ^ s / s * ((d : ℝ) / (d - s) * (δ.C₀ * ((grpSize d * n : ℕ) : ℝ)) *
              (2 * r) ^ ((d : ℝ) - s) +
              δ.C₀ * Real.log (grpSize d * n : ℕ) * sepB δ.D (grpSize d * n) ^ (-s)))))) := by
  let δ := data hd₄ s g₀
  have hd : 2 ≤ d := by omega
  have hs := hs'.1
  have hsd := hs'.2
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := Or.inl ⟨hs, hsd⟩
  have hδ := isFailData_pairBundle hd (s := s) (Or.inl hs')
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := id hδ
  obtain ⟨hπs, hπ0, hπ1, hπcs, hπI, hϑs, hϑ0, hϑ1, hϑcs, -⟩ := hpair hd
  obtain ⟨K, hK, hKdom, hKae⟩ := pairCentral_compact_iso (planeS d) s δ hs.le
    hπs.continuous hπcs hπI hϑs.continuous hϑcs hcap
  obtain ⟨c, hc, hdet⟩ := nearField_endpoint_pair_pos hd hs hsd hδ hlam hK hKdom
  refine ⟨c, hc, fun r L hr hr1 hrR hL j => ?_⟩
  let ν := pairParamLawIso (planeS d) δ.π δ.ϑ δ.g
  have : IsProbabilityMeasure ν := isProbabilityMeasure_pairParamLawIso (planeS d) δ.π δ.ϑ δ.g
    hπ0 hπ1 hϑ0 hϑ1 hcap.2.2.2.2.1 hcap.2.2.2.2.2.2.1
  filter_upwards [hdet r L hr hr1 hrR hL, eventually_allowed_ne_zero (Or.inl hs') hδ j,
    eventually_ge_atTop 1] with n hn hA hn1
  obtain ⟨hGm, hGσ, hGS⟩ := nearField_functional_props_iso (N := grpSize d * n) s r L (planeS d)
  have hN1 : 1 ≤ grpSize d * n := by rw [grpSize_two hd]; omega
  set b : ℝ≥0∞ := ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          (((grpSize d : ℕ) : ℝ) ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize d * n))| +
            n * (2 ^ s / s * ((d : ℝ) / (d - s) * (δ.C₀ * ((grpSize d * n : ℕ) : ℝ)) *
              (2 * r) ^ ((d : ℝ) - s) +
              δ.C₀ * Real.log (grpSize d * n : ℕ) * sepB δ.D (grpSize d * n) ^ (-s)))))) with hb
  set μ := Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (ν)) with hμ
  have : IsProbabilityMeasure (cpLaw δ j) := by
    have hcp := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
    exact hcp
  have hAm := measurableSet_allowed_fst (Θ := ℝ × Pos d × Pos d × ℝ) hsr δ.D δ.ρC δ.ρP δ.C₀ δ.R₀
    δ.r δ.ρ₄ δ.c₄ (grpSize d) n
  have hA0 : μ {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄
      (grpSize d) n (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0 := hA ν
  have hgood : ∀ᵐ ω ∂μ, ∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧
      w 0 = pairCentral s lam (grpSize d * n) (ω i).2 := by
    rw [ae_all_iff]
    intro i
    have hg : ∀ᵐ q ∂ν, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧
        w 0 = pairCentral s lam (grpSize d * n) q :=
      (hKae lam hlam (grpSize d * n) hN1).mono fun q hq => by
        obtain ⟨k, hk, -, -, -, -, w, hw, he⟩ := hq
        exact ⟨k, hk, w, hw, he⟩
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (cpLaw δ j).prod ν) (i := i)).eventually
      (Measure.quasiMeasurePreserving_snd.ae hg)
  obtain ⟨_, -, -, hφ⟩ := pair_internal_data_iso (planeS d) δ hd hs hπs.continuous hπcs hπI
    hϑs.continuous hϑcs hcap
  let φ : ℝ × Pos d × Pos d × ℝ → Config d (grpSize d) :=
    fun q => castCfg (grpSize_two hd).symm (pairCentral s lam (grpSize d * n) q)
  have hφ' : AEMeasurable φ ν := (hφ lam hlam (grpSize d * n) hN1).2.2
  let φ' := hφ'.mk φ
  have hφeq : φ =ᵐ[ν] φ' := hφ'.ae_eq_mk
  have hemap : ν.map φ = ν.map φ' := Measure.map_congr hφeq
  have hae : ∀ᵐ ω ∂μ, ∀ i, φ' (ω i).2 = φ (ω i).2 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (cpLaw δ j).prod ν) (i := i)).eventually
      (Measure.quasiMeasurePreserving_snd.ae (hφeq.mono fun q hq => hq.symm))
  have hH : 0 ≤ stepH δ.H (grpSize d * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold planeLaunch centralIso internalLawIso
  rw [lintegral_eqTwoLaw_centralMap (planeS d) (Or.inl hs') hlam hH (cpLaw δ j) ν φ φ'
    hφ'.measurable_mk (by rw [hemap]) hae _
    (measurableSet_allowed_fst (Θ := Config d (grpSize d)) hsr _ _ _ _ _ _ _ _ _ _) _
    (groupOrbitOf_apply_zero s _) hGm hGσ hGS]
  refine (le_trans (mul_le_mul' le_rfl (lintegral_mono_ae (g := fun _ => b) ?_)) (le_of_eq ?_))
  · filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hAm] with ω hωg hωA
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (b + b) := by
          gcongr
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hn _ _ (fun i => (ω i).2) hωA hωg _ (Or.inl rfl) _ rfl) (by positivity))
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hn _ _ (fun i => (ω i).2) hωA hωg _ (Or.inr rfl) _ rfl) (by positivity))
      _ = b := by
          rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · rw [setLIntegral_const, mul_comm b, ← mul_assoc, ENNReal.inv_mul_cancel hA0 (measure_ne_top μ _),
      one_mul]

theorem nearField_small_plane (hd₄ : 4 ≤ d) {s : ℝ} (hs' : 0 < s ∧ s < d) {g₀ : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g₀ kap (planeBand d kap) (bandGroup d))
    {lam : ℝ} (hlam : 0 < lam) {θ : ℝ} (hθ : 0 < θ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let δ := data hd₄ s g₀
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ L : ℝ, 2 * δ.ρC + 4 ≤ L → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize d * n) × Fin (grpSize d * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)
          ∂(planeLaunch hd₄ δ s j lam n) ≤ ENNReal.ofReal θ := by
  let δ := data hd₄ s g₀
  have hd : 2 ≤ d := by omega
  have hs := hs'.1
  have hsd := hs'.2
  have hδ := isFailData_pairBundle hd (s := s) (Or.inl hs')
  have hg1 : 1 ≤ grpSize d := by simp [grpSize, hd]
  have hgN : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  set m : ℝ := ((grpSize d : ℕ) : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast hg1
  have hθ4 : 0 < θ / 4 := by positivity
  obtain ⟨hρC, -, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, -, hDH, -⟩ := id hδ
  have hR₀pos : 0 < δ.R₀ := by
    change 0 < (pairBundle d hd s).R₀
    linarith
  have hC₀δ : 0 < δ.C₀ := hC₀
  -- the within-group rate: `N⁻¹ |g_s(c h)| → 0`
  have hsH : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ =>
      m * ((((grpSize d * n : ℕ) : ℝ))⁻¹ * |gRad s (c * stepH δ.H (grpSize d * n))|)) atTop (𝓝 0) := by
    intro c hc
    have hHs : s * δ.H < 1 := by
      have h := (hDH hs).2.2
      rwa [lt_div_iff₀ hs, mul_comm] at h
    have := ((tendsto_inv_mul_gRad_stepH hs.le hc hHs).comp hgN).const_mul m
    simpa [Function.comp_def] using this
  obtain ⟨c, hc, hmain⟩ := nearField_lintegral_plane_pos hd₄ hs' hcap hlam
  have hDs : δ.D * s < 1 := by
    have h := lt_trans (hDH hs).2.1 (hDH hs).2.2
    rwa [lt_div_iff₀ hs] at h
  have hds : 0 < (d : ℝ) - s := by linarith
  set A : ℝ := 2 ^ s / s * ((d : ℝ) / (d - s) * δ.C₀ * m) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hcont : Tendsto (fun r : ℝ => A * (2 * r) ^ ((d : ℝ) - s)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => A * (2 * r) ^ ((d : ℝ) - s)) (𝓝 0) (𝓝 (A * (2 * 0) ^ ((d : ℝ) - s))) :=
      ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hds.le)).const_mul A
        |>.tendsto 0
    rw [mul_zero, Real.zero_rpow hds.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), A * (2 * r) ^ ((d : ℝ) - s) ∈ Set.Iic (θ / 2) ∧
      (r ≤ r₀ ∧ r ≤ 1 ∧ r ≤ δ.R₀ / 2) :=
    (hcont.eventually (Iic_mem_nhds (half_pos hθ))).and (nhdsWithin_le_nhds
      ((eventually_le_nhds hr₀).and ((eventually_le_nhds one_pos).and
        (eventually_le_nhds (half_pos hR₀pos)))))
  obtain ⟨r, ⟨hrA, hrr₀, hr1, hrR⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr : (0 : ℝ) < r := hr
  simp only [Set.mem_Iic] at hrA
  refine ⟨r, hr, hrr₀, fun L hL j => ?_⟩
  have hlogB : Tendsto (fun n : ℕ => 2 ^ s / s * δ.C₀ * m *
      ((((grpSize d * n : ℕ) : ℝ))⁻¹ * Real.log (grpSize d * n : ℕ) *
        sepB δ.D (grpSize d * n) ^ (-s))) atTop (𝓝 0) := by
    have := ((tendsto_inv_mul_log_mul_sepB_rpow (s := s) hDs).comp hgN).const_mul
      (2 ^ s / s * δ.C₀ * m)
    simpa [Function.comp_def] using this
  filter_upwards [hmain r L hr hr1 (by linarith) hL j, (hsH c hc).eventually (Iic_mem_nhds hθ4),
    hlogB.eventually (Iic_mem_nhds hθ4), eventually_ge_atTop 1] with n hn h1 h2 hn1
  refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN : (((grpSize d * n : ℕ) : ℝ)) = m * n := by rw [hmdef]; push_cast; ring
  have hA' : (2 * r) ^ ((d : ℝ) - s) * A ≤ θ / 2 := by rw [mul_comm]; exact hrA
  replace h1 : _ ≤ θ / 4 := h1
  replace h2 : _ ≤ θ / 4 := h2
  have e : (((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
      (m ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize d * n))| +
        n * (2 ^ s / s * ((d : ℝ) / (d - s) * (δ.C₀ * ((grpSize d * n : ℕ) : ℝ)) *
          (2 * r) ^ ((d : ℝ) - s) +
          δ.C₀ * Real.log (grpSize d * n : ℕ) * sepB δ.D (grpSize d * n) ^ (-s))))) =
      m * ((((grpSize d * n : ℕ) : ℝ))⁻¹ * |gRad s (c * stepH δ.H (grpSize d * n))|) +
      (2 * r) ^ ((d : ℝ) - s) * A +
      2 ^ s / s * δ.C₀ * m * ((((grpSize d * n : ℕ) : ℝ))⁻¹ * Real.log (grpSize d * n : ℕ) *
        sepB δ.D (grpSize d * n) ^ (-s)) := by
    rw [hA, hN]
    field_simp
    ring
  rw [e]
  linarith

theorem actual_plane_I5E (hd₄ : 4 ≤ d) {s : ℝ} (hs' : 0 < s ∧ s < d) {g₀ : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g₀ kap (planeBand d kap) (bandGroup d)) :
    let δ := data hd₄ s g₀
    (fun (d m : ℕ) (s : ℝ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∫⁻ Z, ENNReal.ofReal |(2 * ((m * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε ∧
    ∫⁻ Z, ENNReal.ofReal |(((m * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1) -
          ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε)
      d (grpSize d) s (failF δ s) (fun j lam n => planeLaunch hd₄ δ s j lam n) := by
  let δ := data hd₄ s g₀
  dsimp only
  intro lam hlam ε hε
  have hd : 2 ≤ d := by omega
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl hs'
  have hδ := isFailData_pairBundle hd (s := s) hs
  have hs0 : 0 ≤ s := hs'.1.le
  have hI4K := actual_plane_I4K hd₄ hs' hcap
  have hg1 : 1 ≤ grpSize d := by simp [grpSize, hd]
  have hgN : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  have hcc := plane_density_base hd₄ hs' hcap
  have hfP : IsProbDensity (failF δ s) :=
    ⟨hcc.2.2.1, hcc.1.continuous.integrable_of_hasCompactSupport hcc.2.1, hcc.2.2.2⟩
  have hfc := hcc.1.continuous
  have hfs := hcc.2.1
  have hfm : Measurable (failF δ s) := hfc.measurable
  have : IsProbabilityMeasure (densMeas (failF δ s)) := isProbabilityMeasure_densMeas hfP
  obtain ⟨R, hRsub⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : Phase d)
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hzero : ∀ z : Phase d, R' < ‖z‖ → failF δ s z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hRsub h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R 0]
  have hV : ∀ z : Phase d, R' < ‖z.2‖ → failF δ s z = 0 := fun z hz =>
    hzero z (lt_of_lt_of_le hz (norm_snd_le z))
  have hRx : ∀ z : Phase d, R' < ‖z.1‖ → failF δ s z = 0 := fun z hz =>
    hzero z (lt_of_lt_of_le hz (norm_fst_le z))
  obtain ⟨-, hPos, hNeg⟩ := vlasovEnergyFinite_of_cc hs hfP hfc hfs
  have hρC : 0 < δ.ρC := hδ.1
  set L : ℝ := 2 * R' + 2 * δ.ρC + 4 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨r₀, hr₀, hclose⟩ := exists_potTr_close (by omega : 1 ≤ d) (failF δ s) hfm hs0 hRx
    (by rw [hL]; linarith) hL0 hPos.ne hNeg.ne hε3
  obtain ⟨r, hr, hrr₀, hnear⟩ := nearField_small_plane hd₄ hs' hcap hlam hε3 (lt_min hr₀ one_pos)
  have hr1 : r ≤ 1 := hrr₀.trans (min_le_right _ _)
  have hrL : r ≤ L := by rw [hL]; linarith
  have hcl := hclose r hr (hrr₀.trans (min_le_left _ _))
  obtain ⟨x₁, hx₁, hrate₁⟩ := exists_rate_le (a := 6 * (R' ^ 2) ^ 2) (b := 9 * (2 * R' ^ 2 + 1) ^ 2)
    (c := R' ^ 2 / 2) hε
  obtain ⟨x₂, hx₂, hrate₂⟩ := exists_rate_le (a := 6 * (|gRad s r| + |gRad s L|) ^ 2)
    (b := 9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2) (c := 0) hε3
  set η : ℝ := min x₁ x₂ with hηdef
  have hη : 0 < η := lt_min hx₁ hx₂
  have h2 := hI4K lam hlam 2 (by norm_num) η hη
  have h4 := hI4K lam hlam 4 (by norm_num) η hη
  filter_upwards [h2, h4] with j hj2 hj4
  have hNt : Tendsto (fun n : ℕ => ((grpSize d * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hgN
  obtain ⟨c₁, M, -, -, hK⟩ := exists_planeMix_le_pair hd₄ hs'.1 hs'.2 hlam hcap j
  have hprob : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (planeLaunch hd₄ δ s j lam n) :=
    hK.mono fun n hn => by
      rw [planeLaunch_eq_symmLaw hd₄ hs' hlam]
      letI := hn.1
      exact isProbabilityMeasure_symmLaw _
  filter_upwards [hj2, hj4, hnear L (by rw [hL]; linarith) j,
    hprob,
    hgN.eventually (eventually_ge_atTop 4), hNt.eventually (eventually_ge_atTop η⁻¹)]
    with n hk2 hk4 hnf hP hN4 hNη
  have hsym : IsSymmetric (planeLaunch hd₄ δ s j lam n) := by
    rw [planeLaunch_eq_symmLaw hd₄ hs' hlam]
    exact isSymmetric_symmLaw _
  have hNpos : (0 : ℝ) < ((grpSize d * n : ℕ) : ℝ) := by
    have : 0 < grpSize d * n := by omega
    exact_mod_cast this
  have hNinv : (((grpSize d * n : ℕ) : ℝ))⁻¹ ≤ η := by
    rw [inv_le_comm₀ hNpos hη]; exact hNη
  have hη2 : 0 ≤ Real.sqrt (2 * η) := Real.sqrt_nonneg _
  constructor
  · refine (kinetic_mean_le_of_klDiv hN4 hsym (failF δ s) hfm hV hη.le (hk2 _) (hk4 _)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hb := hrate₁ η hη.le (min_le_left _ _)
    have e1 : 9 * (2 * R' ^ 2 + 1) ^ 2 / ((grpSize d * n : ℕ) : ℝ) =
        9 * (2 * R' ^ 2 + 1) ^ 2 * (((grpSize d * n : ℕ) : ℝ))⁻¹ := by rw [div_eq_mul_inv]
    have e2 : R' ^ 2 / (2 * ((grpSize d * n : ℕ) : ℝ)) =
        R' ^ 2 / 2 * (((grpSize d * n : ℕ) : ℝ))⁻¹ := by field_simp
    rw [e1, e2]
    refine le_trans ?_ hb
    gcongr
  · refine (interaction_mean_le_of_klDiv hN4 hsym (failF δ s) hs0 hr hrL hη.le (hk2 _) (hk4 _)
      _).trans ?_
    have hA : Real.sqrt (6 * (|gRad s r| + |gRad s L|) ^ 2 * Real.sqrt (2 * η) +
        9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2 / ((grpSize d * n : ℕ) : ℝ)) ≤ ε / 3 := by
      have hb := hrate₂ η hη.le (min_le_right _ _)
      rw [zero_mul, add_zero] at hb
      refine le_trans ?_ hb
      rw [div_eq_mul_inv]
      gcongr
    have hB : |((interactionPos s (failF δ s)).toReal - (interactionNeg s (failF δ s)).toReal) -
        ∫ x, potTr s r L x ∂((densMeas (failF δ s)).prod (densMeas (failF δ s)))| / 2 ≤ ε / 3 := by
      linarith [abs_nonneg (((interactionPos s (failF δ s)).toReal -
        (interactionNeg s (failF δ s)).toReal) -
        ∫ x, potTr s r L x ∂((densMeas (failF δ s)).prod (densMeas (failF δ s))))]
    calc _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hA) (ENNReal.ofReal_le_ofReal hB)) hnf
      _ = ENNReal.ofReal ε := by
          conv_rhs => rw [show ε = ε / 3 + ε / 3 + ε / 3 by ring]
          rw [ENNReal.ofReal_add (by positivity) hε3.le, ENNReal.ofReal_add hε3.le hε3.le]


end KineticRiesz.Pro.CovPlane
