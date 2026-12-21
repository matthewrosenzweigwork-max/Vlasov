module

public import KineticRiesz.Impl.LaneH.GavgPotThm
public import KineticRiesz.Impl.LaneH.GavgKin
public import KineticRiesz.Impl.LaneH.GavgMeanThm
public import KineticRiesz.Impl.LaneH.GavgBlockThm

/-! # Lane H checked helper: lem:gavg chain, nodes G9+G10 (energy in mean), assembled
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `iter_and`: two statements in the iterated order `η ↓ 0, A → ∞, ε_L → 0, L → ∞` hold jointly;
* `isProbDensity_avg`, `isProbDensity_swap`: the branch densities are probability densities on the eq:ideal event;
* `gavg_kin` (G9): `E_{PL} |K(g) - K(f°)| ≤ ε` (kinetic part: G7 mean at `δ' = 1`, G8 at `k = 2`, Pinsker, tail);
* `interactionNeg_eq_zero`, `enorm_vlasovEnergy_sub_le`, `gavg_energy`: `E_{PL} |H(g) - H(f°)| ≤ ε`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem iter_and {S T : ℝ → ℝ → (ℕ → ℝ) → ℕ → Prop}
    (h1 : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ εL : ℕ → ℝ, Tendsto εL atTop (𝓝 0) →
        ∀ᶠ L : ℕ in atTop, S η A εL L)
    (h2 : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ εL : ℕ → ℝ, Tendsto εL atTop (𝓝 0) →
        ∀ᶠ L : ℕ in atTop, T η A εL L) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ εL : ℕ → ℝ, Tendsto εL atTop (𝓝 0) →
        ∀ᶠ L : ℕ in atTop, S η A εL L ∧ T η A εL L := by
  obtain ⟨a, ha0, ha1, ha⟩ := h1
  obtain ⟨b, hb0, hb1, hb⟩ := h2
  refine ⟨min a b, lt_min ha0 hb0, (min_le_left _ _).trans ha1, fun η hη0 hη => ?_⟩
  obtain ⟨A₁, hA₁, hA⟩ := ha η hη0 (lt_of_lt_of_le hη (min_le_left _ _))
  obtain ⟨A₂, hA₂, hB⟩ := hb η hη0 (lt_of_lt_of_le hη (min_le_right _ _))
  refine ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), fun A hA' εL hεL => ?_⟩
  exact (hA A ((le_max_left _ _).trans hA') εL hεL).and (hB A ((le_max_right _ _).trans hA') εL hεL)

theorem isProbDensity_avg {L : ℕ} (hL : 1 ≤ L) {f : Phase d → ℝ} {comp : Fin L → Phase d → ℝ}
    (hsum : ∀ z, f z = (1 / (L : ℝ)) * ∑ j, comp j z) (hP : ∀ j, IsProbDensity (comp j)) :
    IsProbDensity f := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hfe : f = fun z => (1 / (L : ℝ)) * ∑ j, comp j z := funext hsum
  have hint : Integrable (fun z => ∑ j, comp j z) := integrable_finsetSum _ fun j _ => (hP j).2.1
  refine ⟨fun z => ?_, ?_, ?_⟩
  · rw [hsum]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (hP j).1 z)
  · rw [hfe]; exact hint.const_mul _
  · rw [hfe, integral_const_mul, integral_finsetSum _ fun j _ => (hP j).2.1]
    simp only [fun j => (hP j).2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp

theorem isProbDensity_swap (hd : 2 ≤ d) {f : Phase d → ℝ} (hf : IsProbDensity f) :
    IsProbDensity (fun z => f (swapPhase hd z)) := by
  have hSw := swapFirstTwo_isometry hd
  have hSc : Continuous (swapPhase hd) :=
    (hSw.2.2.2.comp continuous_fst).prodMk (hSw.2.2.2.comp continuous_snd)
  have hSS : ∀ z, swapPhase hd (swapPhase hd z) = z := fun z => by
    simp only [swapPhase, hSw.2.2.1]
  let e : Phase d ≃ₜ Phase d :=
    { toFun := swapPhase hd, invFun := swapPhase hd, left_inv := hSS, right_inv := hSS,
      continuous_toFun := hSc, continuous_invFun := hSc }
  have hmp := swapPhase_measurePreserving hd
  refine ⟨fun z => hf.1 _, ?_, ?_⟩
  · exact (hmp.integrable_comp_emb e.measurableEmbedding).2 hf.2.1
  · rw [← hf.2.2]; exact hmp.integral_comp e.measurableEmbedding f

theorem interactionNeg_eq_zero (hs : 0 < s) (f : Phase d → ℝ) : interactionNeg s f = 0 := by
  unfold interactionNeg
  have h0 : ∀ q : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (q.1 - q.2)) *
      spatialDensityL f q.1 * spatialDensityL f q.2 = 0 := fun q => by
    rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 (rieszPotential_nonneg_of_pos hs _)), zero_mul,
      zero_mul]
  simp only [h0, lintegral_zero]

theorem enorm_vlasovEnergy_sub_le (hs : 0 < s) (f₁ f₂ : Phase d → ℝ) :
    ‖vlasovEnergy s f₁ - vlasovEnergy s f₂‖ₑ ≤
      ‖(kineticPart f₁).toReal - (kineticPart f₂).toReal‖ₑ +
        ‖(interactionPos s f₁).toReal - (interactionPos s f₂).toReal‖ₑ := by
  unfold vlasovEnergy
  rw [interactionNeg_eq_zero hs, interactionNeg_eq_zero hs]
  simp only [Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ((kineticPart f₁).toReal + ((interactionPos s f₁).toReal - (0 : ℝ≥0∞).toReal)) / 2 -
      ((kineticPart f₂).toReal + ((interactionPos s f₂).toReal - (0 : ℝ≥0∞).toReal)) / 2 =
      (((kineticPart f₁).toReal - (kineticPart f₂).toReal) +
        ((interactionPos s f₁).toReal - (interactionPos s f₂).toReal)) / 2 := by
    simp only [ENNReal.toReal_zero, sub_zero]; ring
  rw [e, abs_div, abs_two]
  have := abs_add_le ((kineticPart f₁).toReal - (kineticPart f₂).toReal)
    ((interactionPos s f₁).toReal - (interactionPos s f₂).toReal)
  have h0 : 0 ≤ |(kineticPart f₁).toReal - (kineticPart f₂).toReal| +
      |(interactionPos s f₁).toReal - (interactionPos s f₂).toReal| := by positivity
  linarith

theorem gavg_kin (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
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
    (hp : RadialKind positiveKind p) {D : ℝ} (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) {C₀ : ℝ → ℝ}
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
          IsProbabilityMeasure π →
          Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
            sol q.1 q.2.1 q.2.2) →
          (∀ᵐ ϖ ∂π, ∀ t ∈ Icc (-h) h, ∀ z, sol ϖ t z = (1 / (L : ℝ)) * ∑ j, comp ϖ j t z) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ t ∈ Icc (-h) h, IsProbDensity (comp ϖ j t)) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d),
            |ℓ ^ d * comp ϖ j (u * ℓ) (ℓ • y, v) - G u (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)|
              ≤ εL L) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d), comp ϖ j (u * ℓ) (ℓ • y, v) ≠ 0 →
            ∃ w ∈ tsupport (G u),
              ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ εL L) →
          ∫⁻ q, ‖(kineticPart
              ((if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h)))).toReal -
              (kineticPart (fCirc c p (G 0) Uminus)).toReal‖ₑ
              ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hG0m : Measurable (G 0) := hG0.1.continuous.measurable
  have hG0nn : ∀ z, 0 ≤ G 0 z := hG0.2.2.1
  have := isProbabilityMeasure_densMeas hG0.2.2
  have hUma : AEMeasurable Uminus (densMeas (G 0)) := hUmi.aemeasurable
  have : IsProbabilityMeasure ((densMeas (G 0)).map Uminus) :=
    (Measure.isProbabilityMeasure_map_iff hUma).2 inferInstance
  obtain ⟨Mp, hMp⟩ := hp.bdd
  have hfm : Measurable (fCirc c p (G 0) Uminus) :=
    (continuous_fCirc hG0m hG0nn hUma hc.continuous hp.continuous (C := Mp)
      (fun y => by rw [abs_of_nonneg (hp.1.1 y)]; exact hMp y)).measurable
  have hfP : IsProbDensity (fCirc c p (G 0) Uminus) :=
    isProbDensity_fCirc hG0m hG0nn hUma hc.1 hp.1 hp.continuous
  have := isProbabilityMeasure_densMeas hfP
  obtain ⟨M, hMM⟩ := hM
  have hfin : VlasovEnergyFinite s (fCirc c p (G 0) Uminus) :=
    vlasovEnergyFinite_fCirc (by omega) hs.1 hs.2 hc hp hG0.2.2 hG0m hUma
      (norm_Uminus_le_of_ne_zero hMM hUm)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((tendsto_tail hfm hfin.1).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ε / 8))))
  set R := max R₁ 1
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT := (hR₁ R (le_max_left _ _)).le
  set a := ε / 2
  have ha : 0 < a := by positivity
  set δ := a ^ 4 / (8 * R ^ 4)
  have hδ0 : 0 < δ := by positivity
  have hδ : R ^ 4 * δ ≤ a ^ 4 / 8 := le_of_eq (by simp only [δ]; field_simp)
  obtain ⟨η₀, hη₀, hη₀1, hη⟩ := iter_and
    (gavg_mean hd hs hG0 hG ⟨M, hMM⟩ hUp hUm hUpm hUmi hlaw hc hp hD hC₀ 1 one_pos)
    (gavg_block hd hs hG0 hG ⟨M, hMM⟩ hUp hUm hUpm hUmi hlaw hc hp hD hDs hC₀ 2 δ hδ0)
  refine ⟨η₀, hη₀, hη₀1, fun η hη0 hηlt => ?_⟩
  obtain ⟨A₀, hA₀, hA⟩ := hη η hη0 hηlt
  refine ⟨A₀, hA₀, fun A hA' εL hεL => ?_⟩
  filter_upwards [hA A hA' εL hεL, eventually_ge_atTop 1] with L hL hL1
  intro sol comp ℓ h π hπ hmeas hsum hprob hclose hsupp
  have hmean := hL.1 sol comp hmeas hsum hclose hsupp
  have hkl := hL.2 sol comp hπ hmeas hsum hprob hclose hsupp
  have hh0 : 0 ≤ h := by
    have : 0 < ℓ := ell_pos hL1 s
    simp only [h]; nlinarith [hA₀, hA']
  have hgm := measurable_g_joint hd hh0 hmeas
  have := hπ
  have hgP : ∀ᵐ q ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))),
      IsProbabilityMeasure (densMeas
        ((if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h)))) := by
    refine ae_prodBool π ?_
    filter_upwards [hsum, hprob] with ϖ h1 h2 b
    have hth : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
    have hmh : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
    cases b
    · exact isProbabilityMeasure_densMeas
        (isProbDensity_avg hL1 (h1 _ hmh) fun j => h2 j _ hmh)
    · exact isProbabilityMeasure_densMeas
        (isProbDensity_swap hd (isProbDensity_avg hL1 (h1 _ hth) fun j => h2 j _ hth))
  have hmean' : ∀ z, ∫⁻ q, ENNReal.ofReal
      ((if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h)) z)
      ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) ≤
      ENNReal.ofReal ((1 + 1) * fCirc c p (G 0) Uminus z) := hmean
  have hK := kin_mean_le (P := π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool)))
    (g := fun q => (if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h)))
    hgm hgP hfm hR0 ha hδ0.le hδ zero_le_one hmean' hkl
  refine hK.trans ?_
  have h3 : ENNReal.ofReal (1 + 1) + 1 = ENNReal.ofReal 3 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) zero_le_one]; norm_num
  rw [h3]
  calc ENNReal.ofReal a + ENNReal.ofReal 3 * ∫⁻ z, ENNReal.ofReal (tR R z) ∂densMeas (fCirc c p (G 0) Uminus)
      ≤ ENNReal.ofReal a + ENNReal.ofReal 3 * ENNReal.ofReal (ε / 8) := by gcongr
    _ = ENNReal.ofReal (a + 3 * (ε / 8)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add ha.le (by positivity)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by simp only [a]; linarith)

theorem gavg_energy (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} {Uplus Uminus : Phase d → Pos d}
    (hG0 : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hρ : ∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ)))
    (hM : ∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUp : TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)))
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)))
    (hUpm : AEMeasurable Uplus (densMeas (G 0))) (hUmi : Integrable Uminus (densMeas (G 0)))
    (hlaw : (densMeas (G 0)).map Uminus =
      (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)))
    {positiveKind : Bool} {c p : Pos d → ℝ} (hc : RadialKind positiveKind c)
    (hp : RadialKind positiveKind p) {D : ℝ} (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) {C₀ : ℝ → ℝ}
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
          IsProbabilityMeasure π →
          Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
            sol q.1 q.2.1 q.2.2) →
          (∀ᵐ ϖ ∂π, ∀ t ∈ Icc (-h) h, ∀ z, sol ϖ t z = (1 / (L : ℝ)) * ∑ j, comp ϖ j t z) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ t ∈ Icc (-h) h, IsProbDensity (comp ϖ j t)) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d),
            |ℓ ^ d * comp ϖ j (u * ℓ) (ℓ • y, v) - G u (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)|
              ≤ εL L) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d), comp ϖ j (u * ℓ) (ℓ • y, v) ≠ 0 →
            ∃ w ∈ tsupport (G u),
              ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ εL L) →
          ∫⁻ q, ‖vlasovEnergy s
              ((if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h))) -
              vlasovEnergy s (fCirc c p (G 0) Uminus)‖ₑ
              ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨η₀, hη₀, hη₀1, hη⟩ := iter_and
    (gavg_kin hd hs hG0 hG hM hUp hUm hUpm hUmi hlaw hc hp hD hDs hC₀ (ε / 2) (by positivity))
    (gavg_pot hd hs hG0 hG hρ hUmi hc hp hD hDs hC₀ (ε / 2) (by positivity))
  refine ⟨η₀, hη₀, hη₀1, fun η hη0 hηlt => ?_⟩
  obtain ⟨A₀, hA₀, hA⟩ := hη η hη0 hηlt
  refine ⟨A₀, hA₀, fun A hA' εL hεL => ?_⟩
  filter_upwards [hA A hA' εL hεL, eventually_ge_atTop 1] with L hL hL1
  intro sol comp ℓ h π hπ hmeas hsum hprob hclose hsupp
  have hK := hL.1 sol comp hπ hmeas hsum hprob hclose hsupp
  have hP := hL.2 sol comp hπ hmeas hsum hprob hclose hsupp
  have hh0 : 0 ≤ h := by
    have : 0 < ℓ := ell_pos hL1 s
    simp only [h]; nlinarith [hA₀, hA']
  have hgm := measurable_g_joint hd hh0 hmeas
  have hPm : Measurable fun q : (Fin L → Pos d × Pos d) × Bool => ‖(interactionPos s
      ((if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h)))).toReal -
      (interactionPos s (fCirc c p (G 0) Uminus)).toReal‖ₑ :=
    (((measurable_interactionPos (F := fun q : (Fin L → Pos d × Pos d) × Bool =>
      (if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h))) hgm s).ennreal_toReal).sub
        measurable_const).enorm
  refine (lintegral_mono fun q => enorm_vlasovEnergy_sub_le hs.1 _ _).trans ?_
  rw [lintegral_add_right _ hPm]
  calc _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hK hP
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end KineticRiesz.Impl.LaneH
