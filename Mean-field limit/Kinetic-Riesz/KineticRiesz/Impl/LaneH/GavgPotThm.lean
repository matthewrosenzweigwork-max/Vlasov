module

public import KineticRiesz.Impl.LaneH.GavgPotAux
public import KineticRiesz.Impl.LaneH.GavgIdealSupp
public import KineticRiesz.Impl.LaneH.GavgParams
public import KineticRiesz.LaneH.CentE

/-! # Lane H checked helper: lem:gavg chain, node G10 (potential energy in mean), assembled
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
`gavg_pot`: `E_{PL} |H₊(g) - H₊(f°)| ≤ ε` in the iterated order of the anchor (l.7875-7907), for every family
`sol = (1/L) Σ comp_j` with the eq:ideal clauses (IdealMajorant fields 2-6) and `IsProbabilityMeasure π`.
Cross terms: eq:centE (`centE_of_del`, deletion at `C₀ η ≥ delC₀(M_η)`); self terms: `σ(A, ε_L)`;
`H₊(f°) = potJ c` and `potJ c_η → potJ c`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem selfSigma_nonneg (hs : 0 < s ∧ s < d) {C A e R : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (he : 0 ≤ e) :
    0 ≤ selfSigma d s C A e R := by
  have hN := KineticRiesz.LaneA.nearConst_nonneg (d := d) (s := s - 1) (by linarith [hs.2])
  have h1A : (0 : ℝ) ≤ 1 + A := by linarith
  unfold selfSigma
  exact mul_nonneg (one_div_nonneg.2 hs.1.le) (add_nonneg (mul_nonneg
    (add_nonneg (mul_nonneg hC (Real.rpow_nonneg h1A _)) (mul_nonneg he ENNReal.toReal_nonneg))
    (mul_nonneg (Real.rpow_nonneg h1A _) hN))
    (mul_nonneg (Real.rpow_nonneg h1A _) (add_nonneg zero_le_one (mul_nonneg he ENNReal.toReal_nonneg))))

theorem gammaS_nonneg {θ : ℝ} (hs : 0 < s) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : 0 ≤ gammaS s θ := by
  have a1 : (1 + θ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have a2 : 1 ≤ (1 - θ) ^ (-s) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  unfold gammaS; linarith

theorem gavg_pot (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} {Uminus : Phase d → Pos d}
    (hG0 : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hρ : ∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ)))
    (hUmi : Integrable Uminus (densMeas (G 0)))
    {positiveKind : Bool} {c p : Pos d → ℝ} (hc : RadialKind positiveKind c)
    (hp : RadialKind positiveKind p) {D : ℝ} (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s)
    {C₀ : ℝ → ℝ}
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
          ∫⁻ q, ‖(interactionPos s
              ((if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h)))).toReal -
              (interactionPos s (fCirc c p (G 0) Uminus)).toReal‖ₑ
              ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨C, hρC⟩ := hρ
  have hC0 := packet_C_nonneg hρC
  have hG0m : Measurable (G 0) := hG0.1.continuous.measurable
  have hG0nn : ∀ z, 0 ≤ G 0 z := hG0.2.2.1
  have := isProbabilityMeasure_densMeas hG0.2.2
  have hUma : AEMeasurable Uminus (densMeas (G 0)) := hUmi.aemeasurable
  have : IsProbabilityMeasure ((densMeas (G 0)).map Uminus) :=
    (Measure.isProbabilityMeasure_map_iff hUma).2 inferInstance
  have hIeq : interactionPos s (fCirc c p (G 0) Uminus) = potJ s c :=
    interactionPos_fCirc_eq hc.1.1 hG0m hG0nn hUma hp.1 hp.continuous
  have hIfin : potJ s c ≠ ⊤ :=
    hIeq ▸ (interactionPos_fCirc_lt_top (by omega) hs.1 hs.2 hc hp hG0m hG0nn hUma).ne
  rw [hIeq]
  set I := (potJ s c).toReal
  have hlimη : Tendsto (fun η => (potJ s (restrictDensity (restrictRadius positiveKind η) c)).toReal)
      (𝓝[>] 0) (𝓝 I) := (ENNReal.tendsto_toReal hIfin).comp (tendsto_potJ_restrict hs.1 hc hIfin)
  have hev := hlimη.eventually (Metric.ball_mem_nhds I (by positivity : (0 : ℝ) < ε / 4))
  obtain ⟨u0, hu0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨min u0 1, lt_min hu0 one_pos, min_le_right _ _, fun η hη0 hηlt => ?_⟩
  have hη1 : η < 1 := lt_of_lt_of_le hηlt (min_le_right _ _)
  have hIη : |(potJ s (restrictDensity (restrictRadius positiveKind η) c)).toReal - I| < ε / 4 := by
    have := hsub ⟨hη0, lt_of_lt_of_le hηlt (min_le_left _ _)⟩
    simpa [Metric.mem_ball, Real.dist_eq] using this
  set r := restrictRadius positiveKind η with hrdef
  have hr0 : 0 < r := hc.restrictRadius_pos hη0 hη1
  set Iη := (potJ s (restrictDensity r c)).toReal
  have hIη0 : 0 ≤ Iη := ENNReal.toReal_nonneg
  -- A₀
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.1
    ((tendsto_selfSigma_zero (d := d) hs.1 C).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 16)))
  refine ⟨max A₁ 2, by linarith [le_max_right A₁ 2], fun A hA εL hεL => ?_⟩
  have hA0 : 0 < A := by linarith [le_max_right A₁ 2]
  have hσA := hA₁ A ((le_max_left _ _).trans hA)
  obtain ⟨Rm, hRm0, hRm⟩ := packet_tsupport_bdd hs hG0.2.1 hG (-A)
  obtain ⟨Rp, hRp0, hRp⟩ := packet_tsupport_bdd hs hG0.2.1 hG A
  set Ru := max Rm Rp
  set κ := A * r + Ru + 1
  have hκ0 : 0 ≤ κ := by positivity
  set K₁ : ℝ := (1 / s) * ((volume (Metric.closedBall (0 : Pos d) (Ru + 1))).toReal *
      ((1 + A) ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) +
      (1 + A) ^ (-s) * (volume (Metric.closedBall (0 : Phase d) (Ru + 1))).toReal)
  have hK₁ : 0 ≤ K₁ := by
    have hN := KineticRiesz.LaneA.nearConst_nonneg (d := d) (s := s - 1) (by linarith [hs.2])
    exact mul_nonneg (one_div_nonneg.2 hs.1.le) (add_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) hN))
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) ENNReal.toReal_nonneg))
  -- the eventual facts in L
  have E1 : ∀ᶠ L : ℕ in atTop, εL L ≤ min 1 (ε / (16 * (K₁ + 1))) :=
    (hεL.eventually (gt_mem_nhds (lt_min one_pos (by positivity)))).mono fun _ h => h.le
  have hθt := tendsto_theta hDs κ (s := s)
  have E2 : ∀ᶠ L : ℕ in atTop, κ * (L : ℝ) ^ (-1 / s) / (4 * (L : ℝ) ^ (-D)) < 1 / 2 :=
    hθt.eventually (gt_mem_nhds (by norm_num))
  have E3 : ∀ᶠ L : ℕ in atTop,
      gammaS s (κ * (L : ℝ) ^ (-1 / s) / (4 * (L : ℝ) ^ (-D))) * (Iη + 1) < ε / 16 := by
    have := ((tendsto_gammaS s).comp hθt).mul_const (Iη + 1)
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hcηP := hc.isProbDens_restrict hη0 hη1
  have hpηP := hp.isProbDens_restrict hη0 hη1
  have hcent := KineticRiesz.Impl.LaneH.CentE.centE_of_del (by omega) hs.1 hs.2 hcηP hpηP (etaBound_spec hc η) D (2 * r + 1) (C₀ η)
    (fun k ε' hε' => KineticRiesz.Impl.Deletion.paramLaw_map_firstK_le_of_le (by omega)
      (restrictDensity r c) (restrictDensity r p) hcηP hpηP (etaBound_spec hc η) D hD (2 * r + 1)
      (hC₀ η) k hε')
  rw [integral_densLaw_prod_eq hs.1 (measurable_restrictDensity hc.continuous r)] at hcent
  have E4 := hcent.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (lt_min one_pos (by positivity : (0 : ℝ) < ε / 16))))
  filter_upwards [E1, E2, E3, E4, eventually_ge_atTop 1] with L hεLL hθL hγL hcentL hL
  intro sol comp ℓ h π hπ hmeas hsum hprob hclose hsupp
  have hℓ : 0 < ℓ := ell_pos hL s
  have hLℓ : ℓ ^ (-s) = L := ell_rpow_neg hs.1 L
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set B : ℝ := (L : ℝ) ^ (-D)
  have hB : 0 < B := Real.rpow_pos_of_pos hLpos _
  set θ : ℝ := κ * ℓ / (4 * B)
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hκ0 hℓ.le) (by positivity)
  have hθ1 : θ < 1 := lt_trans hθL (by norm_num)
  have hθe : θ * (4 * B) = κ * ℓ := div_mul_cancel₀ _ (by positivity)
  have hθ : 2 * (κ * ℓ) ≤ θ * (8 * B) :=
    le_of_eq (by rw [show θ * (8 * B) = 2 * (θ * (4 * B)) by ring, hθe])
  have hκB : κ * ℓ < 4 * B := by
    calc κ * ℓ = θ * (4 * B) := hθe.symm
      _ < 1 * (4 * B) := mul_lt_mul_of_pos_right hθ1 (by positivity)
      _ = 4 * B := one_mul _
  have hγ0 : 0 ≤ gammaS s θ := gammaS_nonneg hs.1 hθ0 hθ1
  set εm := max (εL L) 0
  have hεm0 : 0 ≤ εm := le_max_right _ _
  have hεm1 : εm ≤ 1 := max_le (hεLL.trans (min_le_left _ _)) zero_le_one
  have hεmK : εm ≤ ε / (16 * (K₁ + 1)) := max_le (hεLL.trans (min_le_right _ _)) (by positivity)
  set σ := selfSigma d s C A εm (Ru + 1)
  have hσ0 : 0 ≤ σ := selfSigma_nonneg hs hC0 hA0.le hεm0
  have hσε : σ ≤ ε / 8 := by
    have e := selfSigma_split (d := d) s C A εm (Ru + 1)
    have h1 : εm * K₁ ≤ ε / 16 := by
      calc εm * K₁ ≤ ε / (16 * (K₁ + 1)) * K₁ := mul_le_mul_of_nonneg_right hεmK hK₁
        _ ≤ ε / 16 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have := mul_le_mul_of_nonneg_left (show K₁ ≤ K₁ + 1 by linarith) hε.le
          linarith
    simp only [σ]; rw [e]; linarith
  have := hπ
  have : SFinite π := inferInstance
  have hball := ae_paramLaw_ball (L := L) r c p B (C₀ η) (2 * r + 1)
  have hsep := ae_paramLaw_sep (L := L) (restrictDensity r c) (restrictDensity r p) B (C₀ η)
    (2 * r + 1)
  set U : (Fin L → Pos d × Pos d) → ℝ := fun ϖ => ((L : ℝ) ^ 2)⁻¹ *
    ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1)
  have hUm : Measurable U := measurable_const.mul (Finset.measurable_sum _ fun q _ =>
    (measurable_rieszPotential s).comp ((measurable_fst.comp (measurable_pi_apply _)).sub
      (measurable_fst.comp (measurable_pi_apply _))))
  set E := ∫⁻ ϖ, ‖U ϖ - Iη‖ₑ ∂π
  have hE : E ≤ ENNReal.ofReal (min 1 (ε / 16)) := hcentL.le
  have hh0 : 0 ≤ h := by positivity
  -- one branch
  have hbr : ∀ u : ℝ, |u| = A → u ∈ Icc (-A) A → (∀ w ∈ tsupport (G u), ‖w‖ ≤ Ru) →
      ∫⁻ ϖ, ‖(interactionPos s (sol ϖ (u * ℓ))).toReal - I‖ₑ ∂π ≤
        ENNReal.ofReal (gammaS s θ) * (ENNReal.ofReal |Iη| + E) + ENNReal.ofReal σ + E +
          ENNReal.ofReal |Iη - I| := by
    intro u hu huI hRu
    have htI : u * ℓ ∈ Icc (-h) h := by
      constructor
      · have := mul_le_mul_of_nonneg_right huI.1 hℓ.le
        simp only [h]; linarith [neg_mul A ℓ]
      · exact mul_le_mul_of_nonneg_right huI.2 hℓ.le
    refine branch_pot_le π hUm hγ0 hσ0 ?_
    filter_upwards [hsum, hprob, hclose, hsupp, hball, hsep] with ϖ h1 h2 h3 h4 h5 h6
    exact pot_branch (by omega) hs hG0.2.2 hG hρC hL hℓ hLℓ hu hRu le_rfl hB.le hκB hθ0 hθ1 hθ
      hεm0 hεm1 (fun j => (h5 j).2) h6
      (show Measurable fun z => sol ϖ (u * ℓ) z from
          hmeas.comp (f := fun z : Phase d => ((ϖ, ⟨u * ℓ, htI⟩, z) :
            (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d))
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (h1 _ htI) (fun j => h2 j _ htI)
      (fun j y v => (h3 j u huI y v).trans (le_max_left _ _))
      (fun j y v hne => by
        obtain ⟨w, hw, hwd⟩ := h4 j u huI y v hne
        exact ⟨w, hw, hwd.trans (le_max_left _ _)⟩)
  have hRm' : ∀ w ∈ tsupport (G (-A)), ‖w‖ ≤ Ru := fun w hw => (hRm w hw).trans (le_max_left _ _)
  have hRp' : ∀ w ∈ tsupport (G A), ‖w‖ ≤ Ru := fun w hw => (hRp w hw).trans (le_max_right _ _)
  have Bp := hbr A (abs_of_pos hA0) ⟨by linarith, le_rfl⟩ hRp'
  have Bm := hbr (-A) (by rw [abs_neg, abs_of_pos hA0]) ⟨le_rfl, by linarith⟩ hRm'
  set X := ENNReal.ofReal (gammaS s θ) * (ENNReal.ofReal |Iη| + E) + ENNReal.ofReal σ + E +
    ENNReal.ofReal |Iη - I|
  have hX : X ≤ ENNReal.ofReal ε := by
    set e := min 1 (ε / 16)
    have he0 : 0 ≤ e := le_min zero_le_one (by positivity)
    have he1 : e ≤ 1 := min_le_left _ _
    have he16 : e ≤ ε / 16 := min_le_right _ _
    have h1 : X ≤ ENNReal.ofReal (gammaS s θ * (|Iη| + e) + σ + e + |Iη - I|) := by
      rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
        ENNReal.ofReal_add (by positivity) he0, ENNReal.ofReal_add (by positivity) hσ0,
        ENNReal.ofReal_mul hγ0, ENNReal.ofReal_add (abs_nonneg _) he0]
      simp only [X]
      gcongr
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg hIη0]
    have : gammaS s θ * (Iη + e) ≤ gammaS s θ * (Iη + 1) := by gcongr
    linarith
  -- measurability of the branch integrand
  have hgm := measurable_g_joint hd hh0 hmeas
  have hFm : Measurable fun q : (Fin L → Pos d × Pos d) × Bool => ‖(interactionPos s
      ((if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h)))).toReal - I‖ₑ :=
    (((measurable_interactionPos (F := fun q : (Fin L → Pos d × Pos d) × Bool =>
      (if q.2 then (fun z => sol q.1 h (swapPhase hd z)) else sol q.1 (-h))) hgm s).ennreal_toReal).sub
        measurable_const).enorm
  rw [lintegral_prod_uniformBool π hFm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have eT : ∀ ϖ, interactionPos s (fun z => sol ϖ h (swapPhase hd z)) =
      interactionPos s (sol ϖ (A * ℓ)) := fun ϖ => interactionPos_swap hd s (sol ϖ h)
  have eF : ∀ ϖ, sol ϖ (-h) = sol ϖ (-A * ℓ) := fun ϖ => by simp only [h, neg_mul]
  simp only [eT, eF]
  calc 2⁻¹ * (∫⁻ ϖ, ‖(interactionPos s (sol ϖ (A * ℓ))).toReal - I‖ₑ ∂π +
        ∫⁻ ϖ, ‖(interactionPos s (sol ϖ (-A * ℓ))).toReal - I‖ₑ ∂π) ≤ 2⁻¹ * (X + X) := by
        gcongr
    _ = X := by rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]
    _ ≤ ENNReal.ofReal ε := hX

end KineticRiesz.Impl.LaneH
