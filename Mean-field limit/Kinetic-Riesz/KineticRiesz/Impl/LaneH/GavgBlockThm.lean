module

public import KineticRiesz.Impl.LaneH.GavgMeanThm
public import KineticRiesz.Impl.LaneH.GavgBlockE

/-! # Lane H checked helper: lem:gavg chain, node G8 (eq:blockavg), assembled
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
`gavg_block`: `H(E[g^{⊗k}] | (f°)^{⊗k}) ≤ ε` in the iterated order of the anchor (l.7839-7868), for every family
`sol = (1/L) Σ comp_j` with the eq:ideal clauses (`IdealMajorant` fields 2-6) and `IsProbabilityMeasure π` (G12).
The components are replaced by the measurable `L g 1{|x - c_j| ≤ κℓ}` (equal a.s. by disjointness, `comp_eq_loc`).
Distinct indices: majorant product + k-center deletion; repeated indices: supremum bound / minimum on `K_η`;
then `klDiv_block_le`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology InformationTheory
open scoped ENNReal NNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem gavg_block (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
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
    (hC₀ : ∀ η, KineticRiesz.Impl.Deletion.delC₀ (etaBound positiveKind c η) d ≤ C₀ η) (k : ℕ) :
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
          klDiv ((π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))).bind
              (fun ϖ => Measure.pi fun _ : Fin k =>
                densMeas (if ϖ.2 then (fun z => sol ϖ.1 h (swapPhase hd z)) else sol ϖ.1 (-h))))
            (prodLaw (fCirc c p (G 0) Uminus) k) ≤ ENNReal.ofReal ε := by
  intro ε hε
  set ε₁ := min 1 (ε / (8 * (k + 1))) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁k : (k : ℝ) * ε₁ ≤ ε / 8 := by
    have h1 : ε₁ ≤ ε / (8 * (k + 1)) := min_le_right _ _
    have h2 : (k : ℝ) * ε₁ ≤ k * (ε / (8 * (k + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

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
  -- G8 constants
  obtain ⟨Sm, hSm0, hSm⟩ := packet_bdd hG (-A)
  obtain ⟨Sp, hSp0, hSp⟩ := packet_bdd hG A
  set S := max Sm Sp
  have hS0 : 0 ≤ S := le_max_of_le_left hSm0
  set acon := |Real.log ((S + 1) / m)|
  set bcon := (d : ℝ) / s
  have E2 := KineticRiesz.Impl.Deletion.paramLaw_map_firstK_le_of_le (by omega : 1 ≤ d)
    (restrictDensity r c) (restrictDensity r p) (hc.isProbDens_restrict hη0 hη1)
    (hp.isProbDens_restrict hη0 hη1) hMη D hD (2 * r + 1) (hC₀ η) k
    (ε := ε / 8) (by positivity)
  have E3 : ∀ᶠ L : ℕ in atTop, εL L ≤ min 1 (ε₁ * m / 8 / (W + 1)) :=
    (hεL.eventually (gt_mem_nhds (lt_min one_pos (by positivity)))).mono fun _ h => h.le
  have E4 : ∀ᶠ L : ℕ in atTop, (L : ℝ) ^ (-1 / s) * Q ≤ ρ := by
    have := (tendsto_ell hs.1).mul_const Q
    rw [zero_mul] at this
    exact (this.eventually (gt_mem_nhds hρ)).mono fun _ h => h.le
  have E5 : ∀ᶠ L : ℕ in atTop, κ * (L : ℝ) ^ (-1 / s) < 4 * (L : ℝ) ^ (-D) := by
    have ht : Tendsto (fun L : ℕ => (L : ℝ) ^ (D - 1 / s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / s - D))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have e : D - 1 / s = -(1 / s - D) := by ring
      rw [e]; exact h1.comp tendsto_natCast_atTop_atTop
    have h4 : κ * 0 < 4 := by linarith
    filter_upwards [(ht.const_mul κ).eventually (gt_mem_nhds h4), eventually_ge_atTop 1]
      with L hL1 hL2
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL2
    have e : (L : ℝ) ^ (-1 / s) = (L : ℝ) ^ (D - 1 / s) * (L : ℝ) ^ (-D) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    rw [e, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hL1 (Real.rpow_pos_of_pos hLpos _)
  have E6 : ∀ᶠ L : ℕ in atTop,
      ((k : ℝ) * (k - 1) / L) * (k * (acon + bcon * Real.log L)) ≤ ε / 2 :=
    ((tendsto_rep_term k acon bcon).eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
  filter_upwards [hS, E2, E3, E4, E5, E6, eventually_ge_atTop 1, eventually_ge_atTop k]
    with L hSL hdelL hεLL hQL hκB hrep hL hLk sol comp ℓ h π hπ hmeas hsum hprob hclose hsupp6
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
  have hsep := ae_paramLaw_sep (L := L) (restrictDensity r c) (restrictDensity r p)
    ((L : ℝ) ^ (-D)) (C₀ η) (2 * r + 1)
  have hS' := hSL _ _ _ sol comp hsum hsupp6
  have hh0 : 0 ≤ h := by simp only [h]; positivity
  have hfm : Measurable (fCirc c p (G 0) Uminus) :=
    (continuous_fCirc hG0m hG0nn hUma hc.continuous hp.continuous (C := Mp)
      (fun y => by rw [abs_of_nonneg (hp.1.1 y)]; exact hMp y)).measurable
  have hfP : IsProbDensity (fCirc c p (G 0) Uminus) :=
    isProbDensity_fCirc hG0m hG0nn hUma hc.1 hp.1 hp.continuous
  have hgood := block_good hd hs hG0nn hG hL hℓ hA0 (le_max_left (εL L) 0) hεm0 hεm1
    (fun w hw => (hRm w hw).trans (le_max_left _ _)) (fun w hw => (hRp w hw).trans (le_max_right _ _))
    le_rfl (fun z => (le_abs_self _).trans ((hSm z).trans (le_max_left _ _)))
    (fun z => (le_abs_self _).trans ((hSp z).trans (le_max_right _ _))) hκB hS0 hfP.1 hm0 hmK
    hsum hprob hclose hsupp6 hball hsep hS'
  have hbr := block_branch_int hd hs hG0m hG0nn hG hUma hUpm hlaw hc hp hA0 hℓ hcηm
    (hp.isProbDens_restrict hη0 hη1) hpηm hZc hZp hcle hple hMη hMη0 hεm0 hκ0 hMc hMp hω0.le hω1
    hε₁ hε₁1 hZη hωM hεmW hmK hRK
    (fun w hw => ⟨hRΦ _ (Or.inl ⟨w, hw, rfl⟩), hRΦ _ (Or.inr ⟨w, hw, rfl⟩)⟩) hρc hQL
    (fun w hw v => hT1 (-A) hA1 w hw v) (fun w hw v => hT2 A hA2 w hw v)
  have hkl := block_kl (gg := gBr hd sol h) (cp := compLoc hd sol h (κ * ℓ)) hL hLk hπ (hdelL hLk) (by positivity : (0 : ℝ) ≤ ε / 8)
    (measurable_g_joint hd hh0 hmeas) (measurable_compLoc hd hh0 hmeas (κ * ℓ)) hfm hfP
    (fun b z => measurable_majorant (packet_continuous hG _).measurable _ _ _ _) hε₁.le hbr
    (by positivity) hgood
  refine hkl.trans (ENNReal.ofReal_le_ofReal ?_)
  exact block_numeric hL (by positivity) le_rfl hε₁.le hε₁k hrep (le_max_left _ _)
    (log_rep_le hL hs.1 hS0 hm0)

end KineticRiesz.Impl.LaneH
