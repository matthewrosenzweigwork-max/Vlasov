module

public import KineticRiesz.Impl.LaneH.GavgSupp
public import KineticRiesz.Impl.LaneH.GavgEnergy

/-! # Lane H checked helpers: lem:gavg chain, node G5 (the compact set `K_η`, l.7786-7793)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
`gavg_K`: for each `0 < η < 1` a compact `K_η ⊆ {f° > 0}` (compact kind: `{|x| ≤ 1-η/2, dist(v, D₋) ≤ 1-η/2}`
with `D₋ = supp law(U₋)`; positive kind: a large box) and `A₀` such that for `A ≥ A₀`, every scaled support point
of a component at `u = ∓A` (centers in the restriction balls, error `≤ ε`, `ℓ` small) lies in `K_η`, after the
reflection `S` for `u = +A`. Uses uniform scattering (`hUm`, `hUp`), eq:anis (`hlaw`) and the flow continuity of
`GavgSupp`. Also `ae_paramLaw_ball`: `π`-a.s. all centers and boosts lie in the restriction ball. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem densLaw_restrict_compl_null (r : ℝ) (c : Pos d → ℝ) :
    KineticRiesz.LaneG.densLaw (restrictDensity r c) {x | r < ‖x‖} = 0 := by
  have hm : MeasurableSet {x : Pos d | r < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  unfold KineticRiesz.LaneG.densLaw
  rw [withDensity_apply' _ _, setLIntegral_congr_fun hm (g := fun _ => 0) (fun x hx => by
    simp only [restrictDensity, not_le.mpr (show r < ‖x‖ from hx), ↓reduceIte, zero_div,
      ENNReal.ofReal_zero])]
  simp

theorem ae_densLaw_prod_ball (r : ℝ) (c p : Pos d → ℝ) :
    ∀ᵐ q ∂((KineticRiesz.LaneG.densLaw (restrictDensity r c)).prod
      (KineticRiesz.LaneG.densLaw (restrictDensity r p))), ‖q.1‖ ≤ r ∧ ‖q.2‖ ≤ r := by
  rw [ae_iff]
  have hsub : {q : Pos d × Pos d | ¬(‖q.1‖ ≤ r ∧ ‖q.2‖ ≤ r)} ⊆
      ({x | r < ‖x‖} ×ˢ univ) ∪ (univ ×ˢ {x | r < ‖x‖}) := fun q hq => by
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hq
    rcases hq with h | h
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have : SFinite (KineticRiesz.LaneG.densLaw (restrictDensity r p)) := by
    unfold KineticRiesz.LaneG.densLaw; infer_instance
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, densLaw_restrict_compl_null, zero_mul]
  · rw [Measure.prod_prod, densLaw_restrict_compl_null, mul_zero]

/-- `π`-a.s. every center and boost lies in the restriction ball. -/
theorem ae_paramLaw_ball {L : ℕ} (r : ℝ) (c p : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    ∀ᵐ ϖ ∂(paramLaw L (restrictDensity r c) (restrictDensity r p) B C₀ R₀),
      ∀ j, ‖(ϖ j).1‖ ≤ r ∧ ‖(ϖ j).2‖ ≤ r := by
  unfold paramLaw
  have : SigmaFinite (KineticRiesz.LaneG.densLaw (restrictDensity r c)) := by
    unfold KineticRiesz.LaneG.densLaw; infer_instance
  have : SigmaFinite (KineticRiesz.LaneG.densLaw (restrictDensity r p)) := by
    unfold KineticRiesz.LaneG.densLaw; infer_instance
  have hpi : ∀ᵐ ϖ ∂(Measure.pi fun _ : Fin L =>
      (KineticRiesz.LaneG.densLaw (restrictDensity r c)).prod
        (KineticRiesz.LaneG.densLaw (restrictDensity r p))), ∀ j, ‖(ϖ j).1‖ ≤ r ∧ ‖(ϖ j).2‖ ≤ r := by
    rw [ae_all_iff]
    intro j
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin L =>
      (KineticRiesz.LaneG.densLaw (restrictDensity r c)).prod
        (KineticRiesz.LaneG.densLaw (restrictDensity r p))) (i := j)).eventually
      (ae_densLaw_prod_ball r c p)
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le hpi

/-- Norm bounds of a scaled support point. -/
theorem phase_bounds {r ℓ u A R ε : ℝ} {cj pj : Pos d} (hc : ‖cj‖ ≤ r) (hp : ‖pj‖ ≤ r)
    (hℓ : 0 ≤ ℓ) (hu : |u| ≤ A) {w e : Phase d} (hw : ‖w.1‖ ≤ R) (he : ‖e‖ ≤ ε) (U : Pos d) :
    ‖cj + (ℓ * u) • pj + ℓ • (w.1 + e.1)‖ ≤ r + ℓ * (A * r + R + ε) ∧
      ‖pj + (w.2 + e.2) - U‖ ≤ r + ‖w.2 - U‖ + ε := by
  have he1 : ‖e.1‖ ≤ ε := (norm_fst_le e).trans he
  have he2 : ‖e.2‖ ≤ ε := (norm_snd_le e).trans he
  have hr : 0 ≤ r := (norm_nonneg _).trans hc
  constructor
  · have h1 : ‖(ℓ * u) • pj‖ ≤ ℓ * (A * r) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hℓ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hu hp (norm_nonneg _)
        ((abs_nonneg u).trans hu)) hℓ
    have h2 : ‖ℓ • (w.1 + e.1)‖ ≤ ℓ * (R + ε) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hw he1)) hℓ
    calc ‖cj + (ℓ * u) • pj + ℓ • (w.1 + e.1)‖
        ≤ ‖cj‖ + ‖(ℓ * u) • pj‖ + ‖ℓ • (w.1 + e.1)‖ := norm_add₃_le
      _ ≤ r + ℓ * (A * r) + ℓ * (R + ε) := add_le_add (add_le_add hc h1) h2
      _ = r + ℓ * (A * r + R + ε) := by ring
  · have e' : pj + (w.2 + e.2) - U = pj + (w.2 - U) + e.2 := by abel
    rw [e']
    exact norm_add₃_le.trans (add_le_add (add_le_add hp le_rfl) he2)

/-- G5: the compact `K_η ⋐ {f° > 0}` carrying all component supports at `u = ∓A` (l.7786-7793). -/
theorem gavg_K (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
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
    (hp : RadialKind positiveKind p) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ K : Set (Phase d), IsCompact K ∧ K ⊆ {z | 0 < fCirc c p (G 0) Uminus z} ∧
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ RA : ℝ, ∀ ℓ ε : ℝ, 0 ≤ ℓ → 0 ≤ ε → ε ≤ η / 4 →
        ℓ * (A * restrictRadius positiveKind η + RA + ε) ≤ η / 4 →
        ∀ cj pj : Pos d, ‖cj‖ ≤ restrictRadius positiveKind η →
          ‖pj‖ ≤ restrictRadius positiveKind η →
          (∀ w ∈ tsupport (G (-A)), ∀ e : Phase d, ‖e‖ ≤ ε →
            (cj + (ℓ * (-A)) • pj + ℓ • (w.1 + e.1), pj + (w.2 + e.2)) ∈ K) ∧
          (∀ w ∈ tsupport (G A), ∀ e : Phase d, ‖e‖ ≤ ε →
            (cj + (ℓ * A) • pj + ℓ • (w.1 + e.1), pj + (w.2 + e.2)) ∈ swapPhase hd ⁻¹' K) := by
  set G0 := G 0 with hG0def
  have hG0cont : Continuous G0 := hG0.1.continuous
  have hG0m : Measurable G0 := hG0cont.measurable
  have hG0nn : ∀ z, 0 ≤ G0 z := hG0.2.2.1
  have hT : IsCompact (tsupport G0) := hG0.2.1.isCompact
  have hΦc : ∀ t, Continuous (Φ t) := packet_flow_continuous hs hG
  have hUmc : ContinuousOn Uminus (tsupport G0) := continuousOn_of_flow_limit hΦc hUm
  have hUpc : ContinuousOn Uplus (tsupport G0) := continuousOn_of_flow_limit hΦc hUp
  have hUma : AEMeasurable Uminus (densMeas G0) := hUmi.aemeasurable
  have := isProbabilityMeasure_densMeas hG0.2.2
  have hS := swapFirstTwo_isometry hd
  obtain ⟨M, hMb⟩ := hM
  -- uniform scattering at tolerance `η/4`
  obtain ⟨a1, ha1⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hUm (η / 4) (by linarith))
  obtain ⟨a2, ha2⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hUp (η / 4) (by linarith))
  have hnm : ∀ A : ℝ, -A ≤ a1 → ∀ w ∈ tsupport G0, ‖(Φ (-A) w).2 - Uminus w‖ ≤ η / 4 :=
    fun A hA w hw => by
      have := ha1 (-A) hA w hw
      rw [dist_comm, dist_eq_norm] at this; exact this.le
  have hnp : ∀ A : ℝ, a2 ≤ A → ∀ w ∈ tsupport G0, ‖(Φ A w).2 - Uplus w‖ ≤ η / 4 :=
    fun A hA w hw => by
      have := ha2 A hA w hw
      rw [dist_comm, dist_eq_norm] at this; exact this.le
  set A₀ : ℝ := max (max (-a1) a2) 1 + 1
  have hA₀ : 1 < A₀ := by have := le_max_right (max (-a1) a2) 1; linarith
  -- position bound of the flow image at `±A`
  have hRA : ∀ A : ℝ, ∃ RA : ℝ, ∀ w ∈ tsupport G0, ‖(Φ (-A) w).1‖ ≤ RA ∧ ‖(Φ A w).1‖ ≤ RA :=
    fun A => by
      obtain ⟨R1, hR1⟩ := hT.exists_bound_of_continuousOn
        (continuous_fst.comp (hΦc (-A))).continuousOn
      obtain ⟨R2, hR2⟩ := hT.exists_bound_of_continuousOn
        (continuous_fst.comp (hΦc A)).continuousOn
      exact ⟨max R1 R2, fun w hw => ⟨(hR1 w hw).trans (le_max_left _ _),
        (hR2 w hw).trans (le_max_right _ _)⟩⟩
  have htr := packet_support_transport hs hG0.2.1 hG
  have hA0le : ∀ A : ℝ, A₀ ≤ A → -A ≤ a1 ∧ a2 ≤ A ∧ 0 ≤ A := fun A hA => by
    have h1 := le_max_left (max (-a1) a2) 1
    have h2 := le_max_left (-a1) a2
    have h3 := le_max_right (-a1) a2
    refine ⟨by linarith, by linarith, by linarith⟩
  cases positiveKind with
  | false =>
    set μ := (densMeas G0).map Uminus
    have hMμ : μ (Metric.closedBall (0 : Pos d) M)ᶜ = 0 :=
      map_compl_closedBall_eq_zero hG0m hUma (norm_Uminus_le_of_ne_zero hMb hUm)
    refine ⟨Metric.closedBall 0 (1 - η / 2) ×ˢ Metric.cthickening (1 - η / 2) μ.support,
      isCompact_Keta μ hMμ _, ?_, A₀, hA₀, fun A hA => ?_⟩
    · obtain ⟨Cp, hCp⟩ := hp.bdd
      exact Keta_subset_pos hG0m hG0nn hUma (hc.2.2.1 rfl).2.1 hp.continuous hp.1.1 ⟨Cp, hCp⟩
        (hp.2.2.1 rfl).2.1 hMμ (by linarith) (by linarith)
    obtain ⟨hA1, hA2, hA3⟩ := hA0le A hA
    obtain ⟨RA, hRA'⟩ := hRA A
    refine ⟨RA, fun ℓ ε hℓ hε0 hε hsm cj pj hcj hpj => ⟨?_, ?_⟩⟩
    · intro w hw e he
      obtain ⟨w0, hw0, rfl⟩ := htr (-A) w hw
      have hb := phase_bounds hcj hpj hℓ (u := -A) (A := A) (by rw [abs_neg, abs_of_nonneg hA3])
        (hRA' w0 hw0).1 he (Uminus w0)
      simp only [restrictRadius, Bool.false_eq_true, ↓reduceIte] at hb hsm
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith [hb.1]
      · refine Metric.mem_cthickening_of_dist_le _ _ _ _
          (mem_support_map_densMeas hG0cont hG0nn hUma hUmc hw0) ?_
        rw [dist_eq_norm]
        have := hnm A hA1 w0 hw0
        linarith [hb.2]
    · intro w hw e he
      obtain ⟨w0, hw0, rfl⟩ := htr A w hw
      have hb := phase_bounds hcj hpj hℓ (u := A) (A := A) (by rw [abs_of_nonneg hA3])
        (hRA' w0 hw0).2 he (Uplus w0)
      simp only [restrictRadius, Bool.false_eq_true, ↓reduceIte] at hb hsm
      have hSU : swapFirstTwo hd (Uplus w0) ∈ μ.support := by
        rw [hlaw]
        exact mem_support_map_densMeas hG0cont hG0nn (φ := fun z => swapFirstTwo hd (Uplus z))
          (hS.2.2.2.measurable.comp_aemeasurable hUpm) (hS.2.2.2.comp_continuousOn hUpc) hw0
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        simp only [swapPhase]
        rw [hS.1]; linarith [hb.1]
      · refine Metric.mem_cthickening_of_dist_le _ _ _ _ hSU ?_
        simp only [swapPhase]
        rw [dist_eq_norm, ← hS.2.1, hS.1]
        have := hnp A hA2 w0 hw0
        linarith [hb.2]
  | true =>
    refine ⟨Metric.closedBall 0 (η⁻¹ + 1) ×ˢ Metric.closedBall 0 (η⁻¹ + M + 1),
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), fun z _ => ?_, A₀, hA₀,
      fun A hA => ?_⟩
    · have : IsProbabilityMeasure ((densMeas G0).map Uminus) :=
        (Measure.isProbabilityMeasure_map_iff hUma).2 inferInstance
      have hpos : ∀ {q : Pos d → ℝ}, RadialKind true q → ∀ x, 0 < q x := fun hq x =>
        hq.pos_of_lt (η := (‖x‖ + 1)⁻¹) (by positivity) x (by
          simp only [restrictRadius, ↓reduceIte, inv_inv]; linarith)
      exact fCirc_pos_of_forall hG0m hG0nn hUma hp.continuous hp.bdd (hpos hc) (hpos hp) z
    obtain ⟨hA1, hA2, hA3⟩ := hA0le A hA
    obtain ⟨RA, hRA'⟩ := hRA A
    refine ⟨RA, fun ℓ ε hℓ hε0 hε hsm cj pj hcj hpj => ⟨?_, ?_⟩⟩
    · intro w hw e he
      obtain ⟨w0, hw0, rfl⟩ := htr (-A) w hw
      have hb := phase_bounds hcj hpj hℓ (u := -A) (A := A) (by rw [abs_neg, abs_of_nonneg hA3])
        (hRA' w0 hw0).1 he 0
      simp only [restrictRadius, ↓reduceIte, sub_zero] at hb hsm
      have := hMb w0 hw0 (-A)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith [hb.1]
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith [hb.2]
    · intro w hw e he
      obtain ⟨w0, hw0, rfl⟩ := htr A w hw
      have hb := phase_bounds hcj hpj hℓ (u := A) (A := A) (by rw [abs_of_nonneg hA3])
        (hRA' w0 hw0).2 he 0
      simp only [restrictRadius, ↓reduceIte, sub_zero] at hb hsm
      have := hMb w0 hw0 A
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        simp only [swapPhase]; rw [hS.1]; linarith [hb.1]
      · rw [Metric.mem_closedBall, dist_zero_right]
        simp only [swapPhase]; rw [hS.1]; linarith [hb.2]

end KineticRiesz.Impl.LaneH
