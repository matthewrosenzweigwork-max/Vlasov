module

public import KineticRiesz.Pro.AngFlow
public import KineticRiesz.Pro.AngSmall

/-! C4.3. Above-Coulomb normalized angular cutoff with a common lifespan
and uniform convergence of paths from the uncut support. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

theorem angular_life {s T : ℝ} (hs0 : 0 ≤ s) (hs : s + 1 < d)
    (hs' : (d : ℝ) < s + 2) (hγ : s + 2 - (d : ℝ) < 1/2)
    (hq : 2*q ≤ d) {F₀ : Phase d → ℝ} (hF₀ : IsProbDensity F₀)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀) (hFc : HasCompactSupport F₀)
    (hrot : ∀ α z, F₀ (phaseRotation q hq α z) = F₀ z)
    (hT : 0 < T) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 F₀ 0 T f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 T Φ)
    {c : ℝ} (hc : 0 < c) (htr : ∀ t ∈ Icc 0 T, ∀ z, F₀ z ≠ 0 → ∀ k : Fin q,
      4*c ≤ max ‖pvec hq k (Φ t z).1‖ ‖pvec hq k (Φ t z).2‖) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let B := angCut q hq ((n : ℝ) + 1)⁻¹
      let m := ∫ z, B z * F₀ z
      let G := fun z => B z * F₀ z / m
      0 < m ∧ ENNReal.ofReal T < smoothLifespanFwd s 1 G ∧
        ∀ g, IsSmoothRieszSol s 1 G 0 T g → ∀ Ψ, IsSmoothCharFlow s 1 g 0 T Ψ →
          ∀ t ∈ Icc 0 T, ∀ z, F₀ z ≠ 0 → ‖Ψ t z - Φ t z‖ ≤ δ := by
  have hsr := X5b.lemRange_of hs0 hs
  obtain ⟨Y,-,hYc,-,-,hY,-,-,-⟩ := flow_rep hsr hT hf hΦ
  obtain ⟨S,hS⟩ := (isCompact_Icc.prod (show IsCompact (tsupport F₀) from hFc) :
    IsCompact (Icc (0:ℝ) T ×ˢ tsupport F₀)).exists_bound_of_continuousOn hYc.continuousOn
  let R := max S 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR1 : 0 ≤ R+1 := by positivity
  have hR : ∀ t ∈ Icc 0 T, ∀ z ∈ tsupport F₀, ‖Φ t z‖ ≤ R := by
    intro t ht z hz
    rw [hY t ht]
    exact (hS (t,z) ⟨ht,hz⟩).trans (le_max_left _ _)
  obtain ⟨L,hL,hsl⟩ := ang_reference hs0 hs hf
  obtain ⟨K,hK⟩ := phaseField_lip_of_smooth hsr hf
  obtain ⟨J,hJ⟩ := hF.lipschitzWith_of_hasCompactSupport hFc (by simp)
  obtain ⟨P,hP⟩ := hFc.exists_bound_of_continuous hF.continuous
  have hP0 := (norm_nonneg _).trans (hP 0)
  have hP' : ∀ z, F₀ z ≤ P := fun z => (le_abs_self _).trans (hP z)
  have hF1 : ∀ z, ‖fderiv ℝ F₀ z‖ ≤ J := fun _ => norm_fderiv_le_of_lipschitz ℝ hJ
  obtain ⟨M,hM,hM'⟩ := exists_bound_fderiv_sbump d
  obtain ⟨C,hC,hstrip⟩ := ang_strip hq hP0 hR1
  let G := angGrad d q s M C T c L J
  obtain ⟨a,ha,hReg⟩ := regular_scale hs0 hs hs' hM' (G + L) (R+1)
  let τ := min δ (min c a)
  have hτ : 0 < τ := lt_min hδ (lt_min hc ha)
  obtain ⟨η,hη,hcmp⟩ := ang_compare hs0 hs hF₀.1 hFc hJ hP' hT hf hΦ hK hR0 hR hτ
  obtain ⟨η',hη',hsmall⟩ := exists_eta_small (R := R+1) hs0 hs hP0 hT.le J K
  filter_upwards [ang_small hq hF₀ hF.continuous hc (lt_min hη hη') G] with n hn
  let ε := ((n:ℝ)+1)⁻¹
  let B := angCut q hq ε
  let m := ∫ z, B z * F₀ z
  let U := fun z => B z * F₀ z / m
  obtain ⟨hm,hgap,hε,hε1,hεc,hεs,hεG⟩ := hn
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hm
  have hB0 := angCut_nonneg q hq ε
  have hB1 := angCut_le_one q hq ε
  have hcmp' := hcmp B hB0 hB1 m hm (hgap.trans (min_le_left _ _))
  refine ⟨hm0,?_,fun g hg Ψ hΨ t ht z hz =>
    (((hcmp' T hT le_rfl g hg Ψ hΨ t ht).1 z hz).1.trans (min_le_left _ _))⟩

  obtain ⟨hp,hsU,hcU⟩ := normalized_cut hF₀ hF hFc (contDiff_angCut q hq ε) hB0 hm0 rfl
  have hiU : ∀ α z, U (phaseRotation q hq α z) = U z := by
    intro α z
    unfold U B
    rw [angCut_phaseRotation,hrot]
  have hg' := hgap.trans (min_le_right _ _)
  have hsml := hsmall m hm η' hη' le_rfl
  have hfact := cut_facts hs0 hs hF₀.1 hFc hJ hP' hB0 hB1 hm0 hf hΦ hK hR0 hR hη' hg' hsml
  have hrad := cut_flow_radius hs0 hs hF₀.1 hFc hJ hP' hB0 hB1 hm0 hf hΦ hK hR0 hR hη' hg' hsml
  refine lifespan_gt_of_facts (L := 2 * (L + 1 + angCoeff d s M * ε ^ ((d:ℝ)-(s+2)) * C))
    (Bρ := volume.real (closedBall (0 : Pos d) (R+1)) * (m⁻¹ * P))
    hs0 (by linarith) hp hsU hcU hR1
    (mul_nonneg measureReal_nonneg (mul_nonneg (inv_nonneg.mpr hm0.le) hP0)) ?_
  intro b hb hbT g hg t ht
  obtain ⟨hgr,hgρ⟩ := hfact b hb hbT g hg t ht
  refine ⟨hgr,hgρ,fun _ => ?_⟩
  obtain ⟨Ψ,hΨ⟩ := X5b.exists_charFlow hsr hb hg
  have hrot' := smoothSol_rot_invariant hsr hp hsU hcU hiU hb.le hg
  have hfb := LaneH.G4b.IsSmoothRieszSol.restrict hf le_rfl hbT
  have hΦb := LaneH.G4b.IsSmoothCharFlow.restrict hΦ le_rfl hbT
  have hφR : ∀ t ∈ Icc 0 b, ∀ z, F₀ z ≠ 0 → ‖Φ t z‖ ≤ R+1 := fun t ht z hz =>
    (hR t ⟨ht.1,ht.2.trans hbT⟩ z (subset_tsupport _ hz)).trans (le_add_of_nonneg_right zero_le_one)

  refine ang_flow (G₀ := J) (hq := hq) (ε := ε) hs0 hs hs' hγ hM' hC hb hbT hc hL hm
    hε hε1 hεc hεs hstrip hReg hεG (hF.of_le (by simp)) hF₀.1 (fun z => hP z) hF1
    hfb hg hrot' hΦb hΨ hφR (hrad b hb hbT g hg Ψ hΨ)
    (fun t ht => htr t ⟨ht.1,ht.2.trans hbT⟩) (fun t ht => hsl t ⟨ht.1,ht.2.trans hbT⟩) ?_ t ht
  intro u hu
  obtain ⟨hu1,hu2⟩ := hcmp' b hb hbT g hg Ψ hΨ u hu
  have hτc : τ ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hτa : τ ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨fun z hz => ⟨(hu1 z hz).1.trans hτc,(hu1 z hz).2⟩,fun z z' he => (hu2 z z' he).trans hτa⟩

#print axioms angular_life
end KineticRiesz.Impl.LaneE.C4
