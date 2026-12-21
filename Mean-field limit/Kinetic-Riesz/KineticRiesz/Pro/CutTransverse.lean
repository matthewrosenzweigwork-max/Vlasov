module
public import KineticRiesz.Pro.CutLife

/-! Exclusion of small transverse positions and velocities, lines 5354–5382. -/

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric
open LaneA.LemEst
open scoped NNReal ENNReal
variable {d q : ℕ}

/-- The smallness threshold works for every solution of the normalized cut on every
subinterval, including when the maximal lifetime was initially unknown. -/
theorem transCut_life {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (hq : 2 * q ≤ d)
    {T : ℝ} (hT : 0 < T) {F : Phase d → ℝ} (hp : IsProbDensity F)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (hi : ∀ α z, F (phaseRotation q hq α z) = F z)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 F 0 T f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      let m := ∫ z, transCut q hq δ z * F z
      let G := fun z => transCut q hq δ z * F z / m
      1 / 2 ≤ m ∧ m ≤ 1 ∧ IsProbDensity G ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧
      HasCompactSupport G ∧ (∀ α z, G (phaseRotation q hq α z) = G z) ∧
      ENNReal.ofReal T < smoothLifespanFwd s 1 G ∧
      ∀ z ∈ tsupport G, ∀ k : Fin q, δ ^ 2 ≤ planeSq hq k z := by
  have hs := X5b.lemRange_of hs0 hsd
  obtain ⟨Φ, hΦ⟩ := X5b.exists_charFlow hs hT hf
  obtain ⟨Y, -, hYc, -, -, hY, -, -, -⟩ := flow_rep hs hT hf hΦ
  obtain ⟨S, hS⟩ := (isCompact_Icc.prod (show IsCompact (tsupport F) from hFc) :
    IsCompact (Icc (0 : ℝ) T ×ˢ tsupport F)).exists_bound_of_continuousOn hYc.continuousOn
  let R := max S 0
  have hr : 0 ≤ R := le_max_right _ _
  have hr1 : 0 ≤ R + 1 := by positivity
  have hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ z ∈ tsupport F, ‖Φ t z‖ ≤ R := by
    intro t ht z hz
    rw [hY t ht]
    exact (hS (t,z) ⟨ht,hz⟩).trans (le_max_left _ _)
  have hR0 : ∀ z, F z ≠ 0 → ‖z‖ ≤ R + 1 := by
    intro z hz
    have he : Φ 0 z = z := (show IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 T Φ from hΦ).1 z
    have hrz := hR 0 ⟨le_rfl, hT.le⟩ z (subset_tsupport _ hz)
    rw [he] at hrz
    exact hrz.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨L, hL⟩ := hF.lipschitzWith_of_hasCompactSupport hFc (by simp)
  obtain ⟨L', hL'⟩ := (hF.fderiv_right (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport
    (hFc.fderiv ℝ) one_ne_zero
  obtain ⟨M', hM'⟩ := hFc.isCompact.exists_bound_of_continuousOn hF.continuous.continuousOn
  let M₀ := max M' 0
  have hm₀ : 0 ≤ M₀ := le_max_right _ _
  have h0 : ∀ z, F z ≤ M₀ := by
    intro z
    by_cases hz : F z = 0
    · rwa [hz]
    exact (le_abs_self _).trans ((show |F z| ≤ M' from hM' z (subset_tsupport _ hz)).trans (le_max_left _ _))
  obtain ⟨K, hK⟩ := phaseField_lip_of_smooth hs hf
  obtain ⟨M, hm, hM⟩ := sol_second_diff hs hf
  obtain ⟨Kb, hkb, hKb⟩ := exists_norm_fderiv_transCut_le hq
  let C := Real.exp (((K + 1 : ℝ≥0) : ℝ) * T)
  let X := Real.exp (bootConst (fieldC1Const d s (R + 1)) L L' M (C * C) (Real.exp (K * T)) T * T)
  obtain ⟨η, hη, he⟩ := exists_eta_small (R := R + 1) hs0 hsd hm₀ hT.le L K
  obtain ⟨δ₀, hδ₀, hd⟩ := cut_small (C := C) (X := X) hsd q hr1 hm₀ L.2 hkb (Real.exp_pos _).le hη
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  let B := transCut q hq δ
  let m := ∫ z, B z * F z
  let G := fun z => B z * F z / m
  obtain ⟨hm1, hm4⟩ := transCut_mass hq hr1 hp.1 h0 hR0 hp.2.1 hp.2.2 hδ
  obtain ⟨hm2, hη', hsmall⟩ := hd δ hδ hδ' m hm1 hm4
  have hmp : 0 < m := lt_of_lt_of_le (by norm_num) hm2
  have hB := contDiff_transCut hq δ
  have hb0 := transCut_nonneg hq δ
  have hb1 := transCut_le_one hq δ
  obtain ⟨hgp, hgs, hgc⟩ := normalized_cut hp hF hFc hB hb0 hmp rfl
  have hgi : ∀ α z, G (phaseRotation q hq α z) = G z := by
    intro α z
    unfold G B
    rw [transCut_rot, hi]
  have hmass := (cut_L1_le hp.1 hp.2.1 hp.2.2 hb0 hb1 hB.continuous.measurable rfl hmp).trans hη'
  have hsml := he m hm2 η hη le_rfl
  have hrad := cut_flow_radius hs0 hsd hp.1 hFc hL h0 hb0 hb1 hmp hf hΦ hK hr hR hη hmass hsml
  have hfacts := cut_facts hs0 hsd hp.1 hFc hL h0 hb0 hb1 hmp hf hΦ hK hr hR hη hmass hsml
  refine ⟨hm2, hm1, hgp, hgs, hgc, hgi, ?_, ?_⟩
  · refine cut_life (K := K + 1) hs0 hsd hgp hgs hgc hr1
      (mul_nonneg measureReal_nonneg (mul_nonneg (inv_nonneg.mpr hmp.le) hm₀)) hfacts ?_
    intro b hb hbT g hg u hu
    obtain ⟨Ψ, hΨ⟩ := X5b.exists_charFlow hs hb hg
    have hrot := smoothSol_rot_invariant hs hgp hgs hgc hgi hb.le hg
    have hfb := LaneH.G4b.IsSmoothRieszSol.restrict hf le_rfl hbT
    have hΦb := LaneH.G4b.IsSmoothCharFlow.restrict hΦ le_rfl hbT
    have hsub : Icc (0 : ℝ) b ⊆ Icc 0 T := Icc_subset_Icc le_rfl hbT
    have hctrl := cut_flow_control (M₁ := L) (M₂ := L') (C := C) (K := K)
      hs0 hsd hq hb hbT (hF.of_le (by simp)) (hB.of_le (by simp)) (by positivity : 0 ≤ 2 * δ)
      hr1 L'.2 (fun z => ⟨hb0 z, hb1 z⟩) (hKb δ hδ) (fun _ => exists_plane_small hq hδ)
      (fun z => by rw [abs_of_nonneg (hp.1 z)]; exact h0 z)
      (fun _ => norm_fderiv_le_of_lipschitz ℝ hL)
      (fun x y => by simpa only [dist_eq_norm] using hL'.dist_le_mul x y)
      hR0 hfb hg hrot hΦb hΨ (fun t ht => hK t (hsub ht))
      (fun t ht z hz => (hR t (hsub ht) z (subset_tsupport _ hz)).trans (le_add_of_nonneg_right zero_le_one))
      (hrad b hb hbT g hg Ψ hΨ) hm (fun t ht => hM t (hsub ht)) rfl hsmall
    exact (hctrl u hu).1
  · intro z hz k
    have hsub : tsupport G ⊆ {w | δ ^ 2 ≤ planeSq hq k w} := by
      apply closure_minimal _ (isClosed_le continuous_const (contDiff_planeSq hq k).continuous)
      intro w hw
      exact transverse_gap hq hδ (fun h => hw (by simp [G, B, h])) k
    exact hsub hz

#print axioms transCut_life
end KineticRiesz.Impl.LaneE.C4
