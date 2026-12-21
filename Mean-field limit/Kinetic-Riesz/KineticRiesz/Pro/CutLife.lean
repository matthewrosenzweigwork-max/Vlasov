module
public import KineticRiesz.Pro.CutInvariant
public import KineticRiesz.Pro.CutFlow

/-! Support control for the transported uncut datum and passage to the lifespan criterion.
The radius proof uses the monotonicity argument in C4Facts.cut_facts. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric
open LaneA.LemEst
open scoped NNReal ENNReal
variable {d q : ℕ}

theorem cut_flow_radius {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {F₀ B : Phase d → ℝ} (hF₀0 : ∀ z, 0 ≤ F₀ z) (hF₀c : HasCompactSupport F₀) {L : ℝ≥0}
    (hL : LipschitzWith L F₀) {M : ℝ} (hM : ∀ z, F₀ z ≤ M) (hB0 : ∀ z, 0 ≤ B z)
    (hB1 : ∀ z, B z ≤ 1) {m : ℝ} (hm : 0 < m) {T : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 F₀ 0 T f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 T Φ) {K : ℝ≥0}
    (hV : ∀ u ∈ Icc (0 : ℝ) T,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {R₀ : ℝ} (hR₀0 : 0 ≤ R₀) (hR₀ : ∀ v ∈ Icc (0 : ℝ) T, ∀ z ∈ tsupport F₀, ‖Φ v z‖ ≤ R₀)
    {η : ℝ} (hη : 0 < η) (hηB : ∫ z, |B z * F₀ z / m - F₀ z| ≤ η)
    (hsmall : Real.exp (K * T) * (T * (unifOmega d s m M (R₀ + 1) η *
      Real.exp (unifRate d s L K T (R₀ + 1) * T))) ≤ 1 / 2) :
    ∀ b : ℝ, 0 < b → b ≤ T → ∀ g : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 (fun z => B z * F₀ z / m) 0 b g → ∀ Ψ, IsSmoothCharFlow s 1 g 0 b Ψ →
      ∀ t ∈ Icc (0 : ℝ) b, ∀ z, F₀ z ≠ 0 → ‖Ψ t z‖ ≤ R₀ + 1 := by
  intro b hb hbT g hg Ψ hΨ t ht z hz
  have hs := X5b.lemRange_of hs0 hsd
  have hfb := LaneH.G4b.IsSmoothRieszSol.restrict hf le_rfl hbT
  have hΦb := LaneH.G4b.IsSmoothCharFlow.restrict hΦ le_rfl hbT
  have hω0 : 0 ≤ unifOmega d s m M (R₀ + 1) η :=
    mul_nonneg (X5d.massConst_nonneg hsd _) (Real.rpow_nonneg hη.le _)
  have hsl0 : 0 ≤ sliceConst d s (R₀ + 1) := sliceConst_nonneg hsd _
  have hAb : unifRate d s L K b (R₀ + 1) ≤ unifRate d s L K T (R₀ + 1) := by
    unfold unifRate
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT K.2))
      (mul_nonneg hsl0 L.2)
  have hAb0 : 0 ≤ unifRate d s L K b (R₀ + 1) :=
    mul_nonneg (mul_nonneg hsl0 L.2) (Real.exp_pos _).le
  have hsmall_b : Real.exp (K * b) * (b * (unifOmega d s m M (R₀ + 1) η *
      Real.exp (unifRate d s L K b (R₀ + 1) * b))) ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT K.2)) ?_
      (mul_nonneg hb.le (mul_nonneg hω0 (Real.exp_pos _).le)) (Real.exp_pos _).le
    refine mul_le_mul hbT (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hω0)
      (mul_nonneg hω0 (Real.exp_pos _).le) (hb.le.trans hbT)
    exact mul_le_mul hAb hbT hb.le (hAb0.trans hAb)
  have hpath := exit_excl hs0 hsd hF₀0 hF₀c hL hM hB0 hB1 hm hb hfb hg hΦb hΨ
    (fun u hu => hV u ⟨hu.1, hu.2.trans hbT⟩) hR₀0
    (fun v hv z hz => hR₀ v ⟨hv.1, hv.2.trans hbT⟩ z hz) hη hηB hsmall_b
  obtain ⟨Y, Yi, -, -, hYinv, hΦY, -, -, -⟩ := flow_rep hs hb hfb hΦb
  exact hpath t ht t ⟨ht.1, le_rfl⟩ z (Yi t (Ψ t z))
    (by rw [hΦY t ht, (hYinv t).2]) (Or.inl hz)

theorem cut_life {s T : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {F : Phase d → ℝ} (hF : IsProbDensity F)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    {R M : ℝ} (hr : 0 ≤ R) (hm : 0 ≤ M) {K : ℝ≥0}
    (hfacts : ∀ b : ℝ, 0 < b → b ≤ T → ∀ g : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 F 0 b g → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, g t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (g t) y| ≤ M))
    (hV : ∀ b : ℝ, 0 < b → b ≤ T → ∀ g : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 F 0 b g → ∀ t ∈ Icc (0 : ℝ) b,
        LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (g t) z.1))) :
    ENNReal.ofReal T < smoothLifespanFwd s 1 F := by
  refine lifespan_gt_of_facts (L := K) hs0 (by linarith) hF hs hc hr hm ?_
  intro b hb hbT g hg t ht
  obtain ⟨h1, h2⟩ := hfacts b hb hbT g hg t ht
  refine ⟨h1, h2, fun _ x => ?_⟩
  have hE : LipschitzWith K (rieszFieldSmooth s (g t)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := (hV b hb hbT g hg t ht).dist_le_mul (x, 0) (y, 0)
    simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), max_eq_left (dist_nonneg)] using h
  exact norm_fderiv_le_of_lipschitz ℝ hE

theorem cut_small {s : ℝ} (hsd : s + 1 < d) (q : ℕ) {R M₀ M₁ C Kb X : ℝ}
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hKb : 0 ≤ Kb) (hX : 0 ≤ X) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ m : ℝ, m ≤ 1 →
      1 - m ≤ M₀ * q * (16 * (2 * R) ^ (d - 2)) ^ 2 * δ ^ 4 →
      1 / 2 ≤ m ∧ 2 * (1 - m) ≤ η ∧
      cutErr d q s m R M₀ M₁ (2 * δ) C (Kb / δ) * X ≤ 1 / 2 := by
  let D := 2 * (M₀ * q * (16 * (2 * R) ^ (d - 2)) ^ 2)
  let P := (q : ℝ) * ((2 * (2 * (2 * C))) ^ 2 * (2 * R) ^ (d - 2))
  let Q := remConst (fieldRhoConst d s R) (fieldC1Const d s R) M₀ M₁ (C * C) Kb D P
  have hD : 0 ≤ D := by unfold D; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hρ : 0 ≤ fieldRhoConst d s R := by
    unfold fieldRhoConst; have := LaneA.nearConst_nonneg (d := d) hsd; positivity
  have h1 : 0 ≤ fieldC1Const d s R := mul_nonneg hρ measureReal_nonneg
  have hQ : 0 ≤ Q := by unfold Q remConst; rw [← sq C]; positivity
  obtain ⟨δ₁, hδ₁, hδ₁', hQδ⟩ := exists_delta0 hQ hX
  refine ⟨min δ₁ (min 1 η / (D + 1)), by positivity, fun δ hδ hδ' m hm hloss => ?_⟩
  obtain ⟨hδa, hδb⟩ := le_min_iff.mp hδ'
  have hd := hδa.trans hδ₁'
  have h4 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hd (by norm_num)
  have h2 : 2 * (1 - m) ≤ D * δ ^ 2 := by
    exact (mul_le_mul_of_nonneg_left hloss zero_le_two).trans
      ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_left h4 hD))
  have h3 : D * δ ^ 2 ≤ min 1 η := by
    have he := (le_div_iff₀ (by positivity : 0 < D + 1)).mp hδb
    exact (mul_le_mul_of_nonneg_left (show δ ^ 2 ≤ δ by nlinarith) hD).trans (by nlinarith)
  have hm' : 1 / 2 ≤ m := by linarith [(le_min_iff.mp h3).1]
  refine ⟨hm', h2.trans (le_min_iff.mp h3).2, ?_⟩
  apply le_trans _ (hQδ δ hδ hδa)
  apply mul_le_mul_of_nonneg_right _ hX
  unfold cutErr
  rw [show (q : ℝ) * ((2 * (2 * (2 * δ * C))) ^ 2 * (2 * R) ^ (d - 2)) = P * δ ^ 2 by
    unfold P; ring]
  exact remainder_le hρ h1 hM₀ hM₁ (mul_self_nonneg C) hKb hD hP hδ hd
    ((abs_inv_sub_one_le hm' hm).trans h2)

end KineticRiesz.Impl.LaneE.C4
