module

public import KineticRiesz.Impl.LaneE.C4Exit
public import KineticRiesz.Impl.LaneH.G4b.ExitBasic

/-!
# th:main approximation chain, C4.1 node H1.f part 2: uniform facts for every cut solution (source l.5334-5348)

For every smooth solution of the cut datum `B F₀ / m` on `[0,b]`, `b ≤ T`: support in the phase ball of radius `R₀ + 1`
(C4Exit.exit_excl, after restricting the reference solution to `[0,b]` with LaneH.G4b's restriction lemmas) and spatial
density `≤ |B_{R₀+1}| m⁻¹ M`. With an above-Coulomb field-gradient bound (H2/H3) these are the `hfacts` of
C4Life.lifespan_gt_of_facts.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- H1.f part 2: the support and spatial-density facts of `n6_top_of_facts` for EVERY smooth solution of the cut datum
`B F₀ / m` on `[0,b]`, `b ≤ T`, uniformly in `b` and with constants independent of `B` (support radius `R₀ + 1` from
exit_excl; density `≤ |B_{R₀+1}| m⁻¹ M`). The remaining (above-Coulomb) field-gradient fact comes from H2/H3. -/
theorem cut_facts {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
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
      IsSmoothRieszSol s 1 (fun z => B z * F₀ z / m) 0 b g → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, g t z ≠ 0 → ‖z‖ ≤ R₀ + 1) ∧
        (∀ y, |spatialDensity (g t) y| ≤ volume.real (closedBall (0 : Pos d) (R₀ + 1)) * (m⁻¹ * M)) := by
  intro b hb hbT g hg t ht
  have hs := X5b.lemRange_of hs0 hsd
  obtain ⟨Ψ, hΨ⟩ := X5b.exists_charFlow hs hb hg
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
  obtain ⟨Z, Zi, -, -, hZinv, hΨZ, -, -, hgrep, -⟩ := cut_transport hs hb hg hΨ
  have hsupp : ∀ z, g t z ≠ 0 → ‖z‖ ≤ R₀ + 1 := fun z hz => by
    have hF : F₀ (Zi t z) ≠ 0 := fun h0 => hz (by rw [hgrep t ht z, h0]; ring)
    have h := hpath t ht t ⟨ht.1, le_rfl⟩ (Zi t z) (Yi t z)
      (by rw [hΨZ t ht, hΦY t ht, (hZinv t).2 z, (hYinv t).2 z]) (Or.inl hF)
    rwa [hΨZ t ht, (hZinv t).2 z] at h
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.2 hm.le
  have hg0 : ∀ z, 0 ≤ g t z := fun z => by
    rw [hgrep t ht z]; exact mul_nonneg hmi (mul_nonneg (hB0 _) (hF₀0 _))
  have hgM : ∀ z, g t z ≤ m⁻¹ * M := fun z => by
    rw [hgrep t ht z]
    have h1 : B (Zi t z) * F₀ (Zi t z) ≤ M := by
      calc B (Zi t z) * F₀ (Zi t z) ≤ 1 * F₀ (Zi t z) :=
            mul_le_mul_of_nonneg_right (hB1 _) (hF₀0 _)
        _ ≤ M := by rw [one_mul]; exact hM _
    exact mul_le_mul_of_nonneg_left h1 hmi
  refine ⟨hsupp, fun y => ?_⟩
  have hg' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) (fun z => B z * F₀ z / m) 0 b g := hg
  have hint := hg'.density_integrable t ht y
  have hpt : ∀ v, g t (y, v) ≤ (closedBall (0 : Pos d) (R₀ + 1)).indicator (fun _ => m⁻¹ * M) v := fun v => by
    by_cases hv : v ∈ closedBall (0 : Pos d) (R₀ + 1)
    · rw [indicator_of_mem hv]; exact hgM _
    · rw [indicator_of_notMem hv]
      by_contra hlt
      have hne : g t (y, v) ≠ 0 := fun h0 => hlt (by rw [h0])
      apply hv
      rw [mem_closedBall, dist_zero_right]
      exact (norm_snd_le ((y, v) : Phase d)).trans (hsupp _ hne)
  have hii : Integrable ((closedBall (0 : Pos d) (R₀ + 1)).indicator (fun _ => m⁻¹ * M)) :=
    (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator measurableSet_closedBall
  have hnn : 0 ≤ spatialDensity (g t) y := integral_nonneg fun v => hg0 _
  rw [abs_of_nonneg hnn]
  calc spatialDensity (g t) y = ∫ v, g t (y, v) := rfl
    _ ≤ ∫ v, (closedBall (0 : Pos d) (R₀ + 1)).indicator (fun _ => m⁻¹ * M) v :=
        integral_mono hint hii hpt
    _ = volume.real (closedBall (0 : Pos d) (R₀ + 1)) * (m⁻¹ * M) := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]

end KineticRiesz.Impl.LaneE.C4
