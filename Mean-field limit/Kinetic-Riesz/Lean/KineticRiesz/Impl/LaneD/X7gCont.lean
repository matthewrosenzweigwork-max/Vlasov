module

public import KineticRiesz.Impl.LaneE.N6Gen
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Impl.LaneA.LemLocal
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd

/-!
# X7g.1: a velocity bound gives global smooth existence (source l.8725-8733, l.8872, l.9400-9415)

"If `P` bounds the velocity increments from time zero, eq:envelope and transport give
`‖ρ_f(t)‖_∞ ≤ C(1+P)^d`. This controls both `F` and `∇F` in dimensions at least three" (l.8728-8733), and
"this proves Corollary cor:global by the continuation criterion above" (l.8872).

CONDITIONAL implication node (distinct name; never a provider): the hypothesis `hP` is the output shape of
eq:globalP / eq:inversecube (nodes GP.6, IC.10), uniform in `b ≤ T`, in the solution and in its flow.

Route: transport along the smooth characteristic flow (H's `charFlow_eq_flow_mp`: `f t ∘ Y t = f₀`, with
inverse `Yi`) gives a support radius and a density bound from `P`; for `s ≤ d - 2` these are the facts
consumed by E's `N6Top.n6_top_of_facts`, which bounds the field to order 6; clause (5) of the sealed
lem:local (staged proof `Impl.LaneA.lem_local`) then excludes a finite lifespan. The `b = 0` branch is
E's (X5sLife, LemEstAngMom).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Transport facts along a smooth solution on `[0,b]` with velocity increments at most `P`:
nonnegativity, a support radius and a density bound. -/
theorem facts_of_velBound {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) {R0 M0 P : ℝ} (hP0 : 0 ≤ P)
    (hR0 : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R0) (hM0 : ∀ z, f₀ z ≤ M0) (hM00 : 0 ≤ M0)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    (hPb : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) :
    ∀ t ∈ Icc (0 : ℝ) b,
      (∀ z, f t z ≠ 0 → ‖z‖ ≤ R0 + (R0 + P) * b + (R0 + P)) ∧
      (∀ y, |spatialDensity (f t) y| ≤ volume.real (closedBall (0 : Pos d) (R0 + P)) * M0) := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  obtain ⟨Y, Yi, -, -, hinv, hconst, hΦY, -⟩ :=
    LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hR00 : ∀ z, f₀ z ≠ 0 → 0 ≤ R0 := fun z hz => (norm_nonneg z).trans (hR0 z hz)
  -- value through the inverse flow
  have hval : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, f t z = f₀ (Yi t z) := fun t ht z => by
    conv_lhs => rw [← (hinv t).2 z]
    exact hconst t ht _
  have hpt : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, Φ t (Yi t z) = z := fun t ht z => by
    rw [hΦY t ht]; exact (hinv t).2 z
  -- velocity and position along a characteristic from the support
  have hvel : ∀ t ∈ Icc (0 : ℝ) b, ∀ w : Phase d, ‖w‖ ≤ R0 → ‖(Φ t w).2‖ ≤ R0 + P :=
    fun t ht w hw => by
      have h1 := hPb t ht w
      have h2 : ‖w.2‖ ≤ R0 := (norm_snd_le w).trans hw
      calc ‖(Φ t w).2‖ = ‖((Φ t w).2 - w.2) + w.2‖ := by rw [sub_add_cancel]
        _ ≤ ‖(Φ t w).2 - w.2‖ + ‖w.2‖ := norm_add_le _ _
        _ ≤ R0 + P := by linarith
  have hpos : ∀ t ∈ Icc (0 : ℝ) b, ∀ w : Phase d, ‖w‖ ≤ R0 →
      ‖(Φ t w).1 - w.1‖ ≤ (R0 + P) * t := fun t ht w hw => by
    have hder : ∀ u ∈ Icc (0 : ℝ) b, HasDerivWithinAt (fun u => (Φ u w).1) (Φ u w).2 (Icc 0 b) u :=
      fun u hu => by
        have h := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u
          (hΦ'.2 w u hu)
        exact h
    have := norm_image_sub_le_of_norm_deriv_le_segment' hder
      (fun u hu => hvel u (Ico_subset_Icc_self hu) w hw) t ht
    simpa [hΦ'.1 w] using this
  intro t ht
  refine ⟨fun z hz => ?_, fun y => ?_⟩
  · rw [hval t ht z] at hz
    set w := Yi t z with hw
    have hwR := hR0 w hz
    have hz' : z = Φ t w := (hpt t ht z).symm
    have h1 := hpos t ht w hwR
    have h2 := hvel t ht w hwR
    have hR0n := hR00 w hz
    have htb : (R0 + P) * t ≤ (R0 + P) * b := mul_le_mul_of_nonneg_left ht.2 (by linarith)
    rw [hz']
    refine (norm_prod_le_iff).2 ⟨?_, ?_⟩
    · have h3 : ‖w.1‖ ≤ R0 := (norm_fst_le w).trans hwR
      calc ‖(Φ t w).1‖ = ‖((Φ t w).1 - w.1) + w.1‖ := by rw [sub_add_cancel]
        _ ≤ ‖(Φ t w).1 - w.1‖ + ‖w.1‖ := norm_add_le _ _
        _ ≤ R0 + (R0 + P) * b + (R0 + P) := by nlinarith
    · have : 0 ≤ (R0 + P) * b := mul_nonneg (by linarith) hb.le
      linarith
  · have hnn : ∀ v, 0 ≤ f t (y, v) := fun v => by rw [hval t ht]; exact hf0 _
    have hle : ∀ v, f t (y, v) ≤ (closedBall (0 : Pos d) (R0 + P)).indicator (fun _ => M0) v := by
      intro v
      rw [hval t ht]
      by_cases h0 : f₀ (Yi t (y, v)) = 0
      · rw [h0]
        exact Set.indicator_nonneg (fun _ _ => hM00) v
      · have hwR := hR0 _ h0
        have h2 := hvel t ht _ hwR
        rw [hpt t ht (y, v)] at h2
        rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 h2)]
        exact hM0 _
    have hint : Integrable ((closedBall (0 : Pos d) (R0 + P)).indicator (fun _ => M0)) :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    have hI : spatialDensity (f t) y ≤ volume.real (closedBall (0 : Pos d) (R0 + P)) * M0 := by
      unfold spatialDensity
      calc ∫ v, f t (y, v) ≤ ∫ v, (closedBall (0 : Pos d) (R0 + P)).indicator (fun _ => M0) v :=
            integral_mono_of_nonneg (ae_of_all _ hnn) hint (ae_of_all _ hle)
        _ = volume.real (closedBall (0 : Pos d) (R0 + P)) * M0 := by
            rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    have h0 : 0 ≤ spatialDensity (f t) y := integral_nonneg hnn
    rw [abs_of_nonneg h0]
    exact hI

/-- **X7g.1** (CONDITIONAL; not a provider). A velocity-increment bound, uniform on every finite time interval,
gives a global smooth solution for `C_c^∞` data when `0 < s ≤ d - 2` (κ = 1). -/
theorem smoothLifespanFwd_eq_top_of_velBound {s : ℝ} (hs0 : 0 < s) (hsd : s ≤ (d : ℝ) - 2)
    {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcs : HasCompactSupport f₀)
    (hP : ∀ T : ℝ, ∃ P : ℝ, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 b Φ →
        ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) :
    smoothLifespanFwd s 1 f₀ = ⊤ := by
  have hsd1 : s < (d : ℝ) - 1 := by linarith
  have hsd2 : s + 1 < d := by linarith
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have h5 := ((KineticRiesz.Impl.LaneA.lem_local s hs f₀ hf₀ (Or.inl ⟨hsm, hcs⟩)).2.2.2 hcs 1).1
  by_contra hL
  have hLt : smoothLifespanFwd s 1 f₀ < ⊤ := lt_top_iff_ne_top.2 hL
  apply h5 hLt
  set T : ℝ := (smoothLifespanFwd s 1 f₀).toReal with hTdef
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  obtain ⟨P, hPT⟩ := hP T
  set P' : ℝ := max P 0 with hP'
  have hP'0 : 0 ≤ P' := le_max_right _ _
  -- data bounds
  obtain ⟨R1, hR1⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hR1' : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R1 := fun z hz =>
    mem_closedBall_zero_iff.1 (hR1 (subset_tsupport _ hz))
  set R0 : ℝ := max R1 0 with hR0def
  have hR0 : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R0 := fun z hz => (hR1' z hz).trans (le_max_left _ _)
  have hR00 : 0 ≤ R0 := le_max_right _ _
  obtain ⟨M1, hM1⟩ := hsm.continuous.bddAbove_range_of_hasCompactSupport hcs
  set M0 : ℝ := max M1 0 with hM0def
  have hM0 : ∀ z, f₀ z ≤ M0 := fun z => (hM1 ⟨z, rfl⟩).trans (le_max_left _ _)
  have hM00 : 0 ≤ M0 := le_max_right _ _
  set R : ℝ := R0 + (R0 + P') * T + (R0 + P') with hRdef
  set Bρ : ℝ := volume.real (closedBall (0 : Pos d) (R0 + P')) * M0 with hBdef
  have hRn : 0 ≤ R := by
    have : 0 ≤ (R0 + P') * T := mul_nonneg (by linarith) hT0
    linarith
  have hBn : 0 ≤ Bρ := mul_nonneg measureReal_nonneg hM00
  have hfacts : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
        ((d : ℝ) - 2 < s → ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ (0 : ℝ)) := by
    intro b hb hbT f hf t ht
    obtain ⟨Φ, hΦ⟩ := KineticRiesz.Impl.LaneE.X5b.exists_charFlow hs hb hf
    have hPb : ∀ u ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ u z).2 - z.2‖ ≤ P' := fun u hu z =>
      (hPT b hb hbT f hf Φ hΦ u hu z).trans (le_max_left _ _)
    obtain ⟨hsup, hden⟩ := facts_of_velBound hs hf₀.1 hP'0 hR0 hM0 hM00 hb hf hΦ hPb t ht
    refine ⟨fun z hz => (hsup z hz).trans ?_, hden, fun h => absurd h (by linarith)⟩
    have : (R0 + P') * b ≤ (R0 + P') * T := mul_le_mul_of_nonneg_left hbT (by linarith)
    linarith
  obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneE.N6Top.n6_top_of_facts hs0.le hsd1 hRn hBn hsm hcs hfacts
  obtain ⟨C0, -, hC0⟩ := KineticRiesz.Impl.LaneE.N6Top.exists_bound_upto hsm hcs 6
  refine ⟨max R R1, max B (KineticRiesz.Impl.LaneE.N6Top.fieldC d s R1 * C0),
    fun b hbL f hf t ht => ?_⟩
  have hbT : (b : ℝ) ≤ T := by
    have h1 : ((b : ℝ≥0∞)).toReal ≤ (smoothLifespanFwd s 1 f₀).toReal :=
      (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hLt.ne).2 hbL.le
    simpa using h1
  rcases (b.2 : (0 : ℝ) ≤ b).lt_or_eq with hb0 | hb0
  · obtain ⟨h1, h2⟩ := hB b hb0 hbT f hf t ht
    exact ⟨h1.trans (closedBall_subset_closedBall (le_max_left _ _)),
      fun i hi x => (h2 i hi x).trans (le_max_left _ _)⟩
  · -- `b = 0`: `f 0 = f₀`
    have ht0 : t = 0 := le_antisymm (ht.2.trans hb0.symm.le) ht.1
    have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
    rw [ht0, hf'.initial]
    refine ⟨(closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (hR1' z hz))
      isClosed_closedBall).trans (closedBall_subset_closedBall (le_max_right _ _)),
      fun i hi x => ?_⟩
    exact (KineticRiesz.Impl.LaneE.N6Top.norm_iteratedFDeriv_rieszFieldSmooth_le hs0.le hsd2 i hsm hcs
      hR1' (hC0 i hi) x).trans (le_max_right _ _)

end KineticRiesz.Impl.LaneD.X7g
