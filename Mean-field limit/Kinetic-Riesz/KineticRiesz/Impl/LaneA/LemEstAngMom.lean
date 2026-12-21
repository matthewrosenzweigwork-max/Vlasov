module

public import KineticRiesz.Impl.LaneA.LemEstTangent
public import KineticRiesz.Impl.LaneA.LemEstAxes
public import KineticRiesz.Impl.LaneE.B2Cond
public import KineticRiesz.Impl.LaneA.LemLocal

/-!
# lem:est LE-3a, part 3, LE-3 and LE-4: conserved angular momenta, the axes, and conjunct C1 (l.3966-3977)

"The density and field are invariant and equivariant, respectively, and the field is radial in each plane. Thus each `ℓ_j`
is conserved, while speeds remain bounded."

* General form (for any rotation-invariant smooth compactly supported probability density, consumable by C4 H3):
  `smoothSol_rot_invariant` (lem:local uniqueness applied to `f t ∘ O_α`, LemEstRot) and `angMom_conserved_of_smoothSol`
  (`d/dt ℓ_j = x_a E_b - x_b E_a = ⟨E, J_j x⟩ = 0` along the smooth characteristic flow, LemEstTangent).
* Bump form: `angMom_conserved` along every `IsRieszCharSol` on `[0,T_*]`, `T_* < T_max`. The identification of `Φ` with the
  characteristic flow of the smooth solution reuses E's B2Cond argument (Impl/LaneE/B2Cond.lean, both branches; provenance E,
  same lemmas X5b.exists_charFlow, X5b.isRieszCharSol_of_smooth, LaneA.rieszCharSol_eqOn_of_bump, N6Top.n6_top), with the
  lem:local proposition discharged by the staged proof `KineticRiesz.Impl.LaneA.lem_local` (as in B2Export).
* LE-3 `lemEst_axes`: positions bounded and away from the axes (LemEstAxes with the conservation above).
* LE-4 `lemEst_C1`: frozen conjunct C1 of `lem_est`, verbatim.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneA.LemEst

open Set MeasureTheory Metric Filter Topology
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open scoped NNReal ENNReal

variable {d q : ℕ}

/-- Rotation invariance of the smooth solution with invariant data (lem:local uniqueness). -/
theorem smoothSol_rot_invariant {s b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {hq : 2 * q ≤ d}
    {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hcs : HasCompactSupport f₀) (hinv : ∀ α z, f₀ (phaseRotation q hq α z) = f₀ z) (hb : 0 ≤ b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ α z, f t (phaseRotation q hq α z) = f t z := by
  intro t ht α z
  have hLL := KineticRiesz.Impl.LaneA.lem_local s hs f₀ hf₀ (Or.inl ⟨hsm, hcs⟩)
  have h := (hLL.1 1).2 0 b le_rfl hb f _ hf (isSmoothRieszSol_rot α (hinv α) hf) t ht
  exact (congrFun h z).symm

theorem Icc_mem_nhdsGE_of_mem' {a b x : ℝ} (hx : x ∈ Ico a b) : Icc a b ∈ 𝓝[Ici x] x :=
  mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hx.2, fun _ hy => ⟨hx.1.trans hy.2, hy.1.le⟩⟩

/-- **LE-3a (general form).** Along the smooth characteristic flow of a rotation-invariant smooth compactly supported
solution, every angular momentum `ℓ_j` is conserved. -/
theorem angMom_conserved_of_smoothSol {s b : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {hq : 2 * q ≤ d}
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    (hinv : ∀ t ∈ Icc (0 : ℝ) b, ∀ α z, f t (phaseRotation q hq α z) = f t z)
    (hsupp : ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) b, tsupport (f t) ⊆ closedBall 0 R)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ z j, angMom q hq j (Φ t z) = angMom q hq j z := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨R, hR⟩ := hsupp
  -- the field has no tangential part at every time
  have htan : ∀ t ∈ Icc (0 : ℝ) b, ∀ (j : Fin q) x,
      inner ℝ (rieszFieldSmooth s (f t) x) (jvec hq j x) = 0 := by
    intro t ht j x
    have hsl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) :=
      KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
    have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C := by
      intro k L
      obtain ⟨C, hC⟩ := hf'.decay k L
      exact ⟨C, fun _ z => hC t ht z k le_rfl⟩
    have hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity (f t)) :=
      (KineticRiesz.Impl.LaneD.SpatialDecay.decayAll_spatialDensity (ι := Unit) (fun _ => hsl) hdec 0).1 ()
    have hρc : HasCompactSupport (spatialDensity (f t)) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) (fun w hw => ?_)
      have hz : ∀ v : Pos d, f t (w, v) = 0 := fun v => by
        refine image_eq_zero_of_notMem_tsupport (fun hm => hw ?_)
        have h1 := hR t ht hm
        rw [mem_closedBall_zero_iff] at h1 ⊢
        exact (norm_fst_le _).trans h1
      simp only [spatialDensity, hz, integral_zero]
    have hρi : ∀ θ w, spatialDensity (f t) (planeRotation q hq (Pi.single j θ) w) = spatialDensity (f t) w := by
      intro θ w
      rw [← spatialDensity_rot q hq (Pi.single j θ) (f t) w]
      congr 1
      funext z
      exact hinv t ht _ z
    exact inner_rieszFieldSmooth_jvec hs0 hsd hq j (hρs.of_le (by simp)) hρc hρi x
  intro t ht z j
  -- derivative of `ℓ_j` along the flow
  set ℓ : ℝ → ℝ := fun u => angMom q hq j (Φ u z) with hℓ
  have hder : ∀ u ∈ Icc (0 : ℝ) b, HasDerivWithinAt ℓ 0 (Icc 0 b) u := by
    intro u hu
    have hΦu := hΦ.2 z u hu
    set D : Phase d := ((Φ u z).2, (1 : ℝ) • rieszFieldSmooth s (f u) (Φ u z).1 + (fun _ _ => (0 : Pos d)) u (Φ u z).1)
      with hD
    have hc : ∀ c : Fin d, HasDerivWithinAt (fun w => (Φ w z).1.ofLp c) (D.1.ofLp c) (Icc 0 b) u := fun c =>
      (((EuclideanSpace.proj c : Pos d →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))).hasFDerivAt.comp_hasDerivWithinAt
        u hΦu)
    have hv : ∀ c : Fin d, HasDerivWithinAt (fun w => (Φ w z).2.ofLp c) (D.2.ofLp c) (Icc 0 b) u := fun c =>
      (((EuclideanSpace.proj c : Pos d →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))).hasFDerivAt.comp_hasDerivWithinAt
        u hΦu)
    have h := ((hc (ixA hq j)).mul (hv (ixB hq j))).sub ((hc (ixB hq j)).mul (hv (ixA hq j)))
    have hzero := htan u hu j (Φ u z).1
    rw [inner_jvec] at hzero
    refine h.congr_deriv ?_
    simp only [hD, one_smul, add_zero]
    linear_combination hzero
  have hcont : ContinuousOn ℓ (Icc 0 b) := fun u hu => (hder u hu).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun u hu => (hder u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem' hu))
  have := hconst t ht
  simp only [hℓ, hΦ.1 z] at this
  exact this

/-- An `IsRieszCharSol` on `[0,T_*]` (bump data) puts `T_*` below the smooth forward lifespan (E's B2Cond, second branch). -/
theorem ofReal_lt_smoothLifespanFwd (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {hq : 2 * q ≤ d}
    {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ENNReal.ofReal Tst < smoothLifespanFwd s 1 f₀ := by
  have hsd1 : s + 1 < d := by linarith
  have hs := KineticRiesz.Impl.LaneE.X5b.lemRange_of hs0 hsd1
  have hf0 : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := LaneA.bumpWith_contDiff hbump
  have hint : Integrable f₀ := LaneA.bumpWith_integrable hbump
  have hprob : IsProbDensity f₀ := ⟨hf0, hint, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hint.aestronglyMeasurable,
      hbump.2.2.2.2.2.2, ENNReal.toReal_one]⟩
  have h5 := ((KineticRiesz.Impl.LaneA.lem_local s hs f₀ hprob (Or.inl ⟨hsm, hcs⟩)).2.2.2 hcs 1).1
  by_contra hL
  have hL' := not_lt.1 hL
  apply h5 (lt_of_le_of_lt hL' ENNReal.ofReal_lt_top)
  obtain ⟨R, B, hRB⟩ := KineticRiesz.Impl.LaneE.N6Top.n6_top hd hs0 hsd hbump hΦ
  obtain ⟨R0, hR0⟩ := LaneA.bumpWith_support hbump
  obtain ⟨C0, -, hC0⟩ := KineticRiesz.Impl.LaneE.N6Top.exists_bound_upto hsm hcs 6
  refine ⟨max R R0, max B (KineticRiesz.Impl.LaneE.N6Top.fieldC d s R0 * C0), fun b hbL f hf t ht => ?_⟩
  have hbT : (b : ℝ) ≤ Tst := by
    have h1 := lt_of_lt_of_le hbL hL'
    rw [← ENNReal.ofReal_coe_nnreal] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.2).1 h1).le
  rcases (b.2 : (0 : ℝ) ≤ b).lt_or_eq with hb0 | hb0
  · obtain ⟨h1, h2⟩ := hRB b hb0 hbT f hf t ht
    exact ⟨h1.trans (closedBall_subset_closedBall (le_max_left _ _)),
      fun j hj x => (h2 j hj x).trans (le_max_left _ _)⟩
  · have ht0 : t = 0 := le_antisymm (ht.2.trans hb0.symm.le) ht.1
    have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
    rw [ht0, hf'.initial]
    refine ⟨(closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (hR0 z hz))
      isClosed_closedBall).trans (closedBall_subset_closedBall (le_max_right _ _)),
      fun j hj x => ?_⟩
    exact (KineticRiesz.Impl.LaneE.N6Top.norm_iteratedFDeriv_rieszFieldSmooth_le hs0 hsd1 j hsm hcs hR0
      (hC0 j hj) x).trans (le_max_right _ _)

/-- **LE-3a.** For bump data, every angular momentum is conserved along every `IsRieszCharSol` on `[0,T_*]`,
`T_* < T_max`. -/
theorem angMom_conserved (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {hq : 2 * q ≤ d}
    {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z j, angMom q hq j (Φ t z) = angMom q hq j z := by
  intro t ht z j
  have hTst0 : 0 ≤ Tst := ht.1.trans ht.2
  have hsd1 : s + 1 < d := by linarith
  have hs := KineticRiesz.Impl.LaneE.X5b.lemRange_of hs0 hsd1
  have hf0 : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := LaneA.bumpWith_contDiff hbump
  have hint : Integrable f₀ := LaneA.bumpWith_integrable hbump
  have hprob : IsProbDensity f₀ := ⟨hf0, hint, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hint.aestronglyMeasurable,
      hbump.2.2.2.2.2.2, ENNReal.toReal_one]⟩
  have hL := ofReal_lt_smoothLifespanFwd hd hs0 hsd hbump hΦ
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
  obtain ⟨⟨f, hf⟩, hb'⟩ := lt_iSup_iff.1 hb
  have hTb : Tst < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hb'
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hTst0).1 hb'
  have hb0 : 0 < (b : ℝ) := lt_of_le_of_lt hTst0 hTb
  obtain ⟨Φ', hΦ'⟩ := KineticRiesz.Impl.LaneE.X5b.exists_charFlow hs hb0 hf
  have hΦ'b := KineticRiesz.Impl.LaneE.X5b.isRieszCharSol_of_smooth hs0 hsd1 hf0 hcs hb0 hf hΦ'
  have heq := LaneA.rieszCharSol_eqOn_of_bump hd hs0 hsd hbump hΦ (LaneA.rieszCharSol_mono hΦ'b hTb.le)
  have htb : t ∈ Icc (0 : ℝ) b := ⟨ht.1, ht.2.trans hTb.le⟩
  have hinv := smoothSol_rot_invariant hs hprob hsm hcs (bump_invariant hbump) hb0.le hf
  have hsupp := (KineticRiesz.Impl.LaneA.lem_local s hs f₀ hprob (Or.inl ⟨hsm, hcs⟩)).2.1 hcs 1 0 b le_rfl hb0.le f hf
  rw [heq t ht]
  exact angMom_conserved_of_smoothSol hs0 hsd1 hf hinv hsupp hΦ' t htb z j

/-- **LE-3.** For bump data and `T_* < T_max`, the trajectories from the initial support stay in a ball and away from
the axes on `[0,T_*]` (the `hbd` input of `exists_compCutoff_of`). -/
theorem lemEst_axes (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {hq : 2 * q ≤ d}
    {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ δ R : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z ∈ tsupport f₀,
      ‖(Φ t z).1‖ ≤ R ∧ ∀ j, δ ≤ planeRadius q hq j (Φ t z).1 :=
  axes_of_angMom_conserved hbump hΦ.flow_continuous
    (fun t ht z _ j => angMom_conserved hd hs0 hsd hbump hΦ t ht z j)

/-- **LE-4.** Conjunct C1 of `lem_est` (l.3966-3977), at its frozen form. -/
theorem lemEst_C1 (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) (hq : 2 * q ≤ d)
    {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) (T : ℝ)
    (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∃ Tst : ℝ, T < Tst ∧ ENNReal.ofReal Tst < rieszTMax s f₀ ∧
      ∃ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ := by
  obtain ⟨Tst, hTT, hTst, Φ, hΦ⟩ := exists_Tst_sol s f₀ T hT
  obtain ⟨δ, R, hδ, hbd⟩ := lemEst_axes hd hs0 hsd hbump hΦ
  exact ⟨Tst, hTT, hTst, exists_compCutoff_of s q hq f₀ Tst Φ hΦ δ R hδ hbd⟩

end KineticRiesz.Impl.LaneA.LemEst
