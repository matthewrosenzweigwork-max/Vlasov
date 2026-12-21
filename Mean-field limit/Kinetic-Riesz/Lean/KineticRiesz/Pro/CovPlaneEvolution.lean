module
public import KineticRiesz.LaneG.FailureTimeGen
public import KineticRiesz.LaneG.FailureContCond
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.CovPlane
open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
open KineticRiesz.LaneG.Scaling KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal SchwartzMap
variable {d N : ℕ}
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)

theorem exists_sep_of_ne_iso {A : Set (Pos d)} (hA : IsCompact A)
    (hne : ∀ x ∈ A, ∀ y ∈ A, x ≠ S y) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, δ ≤ ‖x - S y‖ := by
  rcases A.eq_empty_or_nonempty with hAe | hAn
  · exact ⟨1, one_pos, fun x hx => by rw [hAe] at hx; exact absurd hx (notMem_empty x)⟩
  have hK : IsCompact (A ×ˢ A) := hA.prod hA
  have hc : Continuous fun p : Pos d × Pos d => ‖p.1 - S p.2‖ :=
    (continuous_fst.sub (S.continuous.comp continuous_snd)).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn (hAn.prod hAn) hc.continuousOn
  refine ⟨‖p₀.1 - S p₀.2‖, norm_pos_iff.2 (sub_ne_zero.2 (hne _ hp₀.1 _ hp₀.2)),
    fun x hx y hy => isMinOn_iff.1 hmin (x, y) (mk_mem_prod hx hy)⟩

/-- F19c (CONDITIONAL on the frozen lem:local proposition `hLL`): the test `φ₀` and, for every small
coupling `λ` and `a = λ^{-1/(s+2)}`, the unique coupling-one solution on `[0,1]` from `D_♯ fc` with
`∫ φ₀(·/a) ρ₁ = 1`. -/
theorem failure_cont_of_lemLocal_iso
    (hS : IsSec5Symmetry S)
    (hLL : ∀ {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀),
    -- (1) unique local smooth rapidly decreasing solution, every fixed coupling
    (∀ κ : ℝ, (∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f ∧
        ∀ f', IsSmoothRieszSol s κ f₀ (-τ) τ f' → ∀ t ∈ Icc (-τ) τ, f' t = f t) ∧
      ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
        IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t) ∧
    -- (2) compact support locally uniformly in time
    (HasCompactSupport f₀ → ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b →
      ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f → ∃ R : ℝ, ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R) ∧
    -- (3),(4) any fixed finite interval [a,b] ∋ 0, small coupling
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ f₀ a b f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ| < δ →
        ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
          IsSmoothRieszSol s κ f₀ a b f ∧ IsSmoothCharFlow s κ f a b Φ ∧
          (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d), IsSmoothRieszSol s κ f₀ a b f' →
            IsSmoothCharFlow s κ f' a b Φ' → ∀ t ∈ Icc a b, f' t = f t ∧ Φ' t = Φ t) ∧
          ∀ t ∈ Icc a b, ∀ z, ‖Φ t z - freeFlow t z‖ < ε) ∧
      (∀ (k : ℕ) (C : Set (Phase d)), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ κ : ℝ, |κ| < δ → ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f ∧
          (∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
          ∀ t ∈ Icc a b, ∀ z ∈ C, ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (f t) z -
              iteratedFDeriv ℝ j (fun z' => f₀ (freeFlow (-t) z')) z‖ < ε)) ∧
    -- (5) continuation criterion at a finite endpoint (forward and backward); "divergence" read as
    -- unboundedness on [0, lifespan) (R-A13), not as tending to infinity
    (HasCompactSupport f₀ → ∀ κ : ℝ,
      (smoothLifespanFwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) ∧
      (smoothLifespanBwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ (-(a : ℝ)) 0 f →
            ∀ t ∈ Icc (-(a : ℝ)) 0,
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)))
    {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {fc : Phase d → ℝ} (hfc : IsProbDensity fc)
    (hfcs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fc) (hfcc : HasCompactSupport fc)
    (hdisj : ∀ z ∈ tsupport fc, ∀ z' ∈ tsupport fc, z.1 + z.2 ≠ S (z'.1 + z'.2)) :
    ∃ φ₀ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ₀ ∧ HasCompactSupport φ₀ ∧
      (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x + φ₀ (S x) ≤ 1) ∧
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam < lam₀ → ∀ (a : ℝ) (ha : 0 < a),
        lam * 1 ^ 2 * a ^ (s + 2) = 1 →
        ∃ f : ℝ → Phase d → ℝ,
          IsSmoothRieszSol s 1 (pushDens (phaseScale d ha.ne' ha.ne') fc) 0 1 f ∧
          (∀ f', IsSmoothRieszSol s 1 (pushDens (phaseScale d ha.ne' ha.ne') fc) 0 1 f' →
            ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
          ∫ x, φ₀ (a⁻¹ • x) * spatialDensity (f 1) x = 1 := by
  -- the test
  set A : Set (Pos d) := (fun z : Phase d => z.1 + z.2) '' tsupport fc with hAdef
  have hA : IsCompact A := hfcc.isCompact.image (continuous_fst.add continuous_snd)
  obtain ⟨δ, hδ, hsepA⟩ := exists_sep_of_ne_iso S hA (by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    exact hdisj z hz z' hz')
  obtain ⟨δ', hδ', φ₀, hφs, hφc, hφr, hφ1, hφd⟩ := exists_sec5_bump S hA hδ hsepA
  refine ⟨φ₀, hφs, hφc, fun x => ⟨(hφr x).1, (hφr x).2⟩,
    sec5_bump_add_le_one hS hφr hφd, ?_⟩
  -- lem:local at `fc`, clause (3b) on `[0,1]` with `ε = δ'`
  have hL := hLL s hs fc hfc (Or.inl ⟨hfcs, hfcc⟩)
  obtain ⟨δ0, hδ0, hcl⟩ := (hL.2.2.1 0 1 le_rfl zero_le_one).2.1 δ' hδ'
  refine ⟨δ0, hδ0, fun lam hlam0 hlam a ha hrel => ?_⟩
  obtain ⟨f, Φ, hf, hΦ, -, hclose⟩ := hcl lam (by rw [abs_of_pos hlam0]; exact hlam)
  -- the rescaled solution
  have hg := isSmoothRieszSol_pushDens hs ha hrel hf
  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hcc : IsCcProbDensity (pushDens (phaseScale d ha.ne' ha.ne') fc) :=
    isCcProbDensity_pushDens _ ⟨hfcs, hfcc, hfc.1, hfc.2.2⟩
  have hL' := hLL s hs (pushDens (phaseScale d ha.ne' ha.ne') fc)
    ⟨hcc.2.2.1, hcc.1.continuous.integrable_of_hasCompactSupport hcc.2.1, hcc.2.2.2⟩
    (Or.inl ⟨hcc.1, hcc.2.1⟩)
  refine ⟨_, hg, fun f' hf' t ht => (hL'.1 1).2 0 1 le_rfl zero_le_one f' _ hf' hg t ht, ?_⟩
  -- the test integral
  have h1 : ∫ x, φ₀ x * spatialDensity (f 1) x = 1 := by
    refine integral_test_spatialDensity_eq_one hs hfc hf hΦ
      (fun z => hclose 1 ⟨zero_le_one, le_rfl⟩ z) hφs.continuous.measurable
      (fun x => abs_le.2 ⟨by linarith [(hφr x).1], (hφr x).2⟩) (fun z hz x hx => hφ1 x ?_)
    have hzA : z.1 + z.2 ∈ A := ⟨z, subset_tsupport _ hz, rfl⟩
    exact mem_cthickening_of_dist_le x (z.1 + z.2) δ' A hzA
      (by rw [dist_eq_norm]; exact hx.le)
  have e : ∀ x : Pos d, φ₀ (a⁻¹ • x) * spatialDensity (pushDens (phaseScale d ha.ne' ha.ne') (f 1)) x =
      (a ^ d)⁻¹ * (φ₀ (a⁻¹ • x) * spatialDensity (f 1) (a⁻¹ • x)) := fun x => by
    rw [spatialDensity_pushDens ha]; ring
  show ∫ x, φ₀ (a⁻¹ • x) * spatialDensity (pushDens (phaseScale d ha.ne' ha.ne') (f 1)) x = 1
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Pos d))
    (fun x => φ₀ x * spatialDensity (f 1) x) ha.le, finrank_euclideanSpace_fin, smul_eq_mul, h1,
    mul_one, inv_mul_cancel₀ (pow_ne_zero _ ha.ne')]

theorem time_bound_eqTwoLaw_iso {s lam h G : ℝ} {L : NNReal} (hs : 0 < s)
    (hsd : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hlam : 0 < lam) (hh : 0 ≤ h) (hN : 0 < N)
    (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ Z ∂μ, NoCollision Z ∧ groupEnergy s (lam / N) Z ≤ G)
    {φ : Pos d → ℝ} (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (S x) ≤ 1)
    (hL : LipschitzWith L φ) :
    (∀ᵐ Z ∂(eqTwoLaw S μ (exactFlowAt (odeField s lam) (-h) h (-h))
        (exactFlowAt (odeField s lam) (-h) h h)), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne)
        (eqTwoLaw S μ (exactFlowAt (odeField s lam) (-h) h (-h))
          (exactFlowAt (odeField s lam) (-h) h h)) ∧
      ∀ i : Fin N, ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1
          ∂(eqTwoLaw S μ (exactFlowAt (odeField s lam) (-h) h (-h))
            (exactFlowAt (odeField s lam) (-h) h h)) ≤
        1 / 2 + L * h * (Real.sqrt (2 * N * G) / N) := by
  have hs0 : 0 ≤ s := hs.le
  set F := odeField (d := d) (N := N) s lam
  set Φm := exactFlowAt F (-h) h (-h)
  set Φp := exactFlowAt F (-h) h h
  set P := eqTwoLaw S μ Φm Φp
  obtain ⟨Φ, -, hΦm, hΦeq, -⟩ := failure_liouville_I2 d N s lam h hsd hlam hh
  -- the branch maps agree with the global flow and with the measurable I2 flow
  have hbr : ∀ Z : Config d N, NoCollision Z → ∃ w : ℝ → Config d N, w 0 = Z ∧
      (∀ t, NoCollision (w t) ∧ HasDerivAt w (F (w t)) t) ∧
      Φm Z = w (-h) ∧ Φp Z = w h ∧ Φm Z = Φ (-h) Z ∧ Φp Z = Φ h Z := by
    intro Z hZ
    obtain ⟨w, hw0, hw⟩ := exists_global_flow hs0 hlam hZ
    have hwI : IsCFSolutionIcc F (-h) h Z w :=
      ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
    have hm := exactFlowAt_eq hs0 hh hw0 hw (show -h ∈ Icc (-h) h from ⟨le_rfl, by linarith⟩)
    have hp := exactFlowAt_eq hs0 hh hw0 hw (show h ∈ Icc (-h) h from ⟨by linarith, le_rfl⟩)
    refine ⟨w, hw0, hw, hm, hp, ?_, ?_⟩
    · rw [show Φm Z = _ from hm, hΦeq Z w hwI (-h) ⟨le_rfl, by linarith⟩]
    · rw [show Φp Z = _ from hp, hΦeq Z w hwI h ⟨by linarith, le_rfl⟩]
  have hAEm : AEMeasurable Φm μ :=
    (hΦm (-h)).aemeasurable.congr (hμ.mono fun Z hZ => (hbr Z hZ.1).choose_spec.2.2.2.2.1.symm)
  have hAEp : AEMeasurable Φp μ :=
    (hΦm h).aemeasurable.congr (hμ.mono fun Z hZ => (hbr Z hZ.1).choose_spec.2.2.2.2.2.symm)
  -- a.e. collision-free under P
  have hU : MeasurableSet {Z : Config d N | NoCollision Z} := (isOpen_noCollision d N).measurableSet
  have hPU : ∀ᵐ Z ∂P, Z ∈ {Z : Config d N | NoCollision Z} := by
    refine eqTwoLaw_ae_mem S μ hAEm hAEp hU (fun Z σ => noCollision_comp_perm σ) ?_ ?_
    · filter_upwards [hμ] with Z hZ
      obtain ⟨w, -, hw, hm, -⟩ := hbr Z hZ.1
      show NoCollision (Φm Z)
      rw [hm]; exact (hw _).1
    · filter_upwards [hμ] with Z hZ
      obtain ⟨w, -, hw, -, hp, -⟩ := hbr Z hZ.1
      show NoCollision (fun l => ((S (Φp Z l).1), S (Φp Z l).2))
      rw [hp]; exact noCollision_linIso S (hw _).1
  refine ⟨hPU.mono fun Z hZ => survivesUniquelyOn_lam hs0 hlam hZ, ?_, fun i => ?_⟩
  · have h1 := (continuousOn_particlePath_lam (d := d) (N := N) hs0 hlam).aemeasurable (μ := P) hU
    rwa [Measure.restrict_eq_self_of_ae_mem hPU] at h1
  · have hΨ : ∀ (Z : Config d N) (σ : Equiv.Perm (Fin N)),
        particlePath F 1 (Z ∘ σ) timeOne = particlePath F 1 Z timeOne ∘ σ := fun Z σ =>
      particlePath_comp_perm (pairField_equivariant (lam / N) (rieszForce s)) 1 Z σ timeOne
    have hb : 0 ≤ 1 / 2 + (L : ℝ) * h * (Real.sqrt (2 * N * G) / N) := by positivity
    refine integral_eqTwoLaw_le hN S μ hAEm hAEp (fun Z => particlePath F 1 Z timeOne) hΨ
      (fun x => (hφb x).1) hb ?_ i
    filter_upwards [hμ] with Z hZ
    obtain ⟨w, hw0, hw, hm, hp, -⟩ := hbr Z hZ.1
    have ex : particlePath F 1 (Φm Z) timeOne = w (1 + -h) := by
      rw [hm]; exact particlePath_shift hs0 hw (-h) timeOne
    have ey : particlePath F 1 (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) timeOne =
        fun l => (S (w (1 + h) l).1, S (w (1 + h) l).2) := by
      rw [hp]; exact particlePath_linIso_shift S hs0 hw h timeOne
    simp only [ex, ey]
    refine (eqTime_pointwise hN S hφS hL (fun j => (w (1 + -h) j).1)
      (fun j => (w (1 + h) j).1)).trans ?_
    have hdisp := sum_disp_le hs hlam hw (a := 1 + -h) (b := 1 + h) (by linarith)
    rw [hw0] at hdisp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hsq : Real.sqrt (2 * N * groupEnergy s (lam / N) Z) ≤ Real.sqrt (2 * N * G) :=
      Real.sqrt_le_sqrt (by nlinarith [hZ.2])
    have hsum : (N : ℝ)⁻¹ * ∑ j, ‖(w (1 + h) j).1 - (w (1 + -h) j).1‖ ≤
        (N : ℝ)⁻¹ * (2 * h * Real.sqrt (2 * N * G)) := by
      refine mul_le_mul_of_nonneg_left (hdisp.trans ?_) (inv_nonneg.2 hNr.le)
      have : (1 + h) - (1 + -h) = 2 * h := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
    calc 1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * ∑ j, ‖(w (1 + h) j).1 - (w (1 + -h) j).1‖)
        ≤ 1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * (2 * h * Real.sqrt (2 * N * G))) := by
          gcongr
      _ = 1 / 2 + (L : ℝ) * h * (Real.sqrt (2 * N * G) / N) := by
          field_simp

end KineticRiesz.Pro.CovPlane
