module
public import KineticRiesz.Pro.CovContracts
public import KineticRiesz.Pro.CutProfile
public import KineticRiesz.Impl.LaneA.LemEstRot
public import KineticRiesz.Frozen.LaneG.OrbitExp
public import KineticRiesz.Frozen.LaneG.Extra

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Cov
open MeasureTheory Filter Topology Set KineticRiesz.LaneF KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.X5b KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneE.C4
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal BoundedContinuousFunction

variable {d q : ℕ} {s : ℝ} {μ : Phase d → ℝ}

theorem admissible_compact (hq : 2*q ≤ d) (hp : IsProbDensity μ)
    (hsμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) (hcμ : HasCompactSupport μ)
    (hiμ : ∀ α z, μ (phaseRotation q hq α z) = μ z) :
    IsRotationAdmissible s q hq μ := by
  obtain ⟨hsup, hlip⟩ := compact_slabs (hsμ.of_le (by simp)) hcμ
  refine ⟨hp, ?_, μ, hsμ.continuous.lowerSemicontinuous, EventuallyEq.rfl, hiμ, hsup, fun _ => hlip⟩
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hcμ.mul_left

theorem all_time_densLaw {N : ℕ} (hs : 0 ≤ s) (hd : 1 ≤ d)
    (T : ℝ) (hT : 0 < T) (Q : Config d N → ℝ) :
    ∀ᵐ Z ∂(densLaw Q), SurvivesUniquelyOn (odeField s 1) T Z := by
  filter_upwards [ae_noCollision_densLaw hd Q] with Z₀ hZ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ => Z₀, ⟨rfl, fun _ _ => hZ, fun t _ => ?_⟩, fun z' _ t _ => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (odeField s 1 Z₀) 0]
    exact hasDerivWithinAt_const _ _ _
  have hc : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨w, hw0, hw⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d N)
    (contDiffOn_pairField_riesz (1 / (N : ℝ)) s) (x₀ := Z₀) hZ (fun U _ => by
      obtain ⟨K, hK, hKU, hb⟩ := apriori_unif hs hc (groupEnergy s (1 / (N : ℝ)) Z₀)
        ‖KineticRiesz.Impl.LaneG.Failure.posPart Z₀‖ U
      exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol =>
        hb γ a b h1 h2 h3 h4 (by rw [h5]) (by rw [h5]) hsol⟩)
  obtain ⟨K, hK, hKU, hKb⟩ := apriori_unif hs hc (groupEnergy s (1 / (N : ℝ)) Z₀) ‖KineticRiesz.Impl.LaneG.Failure.posPart Z₀‖ T
  have hsol : ∀ γ : ℝ → Config d N, IsCFSolution (odeField s 1) T Z₀ γ →
      ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ K := fun γ hγ =>
    hKb γ 0 T (by linarith) le_rfl hT.le le_rfl
      (by rw [hγ.1]) (by rw [hγ.1]) fun t ht => ⟨hγ.2.1 t ht, hγ.2.2 t ht⟩
  have hwsol : IsCFSolution (odeField s 1) T Z₀ w :=
    ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
  refine ⟨w, hwsol, fun z' hz' => ?_⟩
  exact eqOn_of_mem_compact hK hKU hwsol.2.2 hz'.2.2 (hsol w hwsol) (hsol z' hz')
    (hw0.trans hz'.1.symm)

theorem smooth_rough_time (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hμ : IsProbDensity μ) (hμs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hμc : HasCompactSupport μ) (T : ℝ) (hT : 0 < T)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 μ 0 T f) :
    ENNReal.ofReal T < rieszTMax s μ := by
  have hs1 : s+1 < d := by linarith
  obtain ⟨b,hb⟩ := lt_iSup_iff.1 (smooth_open_end hs0 hs hμ hμs hμc hT hf)
  obtain ⟨⟨g,hg⟩,hb'⟩ := lt_iSup_iff.1 hb
  have hTb : T < (b:ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hb'
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT.le).1 hb'
  obtain ⟨Φ,hΦ⟩ := exists_charFlow (lemRange_of hs0 hs1) (hT.trans hTb) hg
  have hR := isRieszCharSol_of_smooth hs0 hs1 hμ.1 hμc (hT.trans hTb) hg hΦ
  exact hb'.trans_le (le_iSup_of_le b (le_iSup_of_le ⟨Φ,hR⟩ le_rfl))


private theorem grid_cc_density {N : ℕ} {Q : Config d N → ℝ}
    (hsc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q) (hcc : HasCompactSupport Q)
    (hn : ∀ z, 0 ≤ Q z) (hp : IsProbabilityMeasure (densLaw Q)) :
    IsCcProbDensity Q := by
  refine ⟨hsc,hcc,hn,?_⟩
  have hσ : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have hfinite : IsFiniteMeasureOnCompacts (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hfiniteN : IsFiniteMeasureOnCompacts (volume : Measure (Config d N)) :=
    MeasureTheory.Measure.pi.isFiniteMeasureOnCompacts _
  have h := hp.measure_univ
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hsc.continuous.integrable_of_hasCompactSupport hcc)
      (ae_of_all _ hn)] at h
  have hnn : 0 ≤ ∫ z, Q z := integral_nonneg hn
  simpa only [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] using congrArg ENNReal.toReal h

private abbrev GridPathData (s : ℝ) (μ : Phase d → ℝ)
    (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s μ →
    ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
      (∀ Ψ, IsRieszCharSol s μ T Ψ → ∀ t ∈ Icc (0:ℝ) T, Ψ t = Φ t) ∧
      FixedLabelsLaw id (fun _ => odeField s 1) T Q (densMeas μ) (charPathOf hΦ.flow_continuous)

private abbrev GridPathTests (s T : ℝ) (μ : Phase d → ℝ)
    (Q : (N : ℕ) → Measure (Config d N)) (Φ : ℝ → Phase d → Phase d) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0:ℝ) T, Config d k), Continuous Ψ ∧
    (∀ z (t : Icc (0:ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
    (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z)) (Q (k+n))) ∧
    ∀ F : C(Icc (0:ℝ) T, Config d k) →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z)) ∂(Q (k+n)))
        atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw μ k)))

private theorem grid_paths_one {Q : (N : ℕ) → Measure (Config d N)} {φ : Pos d → ℝ}
    (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hμ : IsProbDensity μ) (hmus : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hmuc : HasCompactSupport μ) (hφ : Continuous φ) (hbφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hpath : GridPathData s μ Q)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 μ 0 1 f)
    (hmean : (∫ x, φ x * spatialDensity (f 1) x) = 1) :
    (∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
      (∀ Y, IsSmoothCharFlow s 1 f 0 1 Y → ∀ t ∈ Icc (0:ℝ) 1, Y t = Φ t) ∧
      GridPathTests s 1 μ Q Φ) ∧
    Tendsto (fun n : ℕ => expectFirstAtOne s φ (Q (n+1))) atTop (𝓝 1) := by
  have hs1 : s+1 < d := by linarith
  have hr := lemRange_of hs0 hs1
  have ht := smooth_rough_time hs0 hs hμ hmus hmuc 1 one_pos hf
  obtain ⟨Φ,hΦ⟩ := exists_charFlow hr one_pos hf
  have hΦr := isRieszCharSol_of_smooth hs0 hs1 hμ.1 hmuc one_pos hf hΦ
  obtain ⟨Φ',hΦ',hΦu,hL⟩ := hpath 1 one_pos ht
  have hsame := hΦu Φ hΦr
  have hγ : charPathOf hΦr.flow_continuous = charPathOf hΦ'.flow_continuous := by
    funext z
    ext t : 1
    exact congrFun (hsame t t.2) z
  have hfL : GridPathTests s 1 μ Q Φ := fixed_paths hs0 hΦr (hγ ▸ hL)
  have hFu (Y) (hY : IsSmoothCharFlow s 1 f 0 1 Y) :
      ∀ t ∈ Icc (0:ℝ) 1, Y t = Φ t := by
    have hYr := isRieszCharSol_of_smooth hs0 hs1 hμ.1 hmuc one_pos hf hY
    exact fun t ht => (hΦu Y hYr t ht).trans (hsame t ht).symm
  obtain ⟨Ψ,-,hΨ,-,hΨL⟩ := hfL 1 le_rfl
  exact ⟨⟨Φ,hΦ,hFu,hfL⟩, positive_expect (Q := Q) hd hs0 hs hμ hmuc hf hΦ hφ hbφ hmean ⟨Ψ,hΨ,hΨL⟩⟩

private theorem grid_all_paths {Q : (N : ℕ) → Measure (Config d N)} (hs0 : 0 ≤ s)
    (hpath : GridPathData s μ Q) :
    ∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s μ →
    ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ ∧
      (∀ Ψ, IsRieszCharSol s μ T Ψ → ∀ t ∈ Icc (0:ℝ) T, Ψ t = Φ t) ∧ GridPathTests s T μ Q Φ := by
  intro T hT hmax
  obtain ⟨Φ,hΦ,hu,hL⟩ := hpath T hT hmax
  exact ⟨Φ,hΦ,hu,fixed_paths hs0 hΦ hL⟩

/-- The complete rotation-branch assembly. The input is the actual jointly witnessed negative
law; the axial and two-plane cases must supply that law for a genuinely invariant common datum. -/
theorem cov_of_rotation_failure (d q : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : s < (d:ℝ)-1) (hq : 2*q ≤ d) (hp : 2 ≤ d-q)
    (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d-q → ExtraCond (d-q) (orbitExcess d q s))
    (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qm : (N : ℕ) → Config d N → ℝ)
    (hf₀ : IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀)
    (hrotate : ∀ α z, f₀ (phaseRotation q hq α z) = f₀ z)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hQm : ∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N)))
    (him : InitCond f₀ (fun N => densLaw (Qm N))) (hem : EnergyCond s f₀ (fun N => densLaw (Qm N)))
    (hsm : ∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z)
    (hfneg : ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0:ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1))
    (hgap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, expectFirstAtOne s φ (densLaw (Qm (2*n+1+1))) ≤ 1/2+ε) :
      ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ T : ℝ, 0 < T → ∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1) ∧
        ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
          (∀ Φ', IsSmoothCharFlow s 1 f 0 1 Φ' → ∀ t ∈ Icc (0 : ℝ) 1, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) 1, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
            (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) 1, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
          (∀ Φ', IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) T, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
              (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z))
                  (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) T, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2))))) := by
  have had := admissible_compact (s:=s) hq hf₀.1 hf₀.2.1 hf₀.2.2 hrotate
  obtain ⟨Qp,hQp,hip,hep',hpath,-,-,-,-,-,hsc,hcc,-⟩ :=
    KineticRiesz.LaneF.th_main d q s hd hs0 hs hq hp f₀ had horb hextra
  have hep := hep' hem.1
  have hPP (N : ℕ) : IsProbabilityMeasure (densLaw (Qp N)) := (hQp N).2.2.1
  have hPM (N : ℕ) : IsProbabilityMeasure (densLaw (Qm N)) :=
    densLaw_cc_prob (hQm N).1
  have hccp (N : ℕ) : IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N)) :=
    ⟨grid_cc_density (hsc hf₀.2.1 N) (hcc hf₀.2.2 N) (hQp N).2.1 (hPP N), (hQp N).2.2.2⟩
  have hfixed : GridPathData s f₀ (fun N => configMeas (Qp N)) := by
    intro T hT hmax
    obtain ⟨Φ,hΦ,hU,-,-,hL,-,-⟩ := hpath T hT hmax
    exact ⟨Φ,hΦ,hU,hL⟩
  obtain ⟨f,hf,hfu,hmean⟩ := hfneg
  obtain ⟨hOne,hplus⟩ := grid_paths_one hd hs0 hs hf₀.1 hf₀.2.1 hf₀.2.2
    hφ.1.continuous hφ.2.2 hfixed hf hmean
  have hAt (N : ℕ) (ν : Measure (Config d N)) :
      AEMeasurable (fun Z => particlePath (odeField s 1) 1 Z timeOne) ν :=
    (ContinuousMap.measurable_iff_eval.1 (measurable_particlePathC_ode (d := d) (N := N) hs0 1)
      timeOne).aemeasurable
  have hInit := @mix_init d f₀ hf₀.1 (fun N => densLaw (Qp N)) (fun N => densLaw (Qm N)) hPP hPM hip him
  have hEnergy := mix_energy hep hem
  have hCov := @covariance_even d s φ (fun N => densLaw (Qp N)) (fun N => densLaw (Qm N))
    hPP hPM (fun N => (hccp N).2) (fun N => (hQm N).2) hs0 hφ.1.continuous hφ.2.2 hplus hgap
  exact ⟨f₀,φ,Qp,Qm,hf₀,hφ,hccp,hQm,hip,hep,him,hem,
    fun T hT N => all_time_densLaw hs0 (by omega) T hT (Qp N),hsm,
    fun N => hAt N _,fun N => hAt N _,fun N => hAt N _,
    ⟨f,hf,hfu,hmean,hOne⟩,grid_all_paths hs0 hfixed,hplus,hgap,hInit,hEnergy,hCov⟩

end KineticRiesz.Pro.Cov
