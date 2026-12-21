module
public import KineticRiesz.Pro.CovPlaneSeparation
public import KineticRiesz.Impl.LaneG.FailEntI4KPos

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneD.PairCentralSpec
open MeasureTheory Set Filter Topology Metric ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal Nat
variable {d : ℕ}

theorem failMixIso_map_grpLift (S : Pos d ≃ₗᵢ[ℝ] Pos d) (hd : 2 ≤ d) {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {lam : ℝ} (hlam : 0 < lam)
    (δ : FailData d) (j n : ℕ) [SigmaFinite (cpLaw δ j)] [SigmaFinite (internalLawIso S hd δ s lam (grpSize d * n))]
    (τ : Equiv.Perm (Fin n)) :
    (failMixIso S hd δ s lam j n).map (compPerm (grpLift τ)) = failMixIso S hd δ s lam j n := by
  unfold failMixIso
  rw [mixLaw_map]
  set h := stepH δ.H (grpSize d * n) with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set cL := centralLaw (cpLaw δ j) (internalLawIso S hd δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X) with hcL
  have hWm : Measurable fun ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
        (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0 := by
    have : (fun ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) =>
        grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
          (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) =
        fun ω j => ((ω (finProdFinEquiv.symm j).2).1.1 + ((ω (finProdFinEquiv.symm j).2).2
            (finProdFinEquiv.symm j).1).1,
          (ω (finProdFinEquiv.symm j).2).1.2 + ((ω (finProdFinEquiv.symm j).2).2 (finProdFinEquiv.symm j).1).2) := by
      funext ω j
      simp [grpConfig, groupOrbitOf_zero]
    rw [this]
    fun_prop
  have hc : cL.map (compPerm (grpLift τ)) = cL :=
    centralLaw_map_grpLift _ _ _ _ τ (fun C P => isAllowedCenters_comp_perm_iff τ C P) hWm
  set g := compPerm (α := Phase d) (grpLift (m := grpSize d) τ) with hg
  have hflow : ∀ t ∈ Icc (-h) h, ∀ Z : Config d (grpSize d * n),
      exactFlowAt (odeField s lam) (-h) h t (g Z) = g (exactFlowAt (odeField s lam) (-h) h t Z) :=
    fun t ht Z => exactFlowAt_comp_perm hs hlam hh ht (grpLift τ) Z
  have hm : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
  have hp : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
  have hΨm : Measurable (exactFlowAt (odeField s lam) (-h) h (-h) : Config d (grpSize d * n) → _) :=
    measurable_exactFlowAt hs hlam hh hm
  have hΨp : Measurable (exactFlowAt (odeField s lam) (-h) h h : Config d (grpSize d * n) → _) :=
    measurable_exactFlowAt hs hlam hh hp
  have hΨs : Measurable fun Z : Config d (grpSize d * n) => fun i =>
      (S (exactFlowAt (odeField s lam) (-h) h h Z i).1,
        S (exactFlowAt (odeField s lam) (-h) h h Z i).2) := by
    have hS : Measurable S := S.continuous.measurable
    refine measurable_pi_iff.mpr fun i => ?_
    have hi := (measurable_pi_apply i).comp hΨp
    exact ((hS.comp (measurable_fst.comp hi))).prodMk (hS.comp (measurable_snd.comp hi))
  have h1 : (cL.map (exactFlowAt (odeField s lam) (-h) h (-h))).map g =
      cL.map (exactFlowAt (odeField s lam) (-h) h (-h)) := by
    rw [Measure.map_map g.measurable hΨm]
    have : (g ∘ exactFlowAt (odeField s lam) (-h) h (-h)) = exactFlowAt (odeField s lam) (-h) h (-h) ∘ g := by
      funext Z; exact (hflow _ hm Z).symm
    rw [this, ← Measure.map_map hΨm g.measurable, hc]
  have h2 : (cL.map fun Z i => (S (exactFlowAt (odeField s lam) (-h) h h Z i).1,
        S (exactFlowAt (odeField s lam) (-h) h h Z i).2)).map g =
      cL.map fun Z i => (S (exactFlowAt (odeField s lam) (-h) h h Z i).1,
        S (exactFlowAt (odeField s lam) (-h) h h Z i).2) := by
    rw [Measure.map_map g.measurable hΨs]
    have : (g ∘ fun Z i => (S (exactFlowAt (odeField s lam) (-h) h h Z i).1,
          S (exactFlowAt (odeField s lam) (-h) h h Z i).2)) =
        (fun Z i => (S (exactFlowAt (odeField s lam) (-h) h h Z i).1,
          S (exactFlowAt (odeField s lam) (-h) h h Z i).2)) ∘ g := by
      funext Z
      funext i
      simp only [Function.comp_apply, hflow _ hp Z]
      rfl
    rw [this, ← Measure.map_map hΨs g.measurable, hc]
  let fm : Config d (grpSize d * n) → Config d (grpSize d * n) :=
    exactFlowAt (odeField s lam) (-h) h (-h)
  let fp : Config d (grpSize d * n) → Config d (grpSize d * n) :=
    exactFlowAt (odeField s lam) (-h) h h
  change mixLaw ((cL.map fm).map g) (((cL.map fp).map (phaseMap S)).map g) =
    mixLaw (cL.map fm) ((cL.map fp).map (phaseMap S))
  have hmap : (cL.map fp).map (phaseMap S) = cL.map (fun Z i =>
      (S (fp Z i).1, S (fp Z i).2)) := Measure.map_map (measurable_phaseMap' S) hΨp
  rw [hmap, h1, h2]


theorem klDiv_goodMarg_le_of_I3Dk_iso (hd : 2 ≤ d) {s : ℝ}
    {δ : FailData d} (hf : IsProbDensity (failF δ s))
    (hPall : ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (failMixIso (planeS d) hd δ s lam j n))
    (hI3 :
      ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        ∀ hk : k ≤ grpSize d * n,
          ENNReal.ofReal (1 - ε) •
              ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k =>
                      grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
                ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                  (failMixIso (planeS d) hd δ s lam j n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
            prodLaw (failF δ s) k) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        (((Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).filter (fun σ =>
              Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i)))).card /
            (Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).card : ℝ≥0∞) *
          klDiv ((((Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).filter (fun σ =>
              Function.Injective fun i : Fin k =>
                grpIdx (m := grpSize d) (σ (Fin.castLE hk i)))).card : ℝ≥0∞)⁻¹ •
            ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).filter (fun σ =>
                Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
              (failMixIso (planeS d) hd δ s lam j n).map
                (fun Z : Config d (grpSize d * n) => fun i : Fin k => Z (σ (Fin.castLE hk i))))
            (prodLaw (failF δ s) k) ≤ ENNReal.ofReal ε := by
  intro lam hlam k hk1 ε hε
  set ε' : ℝ := 1 - exp (-ε) with hε'
  have hexp : exp (-ε) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  have hc : 1 - ε' = exp (-ε) := by rw [hε']; ring
  filter_upwards [hI3 lam hlam k hk1 ε' hε'0] with j hj
  filter_upwards [hj, hPall j lam hlam] with n hn hP hk
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf k
  set S := (Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).filter (fun σ =>
    Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))) with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, zero_mul]
    exact zero_le
  have hproj : Measurable (fun Z : Config d (grpSize d * n) => fun i : Fin k => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hmaps : ∀ σ : Equiv.Perm (Fin (grpSize d * n)), IsProbabilityMeasure ((failMixIso (planeS d) hd δ s lam j n).map
      (fun Z : Config d (grpSize d * n) => fun i : Fin k => Z (σ (Fin.castLE hk i)))) := fun σ =>
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i => measurable_pi_apply _).aemeasurable).2 inferInstance
  have := isProbabilityMeasure_avg (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
    (failMixIso (planeS d) hd δ s lam j n).map
      (fun Z : Config d (grpSize d * n) => fun i : Fin k => Z (σ (Fin.castLE hk i)))) S hne
  have hkl := klDiv_le_of_smul_le (c := 1 - ε') (by rw [hc]; exact exp_pos _) (hn hk)
  rw [hc, ← exp_neg, neg_neg, log_exp] at hkl
  have hw : ((S.card : ℝ≥0∞) / (Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).card) ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]; exact_mod_cast Finset.card_filter_le _ _
  calc _ ≤ 1 * ENNReal.ofReal ε := mul_le_mul' hw hkl
    _ = ENNReal.ofReal ε := one_mul _



theorem klDiv_planeMix_le_of_lower (hd₄ : 4 ≤ d) (δ : FailData d) {s : ℝ} (hs : 0 < s ∧ s < d)
    (hpos : ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ᵐ Z ∂(planeLaunch hd₄ δ s j lam n), ∀ i, b ≤ failF δ s (Z i))
    (hf : IsProbDensity (failF δ s)) (j : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (T : Set (Config d (grpSize d * n))) (K : ℝ), MeasurableSet T → 0 ≤ K →
        IsProbabilityMeasure (failMixIso (planeS d) (by omega) δ s lam j n) →
        (∀ A, MeasurableSet A → failMixIso (planeS d) (by omega) δ s lam j n A ≤ ENNReal.ofReal K * volume (A ∩ T)) →
        failMixIso (planeS d) (by omega) δ s lam j n Tᶜ = 0 →
        klDiv (failMixIso (planeS d) (by omega) δ s lam j n) (prodLaw (failF δ s) (grpSize d * n)) ≤
          ENNReal.ofReal (log (K / b ^ (grpSize d * n))) := by
  obtain ⟨b, hb, hev⟩ := hpos j lam hlam
  refine ⟨b, hb, hev.mono fun n hn T K hT hK hP hμ hμT => ?_⟩
  rw [planeLaunch_eq_symmLaw hd₄ hs hlam] at hn
  have hn' : ∀ᵐ Z ∂(failMixIso (planeS d) (by omega) δ s lam j n), ∀ i, b ≤ failF δ s (Z i) := by
    rw [ae_iff] at hn ⊢
    set V := toMeasurable (symmLaw (failMixIso (planeS d) (by omega) δ s lam j n)) {Z | ¬ ∀ i, b ≤ failF δ s (Z i)}
    have hVm : MeasurableSet V := measurableSet_toMeasurable _ _
    have hV0 : failMixIso (planeS d) (by omega) δ s lam j n V = 0 :=
      measure_eq_zero_of_symmLaw hVm (by rw [measure_toMeasurable]; exact hn)
    exact measure_mono_null (subset_toMeasurable _ _) hV0
  exact klDiv_le_of_carrier_ae hf hT hK hb hμ hμT hn'


theorem actual_plane_I4K (hd₄ : 4 ≤ d) {s : ℝ} (hs' : 0 < s ∧ s < d) {g₀ : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g₀ kap (planeBand d kap) (bandGroup d)) :
    let δ := data hd₄ s g₀
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        klDiv (margLE k hk (planeLaunch hd₄ δ s j lam n)) (prodLaw (failF δ s) k) ≤ ENNReal.ofReal ε := by
  classical
  let δ := data hd₄ s g₀
  dsimp only
  intro lam hlam k hk1 ε hε
  have hd : 2 ≤ d := by omega
  have hs := hs'.1
  have hsd := hs'.2
  have hm := grpSize_two hd
  have hsr : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have hδ := isFailData_pairBundle hd (s := s) hsr
  have hfc := plane_density_base hd₄ hs' hcap
  have hf : IsProbDensity (failF δ s) :=
    ⟨hfc.2.2.1, hfc.1.continuous.integrable_of_hasCompactSupport hfc.2.1, hfc.2.2.2⟩
  have := KineticRiesz.LaneE.densMeas_isProbabilityMeasure hf
  have hp : ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (failMixIso (planeS d) hd δ s lam j n) := by
    intro j lam hlam
    obtain ⟨c₁, M, -, -, hev⟩ := exists_planeMix_le_pair hd₄ hs hsd hlam hcap j
    exact hev.mono fun n hn => hn.1
  have hgood := klDiv_goodMarg_le_of_I3Dk_iso hd hf hp (actual_plane_I3Dk hd₄ hs' hcap)
    lam hlam k hk1 (ε / 2) (by linarith)
  filter_upwards [hgood] with j hj
  obtain ⟨c₁, M, hc₁, hM, hK⟩ := exists_planeMix_le_pair hd₄ hs hsd hlam hcap j
  obtain ⟨b, hb, hB4⟩ := klDiv_planeMix_le_of_lower hd₄ δ hs'
    (actual_plane_lower_carrier hd₄ hs' hcap) hf j hlam
  set C : ℝ := 3 * log 2 + |log c₁| + |log M| + 2 * |log b| with hC
  filter_upwards [hj, hK, hB4, KineticRiesz.Impl.LaneG.FailEnt.eventually_badRate_le k C (d / s) (show 0 < ε / 2 by linarith),
    eventually_ge_atTop (2 * k)] with n hjn hKn hB4n hr hn hk
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  obtain ⟨hP, hKle⟩ := hKn
  set N := grpSize d * n with hNdef
  have hN : N = 2 * n := by rw [hNdef, hm]
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf k
  have : IsProbabilityMeasure (cpLaw δ j) := by
    have hcp := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
    exact hcp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, hπ0, hπ1, -, hπI, -, hϑ0, hϑ1, -, -⟩ := hpair hd
  have hN1 : 1 ≤ N := by omega
  have := isProbabilityMeasure_internalLawIso (planeS d) hd δ s hlam N hN1 hπ0 hπ1 hϑ0 hϑ1
    hcap.2.2.2.2.1 hcap.2.2.2.2.2.2.1 hs.le hπs.continuous hπI hcap
  rw [planeLaunch_eq_symmLaw hd₄ hs' hlam]
  refine (klDiv_margLE_symmLaw_le k hk (failMixIso (planeS d) hd δ s lam j n) (prodLaw (failF δ s) k)
    (fun σ => Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i)))).trans ?_
  rw [show ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf]
  refine add_le_add (hjn hk) ?_
  -- the bad labels
  set Kn : ℝ := 2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
    (c₁ * (M * (((N : ℕ) : ℝ) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) ^ n) with hKndef
  have hKn0 : 0 ≤ Kn := by positivity
  have hfull := hB4n univ Kn MeasurableSet.univ hKn0 hP hKle (by simp)
  set B := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
    (fun σ => ¬ Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))) with hB
  have hlab := nat_div_mul_klDiv_labelSum_le hkn hk (failF δ s) (failMixIso (planeS d) hd δ s lam j n)
    (failMixIso_map_grpLift (planeS d) hd hsr hlam δ j n) B
  -- the weight `#B (N - 1) ≤ k² N!`
  have hcard : B.card * (N - 1) ≤ k * k * (grpSize d - 1) * N.factorial := by
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (card_repeated_mul_le (grpIdx (m := grpSize d) (n := n)) (grpSize d)
        (fun x => (card_fiber_finProdFinEquiv (grpSize d) n x).le) k hk)
    intro σ hσ
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    obtain ⟨a, b', hab, hne⟩ := Function.not_injective_iff.1 hσ
    exact ⟨a, b', hne, hab⟩
  set q : ℕ := n / k with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff (by omega)).2 hkn
  have hqn : n ≤ 2 * (k * q) := by
    have h1 := Nat.div_add_mod n k
    have h2 := Nat.mod_lt n (show 0 < k by omega)
    have h3 : k ≤ k * q := Nat.le_mul_of_pos_right k hq1
    rw [← hq] at h1
    omega
  -- the full-law entropy
  set R : ℝ := log (Kn / b ^ N) with hRdef
  have hR : R ≤ n * (C + d / s * log (2 * (n : ℝ))) := by
    rw [hRdef, hKndef, hN]
    exact log_failMixK_le hc₁ hM hb hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  -- the real inequality
  have hx0 : 0 ≤ (B.card : ℝ) / (N.factorial : ℝ) := by positivity
  have hx : (B.card : ℝ) / (N.factorial : ℝ) ≤ k * k / n := by
    rw [div_le_div_iff₀ hfac hn0]
    have h1 : B.card * n ≤ k * k * N.factorial := by
      have h2 : n ≤ N - 1 := by omega
      have h3 : grpSize d - 1 = 1 := by rw [hm]
      calc B.card * n ≤ B.card * (N - 1) := Nat.mul_le_mul_left _ h2
        _ ≤ k * k * (grpSize d - 1) * N.factorial := hcard
        _ = k * k * N.factorial := by rw [h3, mul_one]
    exact_mod_cast h1
  have hqinv : (q : ℝ)⁻¹ ≤ 2 * k / n := by
    rw [inv_le_iff_one_le_mul₀ hq0, div_mul_eq_mul_div, le_div_iff₀ hn0, one_mul]
    have : (n : ℝ) ≤ 2 * (k * q) := by exact_mod_cast hqn
    linarith
  have hL0 : 0 ≤ log (2 * (n : ℝ)) := log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith)
  have hE0 : 0 ≤ C + d / s * log (2 * (n : ℝ)) := by
    have : 0 ≤ (d : ℝ) / s := by positivity
    positivity
  have hreal : (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R) ≤ ε / 2 := by
    rcases le_or_gt R 0 with hR0 | hR0
    · have : (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hx0 hR0)
      linarith
    calc (q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R)
        ≤ (2 * k / n) * ((k * k / n) * (n * (C + d / s * log (2 * (n : ℝ))))) :=
          mul_le_mul hqinv (mul_le_mul hx hR hR0.le (by positivity))
            (mul_nonneg hx0 hR0.le) (by positivity)
      _ = 2 * (k : ℝ) ^ 3 * (C + d / s * log (2 * (n : ℝ))) / n := by
          field_simp
      _ ≤ ε / 2 := hr
  -- back to `ℝ≥0∞`
  have e1 : ((q : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((q : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_natCast]
  have e2 : ((B.card : ℝ≥0∞) / ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)) =
      ENNReal.ofReal ((B.card : ℝ) / (N.factorial : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hfac, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hqne : ((q : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  calc ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ *
        ∑ σ ∈ B, klDiv ((failMixIso (planeS d) hd δ s lam j n).map
          (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))) (prodLaw (failF δ s) k)
      = ((q : ℕ) : ℝ≥0∞)⁻¹ * (((q : ℕ) : ℝ≥0∞) *
          (((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ *
          ∑ σ ∈ B, klDiv ((failMixIso (planeS d) hd δ s lam j n).map
            (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))) (prodLaw (failF δ s) k))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hqne (ENNReal.natCast_ne_top q), one_mul]
    _ ≤ ((q : ℕ) : ℝ≥0∞)⁻¹ * (((B.card : ℝ≥0∞) /
          ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)) * ENNReal.ofReal R) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        exact hlab.trans (mul_le_mul_of_nonneg_left hfull bot_le)
    _ = ENNReal.ofReal ((q : ℝ)⁻¹ * ((B.card : ℝ) / (N.factorial : ℝ) * R)) := by
        rw [e1, e2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx0]
    _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hreal

end KineticRiesz.Pro.CovPlane
