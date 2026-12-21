module
public import KineticRiesz.Pro.CovPlaneShape
public import KineticRiesz.Pro.CovPlanePairTypes
public import KineticRiesz.Impl.LaneC.FailIII.PairCore

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneD.PairCentralSpec
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal
variable {d : ℕ}
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)


theorem lintegral_pairParamLawIso_minus {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π)
    (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hgm : Measurable g) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∫ x, π x = 1)
    (hϑ0 : ∀ x, 0 ≤ ϑ x) (hϑ1 : ∫ x, ϑ x = 1) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (q.1 • q.2.1) ∂(pairParamLawIso S π ϑ g) = ∫⁻ u, F u ∂(capLawPlus π g) := by
  obtain ⟨-, hD, hB⟩ := pairParamLaw_probs hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have hBn : IsProbabilityMeasure ((capN g).map S) :=
    (Measure.isProbabilityMeasure_map_iff S.continuous.measurable.aemeasurable).2 hB
  rw [lintegral_capLawPlus hπm hπpos hgm hF]
  have hG : Measurable (Function.uncurry fun (x : ℝ) (n : Pos d) => F (x • n)) :=
    hF.comp (measurable_fst.smul measurable_snd)
  exact lintegral_prod_prod_fst ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x))
    (capN g) (((capN g).map S).prod ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x)))
    (fun x n => F (x • n)) hG

theorem lintegral_pairParamLawIso_plus (hS : IsSec5Symmetry S) {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π)
    (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hgm : Measurable g) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∫ x, π x = 1)
    (hϑ0 : ∀ x, 0 ≤ ϑ x) (hϑ1 : ∫ x, ϑ x = 1) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (q.1 • S q.2.2.1) ∂(pairParamLawIso S π ϑ g) = ∫⁻ u, F u ∂(capLawPlus π g) := by
  obtain ⟨-, hD, hB⟩ := pairParamLaw_probs hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have hSm : Measurable S := S.continuous.measurable
  rw [lintegral_capLawPlus hπm hπpos hgm hF]
  have hG : Measurable (Function.uncurry fun (x : ℝ) (n : Pos d) => F (x • S n)) :=
    hF.comp (measurable_fst.smul (hSm.comp measurable_snd))
  have h0 := lintegral_prod_prod_prod_snd ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x))
    (capN g) ((capN g).map S) ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))
    (fun x n => F (x • S n)) hG
  refine h0.trans (lintegral_congr fun x => ?_)
  have h3 := lintegral_map (μ := capN g) (f := fun w => F (x • S w))
    (hF.comp ((measurable_id.const_smul x).comp hSm)) hSm
  have hSS : ∀ x, S (S x) = x := hS
  simpa only [Function.comp_apply, hSS] using h3

theorem ofReal_failF_pair_iso {s : ℝ} {δ : FailData d} (hd : 2 ≤ d)
    (hPs : Continuous fun x : Pos d => δ.rP ‖x‖)
    (hCpos : ∀ x : Pos d, ‖x‖ < δ.ρC → 0 < δ.rC ‖x‖)
    (hC0 : ∀ x : Pos d, δ.ρC ≤ ‖x‖ → δ.rC ‖x‖ = 0)
    (hPpos : ∀ x : Pos d, ‖x‖ < δ.ρP → 0 < δ.rP ‖x‖)
    (hP0 : ∀ x : Pos d, δ.ρP ≤ ‖x‖ → δ.rP ‖x‖ = 0)
    (hπs : Continuous δ.π) (hπ0 : ∀ x, 0 ≤ δ.π x) (hπc : HasCompactSupport δ.π)
    (hgs : Continuous δ.g) (hg0 : ∀ x, 0 ≤ δ.g x) (y : Phase d) :
    ENNReal.ofReal (failF δ s y) = ENNReal.ofReal (δ.rC ‖y.1‖) *
      ∫⁻ u, ENNReal.ofReal (δ.rP ‖y.2 - u‖) ∂(capLawU δ.π δ.g) := by
  have hd1 : 1 ≤ d := by omega
  set rP' : ℝ → ℝ := fun t => δ.rP |t| with hrP'
  have hnP : (fun x : Pos d => rP' ‖x‖) = fun x => δ.rP ‖x‖ := funext fun x => by simp [hrP']
  have hrPc : Continuous rP' :=
    KineticRiesz.Impl.LaneG.FailEnt.continuous_rad_abs hd1 (by exact hPs)
  have hrPs : HasCompactSupport rP' :=
    KineticRiesz.Impl.LaneG.FailEnt.hasCompactSupport_rad_abs hd1 hP0
  obtain ⟨B, hB⟩ := hrPc.bounded_above_of_compact_support hrPs
  have hint := fcirc_integrand_integrable hd1 hrPc.measurable (B := B)
    (fun r => by rw [← Real.norm_eq_abs]; exact hB r) hπs.measurable hπ0 hg0
    (hπs.integrable_of_hasCompactSupport hπc) hgs y.2
  have hint' : Integrable fun u => δ.rP ‖y.2 - u‖ * pairVelDens δ.π δ.g u := by
    simpa only [hrP', abs_norm] using hint
  have hrP0 : ∀ v : Pos d, 0 ≤ δ.rP ‖v‖ := fun v => by
    rcases lt_or_ge ‖v‖ δ.ρP with h | h
    · exact (hPpos v h).le
    · exact (hP0 v h).ge
  have hrC0 : 0 ≤ δ.rC ‖y.1‖ := by
    rcases lt_or_ge ‖y.1‖ δ.ρC with h | h
    · exact (hCpos _ h).le
    · exact (hC0 _ h).ge
  have hnn : ∀ u, 0 ≤ δ.rP ‖y.2 - u‖ * pairVelDens δ.π δ.g u := fun u =>
    mul_nonneg (hrP0 _) (pairVelDens_nonneg hπ0 hg0 u)
  have hmeas : Measurable fun u : Pos d => ENNReal.ofReal (δ.rP ‖y.2 - u‖) :=
    ENNReal.measurable_ofReal.comp (hPs.comp (continuous_const.sub continuous_id)).measurable
  rw [failF_of_two_le _ _ hd]
  show ENNReal.ofReal (δ.rC ‖y.1‖ * ∫ u, δ.rP ‖y.2 - u‖ * pairVelDens δ.π δ.g u) = _
  rw [ENNReal.ofReal_mul hrC0, ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall hnn),
    capLawU_eq hd1 hπs.measurable hgs.measurable hπ0 hg0,
    lintegral_withDensity_eq_lintegral_mul (volume : Measure (Pos d))
      (f := fun u => ENNReal.ofReal (pairVelDens δ.π δ.g u))
      (ENNReal.measurable_ofReal.comp (measurable_pairVelDens hπs.measurable
        hgs.measurable)) hmeas]
  congr 1
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hrP0 _), mul_comm]

theorem pair_kernel_gen_iso {s : ℝ} {δ : FailData d}
    (hPs : Continuous fun x : Pos d => δ.rP ‖x‖)
    (hrC0 : ∀ x : Pos d, 0 ≤ δ.rC ‖x‖)
    (hDensity : ∀ y : Phase d, ENNReal.ofReal (failF δ s y) = ENNReal.ofReal (δ.rC ‖y.1‖) *
      ∫⁻ u, ENNReal.ofReal (δ.rP ‖y.2 - u‖) ∂(capLawU δ.π δ.g))
    (E : ℝ × Pos d × Pos d × ℝ → Pos d)
    (hE : ∀ F : Pos d → ℝ≥0∞, Measurable F →
      ∫⁻ q, F (E q) ∂(pairParamLawIso S δ.π δ.ϑ δ.g) = ∫⁻ u, F u ∂(capLawPlus δ.π δ.g)) (y : Phase d) :
    ∑ b : Fin 2, ∫⁻ q, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • E q‖)
        ∂(pairParamLawIso S δ.π δ.ϑ δ.g) = 2 * ENNReal.ofReal (failF δ s y) := by
  set G : Pos d → ℝ≥0∞ := fun u => ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - u‖) with hGdef
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hPs.comp (continuous_const.sub continuous_id)).measurable)
  have hGb : ∀ b : Fin 2, Measurable fun u : Pos d => G (pairSgn b • u) :=
    fun b => hGm.comp (show Measurable fun u : Pos d => pairSgn b • u from (continuous_id.const_smul (pairSgn b)).measurable)
  have h1 : ∀ b : Fin 2, ∫⁻ q, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • E q‖)
      ∂(pairParamLawIso S δ.π δ.ϑ δ.g) = ∫⁻ u, G (pairSgn b • u) ∂(capLawPlus δ.π δ.g) :=
    fun b => hE (fun u => G (pairSgn b • u)) (hGb b)
  simp only [h1]
  rw [sum_sgn_lintegral_capLawPlus hGm]
  congr 1
  have hmeas : Measurable fun u : Pos d => ENNReal.ofReal (δ.rP ‖y.2 - u‖) :=
    ENNReal.measurable_ofReal.comp (hPs.comp (continuous_const.sub continuous_id)).measurable
  rw [hDensity y, ← lintegral_const_mul _ hmeas]
  refine lintegral_congr fun u => ?_
  simp only [hGdef]
  rw [ENNReal.ofReal_mul (hrC0 _)]

theorem iso_kernel_eq (hS : IsSec5Symmetry S) {δ : FailData d} (x : Phase d) (b : Fin 2) (p : ℝ) (n : Pos d) :
    ENNReal.ofReal (δ.rC ‖S x.1‖ * δ.rP ‖S x.2 - pairSgn b • (p • n)‖) =
      ENNReal.ofReal (δ.rC ‖x.1‖ * δ.rP ‖x.2 - pairSgn b • (p • S n)‖) := by
  have h1 : ‖S x.1‖ = ‖x.1‖ := S.norm_map _
  have h2 : S x.2 - pairSgn b • (p • n) = S (x.2 - pairSgn b • (p • S n)) := by
    rw [map_sub, map_smul, map_smul, hS n]
  rw [h1, h2, S.norm_map]

theorem failMixIso_map_apply (hd : 2 ≤ d) {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {lam : ℝ}
    (hlam : 0 < lam) (δ : FailData d) (j n : ℕ) {α : Type*} [MeasurableSpace α]
    {F : Config d (grpSize d * n) → α} (hF : Measurable F) {B : Set α} (hB : MeasurableSet B) :
    (failMixIso S hd δ s lam j n).map F B =
      (2 : ℝ≥0∞)⁻¹ *
        (((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLawIso S hd δ s lam (grpSize d * n)))[|
            {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
              (fun i => (ω i).1.1) (fun i => (ω i).1.2)}])
          {ω | F (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
              (stepH δ.H (grpSize d * n)) (-stepH δ.H (grpSize d * n))
              (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0)) ∈ B} +
        ((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLawIso S hd δ s lam (grpSize d * n)))[|
            {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
              (fun i => (ω i).1.1) (fun i => (ω i).1.2)}])
          {ω | F (fun i =>
              (S (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
                (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                  (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) i).1,
              S (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
                (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                  (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) i).2)) ∈ B}) := by
  set h := stepH δ.H (grpSize d * n) with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEm : Measurable (exactFlowAt (odeField s lam) (-h) h (-h) :
      Config d (grpSize d * n) → Config d (grpSize d * n)) :=
    measurable_exactFlowAt hs hlam hh ⟨le_rfl, by linarith⟩
  have hEp : Measurable (exactFlowAt (odeField s lam) (-h) h h :
      Config d (grpSize d * n) → Config d (grpSize d * n)) :=
    measurable_exactFlowAt hs hlam hh ⟨by linarith, le_rfl⟩
  have hSc : Continuous S := S.continuous
  have hSp : Measurable (fun Z : Config d (grpSize d * n) => fun i =>
      (S (exactFlowAt (odeField s lam) (-h) h h Z i).1,
        S (exactFlowAt (odeField s lam) (-h) h h Z i).2)) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hi : Measurable fun Z : Config d (grpSize d * n) => exactFlowAt (odeField s lam) (-h) h h Z i :=
      (measurable_pi_apply i).comp hEp
    exact (hSc.measurable.comp (measurable_fst.comp hi)).prodMk
      (hSc.measurable.comp (measurable_snd.comp hi))
  have hW0 : ∀ X : Config d (grpSize d), groupOrbitOf s (lam / (grpSize d * n : ℕ)) X 0 = X :=
    fun X => groupOrbitOf_zero _ _ X
  let μ := centralIso S hd δ s lam j n
  change ((2 : ℝ≥0∞)⁻¹ •
      (μ.map (exactFlowAt (odeField s lam) (-h) h (-h)) +
        (μ.map (exactFlowAt (odeField s lam) (-h) h h)).map (phaseMap S))).map F B = _
  have hmap : (μ.map (exactFlowAt (odeField s lam) (-h) h h)).map (phaseMap S) =
      μ.map ((phaseMap S) ∘ exactFlowAt (odeField s lam) (-h) h h) :=
    Measure.map_map (measurable_phaseMap' S) hEp
  have hSp' : Measurable ((phaseMap S) ∘ exactFlowAt (odeField s lam) (-h) h h) :=
    (measurable_phaseMap' S).comp hEp
  rw [hmap]
  dsimp only [μ, centralIso]
  rw [Measure.map_smul, Measure.map_add _ _ hF, Measure.smul_apply, Measure.add_apply,
    Measure.map_map hF hEm, Measure.map_map hF hSp', smul_eq_mul,
    centralLaw_map_apply _ _ _ _ hW0 (hF.comp hEm) hB,
    centralLaw_map_apply _ _ _ _ hW0 (hF.comp hSp') hB]
  all_goals first | rfl | exact hF.aemeasurable

theorem failMixIso_map_le_sepOff (hd : 2 ≤ d) {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {δ δref : FailData d}
    (hδref : IsFailData d s δref)
    (hc : ∀ j, cpLaw δref j = cpLaw δ j) (hD : δref.D = δ.D)
    (hρC : δref.ρC = δ.ρC) (hρP : δref.ρP = δ.ρP) (hC₀ : δref.C₀ = δ.C₀)
    (hR₀ : δref.R₀ = δ.R₀) (hr : δref.r = δ.r) (hρ₄ : δref.ρ₄ = δ.ρ₄) (hc₄ : δref.c₄ = δ.c₄)
    {lam : ℝ} (hlam : 0 < lam) (j k : ℕ) {ε : ℝ} (hε : 0 < ε)
    [∀ N, IsProbabilityMeasure (internalLawIso S hd δ s lam N)]
    {α : Type*} [MeasurableSpace α] :
    ∀ᶠ n : ℕ in atTop, ∀ (sel : Fin n → Prop) [DecidablePred sel], Fintype.card {i // sel i} ≤ k →
      ∀ {F : Config d (grpSize d * n) → α}, Measurable F → ∀ {B : Set α}, MeasurableSet B →
      ENNReal.ofReal (1 - ε) * (failMixIso S hd δ s lam j n).map F B ≤
        (2 : ℝ≥0∞)⁻¹ *
          (((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLawIso S hd δ s lam (grpSize d * n)))[|
              sepOff (fun x : (Pos d × Pos d) × Config d (grpSize d) => x.1.1)
                (8 * sepB δ.D (grpSize d * n)) sel])
            {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
                (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
              F (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                (stepH δ.H (grpSize d * n)) (-stepH δ.H (grpSize d * n))
                (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                  (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0)) ∈ B} +
          ((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLawIso S hd δ s lam (grpSize d * n)))[|
              sepOff (fun x : (Pos d × Pos d) × Config d (grpSize d) => x.1.1)
                (8 * sepB δ.D (grpSize d * n)) sel])
            {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
                (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
              F (fun i =>
                (S (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                  (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
                  (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                    (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) i).1,
                S (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                  (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
                  (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                    (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) i).2)) ∈ B}) := by
  filter_upwards [fiii1_cond_le hs hδref j k hε] with n hn sel _ hsel F hF B hB
  have h := hn (internalLawIso S hd δ s lam (grpSize d * n)) sel hsel
  rw [hc j, hD, hρC, hρP, hC₀, hR₀, hr, hρ₄, hc₄] at h
  have hA := measurableSet_allowed_fst (Θ := Config d (grpSize d)) (hs.imp id And.left) δ.D δ.ρC δ.ρP
    δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
  rw [failMixIso_map_apply S hd hs hlam δ j n hF hB, mul_left_comm, mul_add]
  gcongr
  · exact cond_le_inter hA h _
  · exact cond_le_inter hA h _



end KineticRiesz.Pro.CovPlane
