import Mathlib
import TerminalFieldCoulomb.Hierarchy.NoisePermLaw
import TerminalFieldCoulomb.Hierarchy.MarginalDensity
import TerminalFieldCoulomb.Hierarchy.NoiseIndep
import TerminalFieldCoulomb.Hierarchy.AuxRelabel
import TerminalFieldCoulomb.Cube.PathWeightEndpoint
import TerminalFieldCoulomb.Cube.PathWeightDensity
import TerminalFieldCoulomb.Cube.CubeWeakConcreteGi

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

section EquivariantPathFunctional

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

/-- **Equivariance of the expectation of a general path functional** (the general form of
`integral_comp_equivariant`): for a bounded measurable functional `F(w, y)` of the continuous noise
path and the launch point, if `Law(L Y₀) = Law(Y₀)` for a continuous linear equivalence `L` then
`E F(W(·)(τ⁻¹ ·), L Y₀) = E F(W, Y₀)`.  Only the independence of the launch and the noise and the
invariance of the path law under coordinate permutations are used. -/
theorem integral_pathFunctional_equivariant [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W) {Y₀ : Ω → E} (hY₀ : Measurable[ℱ 0] Y₀)
    (L : E ≃L[ℝ] E) (τ : Equiv.Perm ι) (hY₀L : P.map (fun ω => L (Y₀ ω)) = P.map Y₀)
    {F : {w : ℝ≥0 → ι → ℝ // Continuous w} × E → ℝ} (hFm : Measurable F) {c : ℝ}
    (hFc : ∀ p, |F p| ≤ c) :
    ∫ ω, F (⟨fun s j => W s ω (τ.symm j),
        continuous_pi fun j => (continuous_apply _).comp (hW.cont ω)⟩, L (Y₀ ω)) ∂P =
      ∫ ω, F (⟨fun s => W s ω, hW.cont ω⟩, Y₀ ω) ∂P := by
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  have hLm : Measurable L := L.continuous.measurable
  let X : Ω → {w : ℝ≥0 → ι → ℝ // Continuous w} := fun ω => ⟨fun s => W s ω, hW.cont ω⟩
  let X' : Ω → {w : ℝ≥0 → ι → ℝ // Continuous w} := fun ω => ⟨fun s j => W s ω (τ.symm j),
    continuous_pi fun j => (continuous_apply _).comp (hW.cont ω)⟩
  have hpath : Measurable[noiseSigma W] (fun ω s => W s ω) :=
    @Measurable.of_eval _ _ _ (noiseSigma W) _ _ fun s => measurable_noise_noiseSigma s
  have hXm' : Measurable[noiseSigma W] X :=
    @Measurable.subtype_mk Ω _ (noiseSigma W) _ _ _ hpath (fun ω => hW.cont ω)
  have hpath' : Measurable[noiseSigma W] (fun ω s j => W s ω (τ.symm j)) :=
    @Measurable.of_eval _ _ _ (noiseSigma W) _ _ fun s =>
      @measurable_pi_iff Ω _ _ (noiseSigma W) _ _ |>.2 fun j =>
        (measurable_pi_apply (τ.symm j)).comp (measurable_noise_noiseSigma s)
  have hX'm' : Measurable[noiseSigma W] X' :=
    @Measurable.subtype_mk Ω _ (noiseSigma W) _ _ _ hpath' _
  have hXm : Measurable X := hXm'.mono (noiseSigma_le hW) le_rfl
  have hX'm : Measurable X' := hX'm'.mono (noiseSigma_le hW) le_rfl
  have hind : ∀ {Z : Ω → {w : ℝ≥0 → ι → ℝ // Continuous w}}, Measurable[noiseSigma W] Z → ∀ {Y' : Ω → E},
      Measurable[ℱ 0] Y' → IndepFun Z Y' P := fun hZ _ hY' =>
    (IndepFun_iff_Indep _ _ P).2 (indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_noiseSigma hW) hZ.comap_le) hY'.comap_le)
  have hlaw : P.map X' = P.map X := by
    ext S hS
    obtain ⟨S', hS', rfl⟩ := hS
    rw [Measure.map_apply hX'm (measurable_subtype_coe hS'), Measure.map_apply hXm
      (measurable_subtype_coe hS')]
    have hm1 : Measurable fun ω (s : ℝ≥0) (j : ι) => W s ω (τ.symm j) :=
      measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun j => hW.measurable_coord s _
    have hm2 : Measurable fun ω (s : ℝ≥0) (j : ι) => W s ω j :=
      measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun j => hW.measurable_coord s _
    have e := congrArg (fun μ : Measure (ℝ≥0 → ι → ℝ) => μ S') (map_noise_coordPerm hW τ.symm)
    simp only [Measure.map_apply hm1 hS', Measure.map_apply hm2 hS'] at e
    exact e
  set g : {w : ℝ≥0 → ι → ℝ // Continuous w} → ℝ := fun x => ∫ y, F (x, y) ∂(P.map Y₀) with hg
  have hgm : Measurable g :=
    (StronglyMeasurable.integral_prod_right (f := fun x y => F (x, y))
      hFm.stronglyMeasurable).measurable
  have hLY₀ : Measurable[ℱ 0] fun ω => L (Y₀ ω) := hLm.comp hY₀
  calc ∫ ω, F (X' ω, L (Y₀ ω)) ∂P = ∫ ω, g (X' ω) ∂P := by
        refine (integral_indep_comp hX'm (hLm.comp hY₀m) (hind hX'm' hLY₀) hFm hFc).trans ?_
        rw [show (⇑L ∘ Y₀) = fun ω => L (Y₀ ω) from rfl, hY₀L]
    _ = ∫ ω, g (X ω) ∂P := by
        rw [← integral_map hX'm.aemeasurable hgm.aestronglyMeasurable, hlaw,
          integral_map hXm.aemeasurable hgm.aestronglyMeasurable]
    _ = ∫ ω, F (X ω, Y₀ ω) ∂P :=
        (integral_indep_comp hXm hY₀m (hind hXm' hY₀) hFm hFc).symm

end EquivariantPathFunctional

section Relabel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Relabelling invariance of the path-weighted density** (`hsym` for `F_N(s)`; A72 step 2).
For a path potential `V` that is invariant under relabelling and a relabelling-invariant launch
density, `∫ F_N(s) · (h ∘ relabel σ) = ∫ F_N(s) · h` for bounded measurable `h`. -/
theorem pathWeightedDens_relabel_integral [IsProbabilityMeasure P] {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ν : ℝ} {Y₀ : Ω → PS N} (hY₀ : Measurable[ℱ 0] Y₀)
    {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y)
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {c₀ : ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hV0 : ∀ σ ∈ Icc 0 s, ∀ y, |V σ y| ≤ c₀)
    (hVσ : ∀ (σ : Equiv.Perm (Fin N)) t y, V t (relabel σ y) = V t y)
    (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun r => W r ω) y s) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hΨm : Measurable fun q : Ω × PS N => Ψ q.1 q.2) (d : ℝ)
    (σ : Equiv.Perm (Fin N)) {h : PS N → ℝ} (hh : Measurable h) {c : ℝ} (hc : ∀ y, |h y| ≤ c) :
    ∫ y, pathWeightedDens P G₀ Ψ (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V W d s y *
        h (relabel σ y) =
      ∫ y, pathWeightedDens P G₀ Ψ (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V W d s y * h y := by
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N
  have hLm : Measurable (relabel σ) := (relabel σ).continuous.measurable
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  have hY₀L : P.map (fun ω => relabel σ (Y₀ ω)) = P.map Y₀ := by
    rw [show (fun ω => relabel σ (Y₀ ω)) = (relabel σ) ∘ Y₀ from rfl,
      ← Measure.map_map hLm hY₀m, hlaw]
    exact Hierarchy.map_withDensity_of_invariant (measurePreserving_relabel σ)
      (ENNReal.measurable_ofReal.comp hG₀m) fun y => by rw [hG₀σ]
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hbc₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hV0 0 ⟨le_rfl, hs⟩ 0)
  have hCw0 : 0 < Real.exp (|d| * (c₀ * s)) := Real.exp_pos _
  have hhL : Measurable (h ∘ relabel σ) := hh.comp hLm
  have hhLc : ∀ y, |(h ∘ relabel σ) y| ≤ c := fun y => hc _
  have e1 := expect_path_weight_eq_integral_pathWeightedDens hW hbL hY₀ hY hG₀m hG₀0 hlaw hs Ψ hΨ
    hΨμ hΨm hVm hV0 hhL hhLc d
  have e2 := expect_path_weight_eq_integral_pathWeightedDens hW hbL hY₀ hY hG₀m hG₀0 hlaw hs Ψ hΨ
    hΨμ hΨm hVm hV0 hh hc d
  rw [← e2]
  simp only [comp_apply] at e1
  rw [← e1]
  -- pathwise identification
  have hpath : ∀ᵐ ω ∂P, ∀ r, 0 ≤ r →
      Y r ω = HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) (fun t => W t ω)
        (Y₀ ω) r := by
    filter_upwards [hY.isPathSolution] with ω hω r hr
    exact HRS.ode_additive_unique univ isOpen_univ _ hbL.toLoc (noiseVec N ν) _ (hW.cont ω)
      (Y₀ ω) hω
      (HRS.isPathSolution_picardLim _ hbL (noiseVec N ν) (hW.cont ω) (hW.zero ω) (Y₀ ω))
      (fun _ _ _ => mem_univ _) (fun _ _ _ => mem_univ _) r hr (by simp)
  set b' := zetaAuxDrift ψ ξ ζ a b E N with hb'
  set σn := noiseVec N ν with hσn
  set τ := Equiv.prodCongr σ.symm (Equiv.refl (Fin 3)) with hτ
  have hbLσ := zetaAuxDrift_relabel ψ ξ ζ a b E σ (N := N)
  have hσL := relabel_noiseVec (N := N) ν σ
  -- the path functional
  have hwmX : ∀ t, Measurable fun θ : {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w} => θ.1 t :=
    fun t => (measurable_pi_apply t).comp measurable_subtype_coe
  have hΦX := measurable_picardLim_uncurry
    (Θ := {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w}) b' hbL σn
    (w := fun w => w.1) (fun w => w.2) hwmX s
  have hAX := measurable_pathAction_param
    (Θ := {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w}) hbL (σn := σn) (w := fun w => w.1)
    (fun w => w.2) hwmX hVm hs
  set F : {w : ℝ≥0 → Fin N × Fin 3 → ℝ // Continuous w} × PS N → ℝ := fun p =>
    h (HRS.picardLim b' σn p.1.1 p.2 s) * Real.exp (-d * pathAction b' σn V p.1.1 s p.2) with hF
  have hFm : Measurable F :=
    (hh.comp hΦX).mul (Real.measurable_exp.comp (measurable_const.mul hAX))
  have hFc : ∀ p, |F p| ≤ c * Real.exp (|d| * (c₀ * s)) := fun p => by
    simp only [hF]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hc _) ?_ (Real.exp_pos _).le hc0
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_pathAction_le b' σn hV0 _ ⟨hs, le_rfl⟩ _) (abs_nonneg _)
  have key := integral_pathFunctional_equivariant hW hY₀ (relabel σ) τ hY₀L hFm hFc
  have hpa : ∀ (w : ℝ≥0 → Fin N × Fin 3 → ℝ), Continuous w → ∀ y,
      pathAction b' σn V (fun r j => w r (τ.symm j)) s (relabel σ y) =
        pathAction b' σn V w s y := fun w hw y => by
    unfold pathAction
    refine intervalIntegral.integral_congr fun r _ => ?_
    beta_reduce
    rw [picardLim_equivariant (relabel σ) τ hbL hbLσ hσL hw, hVσ]
  have lhs : ∫ ω, F (⟨fun r j => W r ω (τ.symm j),
        continuous_pi fun j => (continuous_apply _).comp (hW.cont ω)⟩, relabel σ (Y₀ ω)) ∂P =
      ∫ ω, h (relabel σ (Y s ω)) * Real.exp (-d * ∫ r in (0 : ℝ)..s, V r (Y r ω)) ∂P := by
    refine integral_congr_ae ((hpath).mono fun ω hω => ?_)
    simp only [hF]
    rw [picardLim_equivariant (relabel σ) τ hbL hbLσ hσL (hW.cont ω), hpa _ (hW.cont ω), hω s hs]
    congr 3
    unfold pathAction
    exact intervalIntegral.integral_congr fun r hr => by
      rw [Set.uIcc_of_le hs] at hr
      simp only [hω r hr.1]
  have rhs : ∫ ω, F (⟨fun r => W r ω, hW.cont ω⟩, Y₀ ω) ∂P =
      ∫ ω, h (Y s ω) * Real.exp (-d * ∫ r in (0 : ℝ)..s, V r (Y r ω)) ∂P := by
    refine integral_congr_ae ((hpath).mono fun ω hω => ?_)
    simp only [hF]
    rw [hω s hs]
    congr 3
    unfold pathAction
    exact intervalIntegral.integral_congr fun r hr => by
      rw [Set.uIcc_of_le hs] at hr
      simp only [hω r hr.1]
  rw [← lhs, ← rhs]
  exact key

end Relabel

universe u

/-- The cube path potential `∑ⱼ cⱼ · ∇_v u(σ, zⱼ)` is invariant under relabelling (the corresponding source passage;
`clipTerm_perm`). -/
theorem pathPotential_relabel {N : ℕ} (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (u : ℝ → Phase1 → ℝ) (σ : Equiv.Perm (Fin N)) (t : ℝ) (y : PS N) :
    pathPotential ψ ξ a b E N u t (relabel σ y) = pathPotential ψ ξ a b E N u t y := by
  unfold pathPotential
  simp only [relabel_apply]
  simp_rw [clipTerm_perm]
  exact Equiv.sum_comp σ fun j => fderiv ℝ (u t) (y.1 j, y.2 j) (0, clipTerm ψ ξ a b E N t y.1 j)

/-- The concrete cube path potential is invariant under relabelling. -/
theorem presPathPotential_relabel {Ω₂ : Type*} [MeasurableSpace Ω₂] {N : ℕ} (ψ : Space → ℝ)
    (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space) (P₂ : Measure Ω₂)
    (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (φ : Phase → ℝ) (T : ℝ) (σ : Equiv.Perm (Fin N))
    (t : ℝ) (y : PS N) :
    presPathPotential ψ ξ a b E N P₂ Bm ν φ T t (relabel σ y) =
      presPathPotential ψ ξ a b E N P₂ Bm ν φ T t y :=
  pathPotential_relabel ψ ξ a b E _ σ t y

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Relabelling invariance of the concrete cube density `F_N(s)`** (`hsym` of A72 step 2): for
any inverse path maps `Ψ` at the time `s ∈ [0,T]` (left inverses of the time-`s` path map,
measure preserving, jointly measurable),
`∫ F_N(s) · (h ∘ relabel σ) = ∫ F_N(s) · h` for bounded measurable `h`. -/
theorem cubeDens_relabel_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B) {ν : ℝ}
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν) Y₀
      (fun _ => ⊤) Y)
    {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ k + m) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := k + m) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d : ℝ) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hΨ : ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
      (noiseVec (k + m) ν) (fun r => W r ω) y s) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ s ω) volume volume)
    (hΨm : Measurable fun q : Ω × PS (k + m) => Ψ s q.1 q.2)
    (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ} (hh : Measurable h) {c : ℝ}
    (hc : ∀ y, |h y| ≤ c) :
    ∫ y, cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s y * h (relabel σ y) =
      ∫ y, cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s y * h y := by
  obtain ⟨m1, -, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testH.{u} hψ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  exact pathWeightedDens_relabel_integral hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField
    (hY₀ 0) hY hG₀m (preparedDensityPS_nonneg hf₀ hχ hp) hlaw
    (fun σ y => preparedDensityPS_relabel χ η R p f₀ σ y) hVm hs.1
    (fun σ' hσ' y => hV0 σ' ⟨hσ'.1, hσ'.2.trans hs.2⟩ y)
    (fun σ' t y => presPathPotential_relabel ψ ξ a b _ P₂ Bm ν _ T σ' t y) (Ψ s) hΨ hΨμ hΨm d σ hh hc

end TerminalFieldCoulomb.Cube
