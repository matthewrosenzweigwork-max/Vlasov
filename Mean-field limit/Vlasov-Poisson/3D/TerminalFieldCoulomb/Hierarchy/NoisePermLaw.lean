import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalDensity
import TerminalFieldCoulomb.Recovery.ExchLaw

/-!
# Relabelling invariance of the law of an additive-noise SDE solution (general HRS layer)

* `map_noise_coordPerm`: the path law of a Brownian filtration process `W` (on the product
  σ-algebra of `ℝ≥0 → ι → ℝ`) is invariant under any permutation of the coordinates.
* `picardLim_equivariant`: if a continuous linear equivalence `L` commutes with the drift and
  carries the noise vector `σ i` to `σ (τ i)`, then `L` maps the path solution from `y` driven by
  `w` to the path solution from `L y` driven by the relabelled path `w(·)(τ⁻¹ ·)`.
* `integral_comp_equivariant`: hence, if moreover the launch law is `L`-invariant, then
  `E h(L Y_t) = E h(Y_t)` for every bounded measurable `h`: the time marginals are `L`-invariant.
  No exchangeability is assumed; it is derived from the independence of the launch and the noise,
  the i.i.d. Brownian coordinates, and pathwise uniqueness.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

/-- **The Brownian path law is invariant under relabelling of the coordinates.** -/
theorem map_noise_coordPerm [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    (τ : Equiv.Perm ι) :
    P.map (fun ω (t : ℝ≥0) (i : ι) => W t ω (τ i)) = P.map (fun ω t i => W t ω i) := by
  set f : ι → Ω → (ℝ≥0 → ℝ) := fun k ω t => W t ω k with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    measurable_pi_iff.2 fun t => hW.measurable_coord t k
  have hid : ∀ i j, P.map (f i) = P.map (f j) := fun i j =>
    Recovery.map_bm_path_eq (hW.isBrownianReal i).toIsPreBrownianReal
      (hW.isBrownianReal j).toIsPreBrownianReal (fun t => hW.measurable_coord t i)
      (fun t => hW.measurable_coord t j)
  have hperm := Recovery.map_perm_of_iIndepFun (fun k => (hfm k).aemeasurable)
    hW.iIndepFun_coord hid τ
  set sw : (ι → ℝ≥0 → ℝ) → (ℝ≥0 → ι → ℝ) := fun v t i => v i t with hsw
  have hswm : Measurable sw := measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun i =>
    (measurable_pi_apply t).comp (measurable_pi_apply i)
  have hv : Measurable fun ω i => f i ω := measurable_pi_iff.2 hfm
  have hv' : Measurable fun ω i => f (τ i) ω := measurable_pi_iff.2 fun i => hfm _
  calc P.map (fun ω (t : ℝ≥0) (i : ι) => W t ω (τ i))
      = (P.map fun ω i => f (τ i) ω).map sw := by rw [Measure.map_map hswm hv']; rfl
    _ = (P.map fun ω i => f i ω).map sw := by rw [hperm]
    _ = P.map (fun ω t i => W t ω i) := by rw [Measure.map_map hswm hv]; rfl

section Equivariant

variable {b : ℝ → E → E} {σ : ι → E} (L : E ≃L[ℝ] E) (τ : Equiv.Perm ι)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem addNoise_equivariant (hσL : ∀ i, L (σ i) = σ (τ i)) (w : ℝ≥0 → ι → ℝ) (t : ℝ) :
    HRS.addNoise σ (fun s j => w s (τ.symm j)) t = L (HRS.addNoise σ w t) := by
  unfold HRS.addNoise
  rw [map_sum]
  simp_rw [map_smul, hσL]
  exact (Equiv.sum_comp τ fun j => w t.toNNReal (τ.symm j) • σ j).symm.trans
    (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem intervalIntegral_continuousLinearEquiv (f : ℝ → E) (a c : ℝ) :
    ∫ s in a..c, L (f s) = L (∫ s in a..c, f s) := by
  simp only [intervalIntegral, ContinuousLinearEquiv.integral_comp_comm, map_sub]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem picardIter_equivariant (hbL : ∀ s y, b s (L y) = L (b s y))
    (hσL : ∀ i, L (σ i) = σ (τ i)) (w : ℝ≥0 → ι → ℝ) (y : E) (n : ℕ) (t : ℝ) :
    HRS.picardIter b σ (fun s j => w s (τ.symm j)) (L y) n t = L (HRS.picardIter b σ w y n t) := by
  induction n generalizing t with
  | zero => simp only [HRS.picardIter, map_add, addNoise_equivariant L τ hσL]
  | succ n ih =>
    simp only [HRS.picardIter, map_add, addNoise_equivariant L τ hσL, ih, hbL,
      intervalIntegral_continuousLinearEquiv]

/-- **Equivariance of the path solution.** -/
theorem picardLim_equivariant (hb : HRS.IsLipschitzDrift b) (hbL : ∀ s y, b s (L y) = L (b s y))
    (hσL : ∀ i, L (σ i) = σ (τ i)) {w : ℝ≥0 → ι → ℝ} (hw : Continuous w) (y : E) (t : ℝ) :
    HRS.picardLim b σ (fun s j => w s (τ.symm j)) (L y) t = L (HRS.picardLim b σ w y t) := by
  have hw' : Continuous fun s j => w s (τ.symm j) :=
    continuous_pi fun j => (continuous_apply _).comp hw
  have h1 := HRS.tendsto_picardIter b hb σ hw' (L y) t
  have h2 := (L.continuous.tendsto _).comp (HRS.tendsto_picardIter b hb σ hw y t)
  refine tendsto_nhds_unique h1 ?_
  refine h2.congr fun n => ?_
  simp only [comp_apply, picardIter_equivariant L τ hbL hσL]

end Equivariant

/-- **Invariance of the time marginals under an equivariant linear map** (general HRS layer).
For the global strong solution of `dY = b(s, Y) ds + ∑ σᵢ dWᵢ` from an `ℱ₀`-measurable launch,
if `L` commutes with `b`, `L σᵢ = σ_{τ i}`, and `Law(L Y₀) = Law(Y₀)`, then
`E h(L Y_t) = E h(Y_t)` for every bounded measurable `h` and `t ≥ 0`. -/
theorem integral_comp_equivariant [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    {b : ℝ → E → E} (hb : HRS.IsLipschitzDrift b) {σ : ι → E} {Y₀ : Ω → E}
    (hY₀ : Measurable[ℱ 0] Y₀) {Y : ℝ → Ω → E}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ (fun _ => ⊤) Y)
    (L : E ≃L[ℝ] E) (τ : Equiv.Perm ι) (hbL : ∀ s y, b s (L y) = L (b s y))
    (hσL : ∀ i, L (σ i) = σ (τ i)) (hY₀L : P.map (fun ω => L (Y₀ ω)) = P.map Y₀)
    {t : ℝ} (ht : 0 ≤ t) {h : E → ℝ} (hh : Measurable h) {c : ℝ} (hc : ∀ y, |h y| ≤ c) :
    ∫ ω, h (L (Y t ω)) ∂P = ∫ ω, h (Y t ω) ∂P := by
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  have hLm : Measurable L := L.continuous.measurable
  set C := {w : ℝ≥0 → ι → ℝ // Continuous w}
  -- the continuous noise path and its relabelling
  let X : Ω → C := fun ω => ⟨fun s => W s ω, hW.cont ω⟩
  let X' : Ω → C := fun ω => ⟨fun s j => W s ω (τ.symm j),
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
  have hΦ := measurable_picardLim_uncurry (Θ := C) b hb σ (w := fun w => w.1) (fun w => w.2)
    (fun s => (measurable_pi_apply s).comp measurable_subtype_coe) t
  set F : C × E → ℝ := fun p => h (HRS.picardLim b σ p.1.1 p.2 t) with hF
  have hFm : Measurable F := hh.comp hΦ
  have hFc : ∀ p, |F p| ≤ c := fun p => hc _
  have hind : ∀ {Z : Ω → C}, Measurable[noiseSigma W] Z → ∀ {Y' : Ω → E},
      Measurable[ℱ 0] Y' → IndepFun Z Y' P := fun hZ _ hY' =>
    (IndepFun_iff_Indep _ _ P).2 (indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_noiseSigma hW) hZ.comap_le) hY'.comap_le)
  -- the laws of `X` and `X'` agree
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
  -- outer integrand
  set g : C → ℝ := fun x => ∫ y, F (x, y) ∂(P.map Y₀) with hg
  have hgm : Measurable g :=
    (StronglyMeasurable.integral_prod_right (f := fun x y => F (x, y))
      hFm.stronglyMeasurable).measurable
  have hLY₀ : Measurable[ℱ 0] fun ω => L (Y₀ ω) := hLm.comp hY₀
  calc ∫ ω, h (L (Y t ω)) ∂P = ∫ ω, F (X' ω, L (Y₀ ω)) ∂P := by
        refine integral_congr_ae ((ae_eq_picardLim hW hb hY ht).mono fun ω hω => ?_)
        simp only [hω, hF, X']
        rw [picardLim_equivariant L τ hb hbL hσL (hW.cont ω)]
    _ = ∫ ω, g (X' ω) ∂P := by
        refine (integral_indep_comp hX'm (hLm.comp hY₀m) (hind hX'm' hLY₀) hFm hFc).trans ?_
        rw [show (⇑L ∘ Y₀) = fun ω => L (Y₀ ω) from rfl, hY₀L]
    _ = ∫ ω, g (X ω) ∂P := by
        rw [← integral_map hX'm.aemeasurable hgm.aestronglyMeasurable, hlaw,
          integral_map hXm.aemeasurable hgm.aestronglyMeasurable]
    _ = ∫ ω, F (X ω, Y₀ ω) ∂P :=
        (integral_indep_comp hXm hY₀m (hind hXm' hY₀) hFm hFc).symm
    _ = ∫ ω, h (Y t ω) ∂P := by
        refine integral_congr_ae ((ae_eq_picardLim hW hb hY ht).mono fun ω hω => ?_)
        simp only [hω, hF, X]

end TerminalFieldCoulomb.Hierarchy
