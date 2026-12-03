import Mathlib
import TerminalFieldCoulomb.Prescribed.FlowMarginal
import TerminalFieldCoulomb.Prescribed.Tests
import TerminalFieldCoulomb.Prescribed.Brownian3

/-!
# `pres_flow_volume` after the expectation over the noise (manuscript the corresponding source passage)

the corresponding source passage: the prescribed phase flow is a volume-preserving `C¹` diffeomorphism; for each Brownian
sample the velocity displacement is at most `D = T‖E‖_∞ + √(2ν)|W_t - W_s|`, so the evolved
density at a terminal point `(y', v')` is controlled by the density at velocity distance `≤ D`;
its velocity integral is `≤ C(1 + D)³`, with bounded expectation. Consequently the spatial
marginal of the prescribed evolution of `σ(z) = (1 + |z|²)⁻⁸`, of `f₀` and of
`f_s⁰ + |∇_v f_s⁰|` has bounded mass and supremum.

Formalization.
* `exists_marginal_density` (core): given a pathwise bound `k(w_t - w_s)` on the velocity
  integrals of the evolved density, there is a measurable spatial density `η ≤ C`
  (`C ≥ E k(...)`) with `∫ g(z) E[φ(Y_t(z))] dz = ∫ η φ` for every measurable `φ ≥ 0`
  (Tonelli on `Ω × ℝ⁶` through a measurable modification of the noise path, then
  Radon–Nikodym).
* `lintegral_vel_weight_le`: the pathwise `σ` bound,
  `∫ σ(Ψ⁻¹(y', v')) dv' ≤ |B(0, 2D)| + 4⁸ ∫ (1 + |v|²)⁻⁸ dv` (`≤ C(1 + D)³`).
* `pres_flow_volume_ball`, `pres_flow_volume_weight`: the exported statements, constants chosen
  before the probability space, the Brownian motion, `ν ∈ [0, 1]`, the field (only `‖E‖ ≤ M` is
  used, so they are uniform over spatial mollifications), `0 ≤ s ≤ t ≤ T` and the density.
* `pres_flow_volume_initial`, `pres_flow_volume_majorant`: the instances `f₀` and
  `f_s⁰ + |∇_v f_s⁰|` (uniformly in `s ∈ [0, T]`).
* `presFlow_diffeo`: the `C¹`-diffeomorphism / determinant-one clause.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

/-! ### Measurable modification of the noise path -/

section Modification

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space}

theorem measurable_noisePath (hBm : ∀ r, Measurable (B r)) (ν r : ℝ) :
    Measurable fun ω => noisePath B ν ω r :=
  by have h := (hBm r.toNNReal).const_smul (Real.sqrt (2 * ν)); exact h

/-- A measurable `C(ℝ, ℝ³)`-valued version of the noise path. -/
theorem exists_measurable_path (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) (ν : ℝ) :
    ∃ gp : Ω → C(ℝ, Space), Measurable gp ∧ ∀ᵐ ω ∂P, ⇑(gp ω) = noisePath B ν ω := by
  classical
  set S := toMeasurable P {ω | ¬ Continuous fun r => B r ω}
  have hS0 : P S = 0 := by rw [measure_toMeasurable]; exact hBc
  have hA : MeasurableSet Sᶜ := (measurableSet_toMeasurable _ _).compl
  have hcont : ∀ ω ∈ Sᶜ, Continuous (noisePath B ν ω) := by
    intro ω hω
    have : Continuous fun r => B r ω := by
      by_contra hne; exact hω (subset_toMeasurable _ _ hne)
    exact (this.comp continuous_real_toNNReal).const_smul (Real.sqrt (2 * ν))
  set gp : Ω → C(ℝ, Space) := fun ω =>
    if h : ω ∈ Sᶜ then ⟨noisePath B ν ω, hcont ω h⟩ else 0 with hgdef
  refine ⟨gp, ?_, ?_⟩
  · rw [ContinuousMap.measurable_iff_eval]
    intro r
    have e : (fun ω => gp ω r) = Sᶜ.indicator fun ω => noisePath B ν ω r := by
      funext ω
      by_cases h : ω ∈ Sᶜ
      · simp only [hgdef, dif_pos h, indicator_of_mem h]; rfl
      · simp only [hgdef, dif_neg h, indicator_of_notMem h]; rfl
    rw [e]
    exact (measurable_noisePath hBm ν r).indicator hA
  · have : ∀ᵐ ω ∂P, ω ∈ Sᶜ := by rw [ae_iff]; simpa using hS0
    filter_upwards [this] with ω hω
    simp only [hgdef, dif_pos hω]
    rfl

end Modification

/-! ### Pathwise change of variables -/

section Pathwise

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- Lebesgue integrals over phase space as iterated integrals `∫ dy ∫ dv`. -/
theorem lintegral_phase {F : Phase → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ y, ∫⁻ v, F (phase y v) := by
  have hmp := WithLp.volume_preserving_toLp Space Space
  rw [← hmp.lintegral_comp hF, Measure.volume_eq_prod,
    lintegral_prod (fun p : Space × Space => F (WithLp.toLp 2 p))
      (hF.comp (WithLp.measurable_toLp 2 _)).aemeasurable]
  rfl

/-- Pathwise: if the velocity integrals of the evolved density `g ∘ Ψ⁻¹` are bounded by `κ`,
then `∫ g(z) 1_A(Y_t(z)) dz ≤ κ |A|`. -/
theorem lintegral_indicator_presFlow_le (hE : IsC1SpaceField E DE) {w : ℝ → Space}
    (hw : Continuous w) (s t : ℝ) {g : Phase → ℝ≥0∞} (hg : Measurable g) {κ : ℝ≥0∞}
    (hκ : ∀ G : Phase → Phase, Continuous G → (∀ z', presFlow E w s (G z') t = z') →
      ∀ y', ∫⁻ v', g (G (phase y' v')) ≤ κ)
    {A : Set Space} (hA : MeasurableSet A) :
    ∫⁻ z, g z * A.indicator 1 (presFlow E w s z t).pos ≤ κ * volume A := by
  obtain ⟨G, hGc, hGl, hGr⟩ := presFlow_bijective hE.toIsLipSpaceField hw s t
  have hmp := measurePreserving_presFlow hE hw s t
  set F : Phase → ℝ≥0∞ := fun z' => g (G z') * A.indicator 1 z'.pos with hF
  have hFm : Measurable F :=
    (hg.comp hGc.measurable).mul ((measurable_one.indicator hA).comp
      continuous_pos.measurable)
  have e1 : ∫⁻ z, g z * A.indicator 1 (presFlow E w s z t).pos =
      ∫⁻ z, F (presFlow E w s z t) := by
    refine lintegral_congr fun z => ?_
    simp only [hF, hGl]
  rw [e1, hmp.lintegral_comp hFm, lintegral_phase hFm]
  calc ∫⁻ y, ∫⁻ v, F (phase y v)
      = ∫⁻ y, (∫⁻ v, g (G (phase y v))) * A.indicator 1 y := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_mul_const (A.indicator 1 y) (f := fun v => g (G (phase y v)))
          ((hg.comp hGc.measurable).comp
          (WithLp.measurable_toLp 2 _ |>.comp measurable_prodMk_left))]
        rfl
    _ ≤ ∫⁻ y, κ * A.indicator 1 y := lintegral_mono fun y => by gcongr; exact hκ G hGc hGr y
    _ = κ * volume A := by rw [lintegral_const_mul _ (measurable_one.indicator hA),
          lintegral_indicator_one hA]

end Pathwise

/-! ### The expected spatial marginal -/

section Core

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Space} {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- **Core of `pres_flow_volume` after the expectation.** If the evolved density of `g` has
velocity integrals bounded pathwise by `k(w_t - w_s)` and `E k(√(2ν)(W_t - W_s)) ≤ C < ∞`, then
there is a measurable spatial density `η ≤ C` such that `∫ g(z) P_{s,t}[φ ∘ pos](z) dz = ∫ η φ`
for every measurable `φ ≥ 0`; i.e. `η` is the spatial marginal of the prescribed evolution of
`g`. -/
theorem exists_marginal_density (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) (ν : ℝ) (hE : IsC1SpaceField E DE) (s t : ℝ)
    {g : Phase → ℝ≥0∞} (hg : Measurable g) {k : Space → ℝ≥0∞} (hkm : Measurable k)
    (hk : ∀ w : ℝ → Space, Continuous w → ∀ G : Phase → Phase, Continuous G →
      (∀ z', presFlow E w s (G z') t = z') → ∀ y', ∫⁻ v', g (G (phase y' v')) ≤ k (w t - w s))
    {C : ℝ≥0∞} (hC : ∫⁻ ω, k (noisePath B ν ω t - noisePath B ν ω s) ∂P ≤ C) (hCt : C ≠ ⊤) :
    ∃ η : Space → ℝ≥0∞, Measurable η ∧ (∀ y, η y ≤ C) ∧
      ∀ φ : Space → ℝ≥0∞, Measurable φ →
        ∫⁻ z, g z * ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P = ∫⁻ y, η y * φ y := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path hBm hBc ν
  set u : Phase → Ω → Phase := fun z ω => presFlow E (gp ω) s z t with hu
  have hum : Measurable (uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => continuous_presFlow_initial (gp ω) s t)
      (fun z => (continuous_presFlow_path hE.toIsLipSpaceField s t z).measurable.comp hgp)
  have hae : ∀ z, ∀ᵐ ω ∂P, u z ω = presFlow E (noisePath B ν ω) s z t := fun z => by
    filter_upwards [hgpe] with ω hω
    simp only [hu, hω]
  set μg : Measure Phase := volume.withDensity g
  have hpm : Measurable fun p : Phase × Ω => (uncurry u p).pos :=
    continuous_pos.measurable.comp hum
  set μb : Measure Space := (μg.prod P).map fun p => (uncurry u p).pos with hμb
  -- the defining identity
  have hI : ∀ φ : Space → ℝ≥0∞, Measurable φ →
      ∫⁻ y, φ y ∂μb = ∫⁻ z, g z * ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P := by
    intro φ hφ
    rw [hμb, lintegral_map hφ hpm, lintegral_prod (fun p : Phase × Ω => φ (uncurry u p).pos) (hφ.comp hpm).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hg
        (Measurable.lintegral_prod_right' (f := fun p : Phase × Ω => φ (uncurry u p).pos)
          (hφ.comp hpm))]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae z] with ω hω
    simp only [uncurry_apply_pair, hω]
  -- the supremum bound
  have hkω : Measurable fun ω => k (gp ω t - gp ω s) :=
    hkm.comp (((continuous_eval_const t).measurable.comp hgp).sub
      ((continuous_eval_const s).measurable.comp hgp))
  have hII : ∀ A : Set Space, MeasurableSet A → μb A ≤ C * volume A := by
    intro A hA
    have hAi : Measurable (A.indicator (1 : Space → ℝ≥0∞)) := measurable_one.indicator hA
    rw [← lintegral_indicator_one hA, hμb, lintegral_map hAi hpm,
      lintegral_prod_symm (fun p : Phase × Ω => A.indicator 1 (uncurry u p).pos)
        (hAi.comp hpm).aemeasurable]
    calc ∫⁻ ω, ∫⁻ z, A.indicator 1 (uncurry u (z, ω)).pos ∂μg ∂P
        = ∫⁻ ω, (∫⁻ z, g z * A.indicator 1 (presFlow E (gp ω) s z t).pos) ∂P := by
          refine lintegral_congr fun ω => ?_
          exact lintegral_withDensity_eq_lintegral_mul _ hg
            (g := fun z => A.indicator 1 (presFlow E (gp ω) s z t).pos)
            (hAi.comp (continuous_pos.measurable.comp
              (continuous_presFlow_initial (gp ω) s t).measurable))
      _ ≤ ∫⁻ ω, k (gp ω t - gp ω s) * volume A ∂P := by
          refine lintegral_mono fun ω => ?_
          exact lintegral_indicator_presFlow_le hE (gp ω).continuous s t hg
            (fun G hGc hGr y' => hk _ (gp ω).continuous G hGc hGr y') hA
      _ = (∫⁻ ω, k (gp ω t - gp ω s) ∂P) * volume A := lintegral_mul_const _ hkω
      _ ≤ C * volume A := by
          gcongr
          refine le_of_eq_of_le (lintegral_congr_ae ?_) hC
          filter_upwards [hgpe] with ω hω
          rw [hω]
  have hle : μb ≤ C • volume := Measure.le_iff.2 fun A hA => by
    rw [Measure.smul_apply, smul_eq_mul]; exact hII A hA
  haveI : SigmaFinite (C • (volume : Measure Space)) := by
    rw [← ENNReal.coe_toNNReal hCt, ← ENNReal.smul_def]; infer_instance
  haveI : SigmaFinite μb := Measure.sigmaFinite_of_le _ hle
  have hac : μb ≪ volume := Measure.absolutelyContinuous_of_le_smul hle
  set ρ := μb.rnDeriv volume
  have hρC : ρ ≤ᵐ[volume] fun _ => C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun A hA _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    exact hII A hA
  refine ⟨fun y => min (ρ y) C, (Measure.measurable_rnDeriv _ _).min measurable_const,
    fun y => min_le_right _ _, fun φ hφ => ?_⟩
  have hη : (fun y => min (ρ y) C) =ᵐ[volume] ρ := by
    filter_upwards [hρC] with y hy
    exact min_eq_left hy
  rw [← hI φ hφ]
  calc ∫⁻ y, φ y ∂μb = ∫⁻ y, φ y ∂(volume.withDensity ρ) := by
        rw [Measure.withDensity_rnDeriv_eq _ _ hac]
    _ = ∫⁻ y, ρ y * φ y := lintegral_withDensity_eq_lintegral_mul _
        (Measure.measurable_rnDeriv _ _) hφ
    _ = ∫⁻ y, min (ρ y) C * φ y := by
        refine lintegral_congr_ae ?_
        filter_upwards [hη] with y hy
        rw [hy]

end Core

/-! ### The weight `σ` and the pathwise velocity integrals -/

section Weight

/-- The weight `σ(z) = (1 + |z|²)⁻⁸` of `prop:prescribed` (the corresponding source passage), on any normed space. -/
noncomputable def presWeight {F : Type*} [SeminormedAddCommGroup F] (z : F) : ℝ := ((1 + ‖z‖ ^ 2) ^ 8)⁻¹

theorem presWeight_nonneg {F : Type*} [SeminormedAddCommGroup F] (z : F) : 0 ≤ presWeight z := by
  unfold presWeight; positivity

theorem presWeight_le_one {F : Type*} [SeminormedAddCommGroup F] (z : F) : presWeight z ≤ 1 := by
  unfold presWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖z‖]))

theorem presWeight_anti {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] {z : F} {v : G} (h : ‖v‖ ≤ ‖z‖) :
    presWeight z ≤ presWeight v := by
  unfold presWeight
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (by nlinarith [norm_nonneg v]) 8)

theorem continuous_presWeight {F : Type*} [SeminormedAddCommGroup F] :
    Continuous (presWeight : F → ℝ) := by
  unfold presWeight
  have h : Continuous fun z : F => (1 + ‖z‖ ^ 2) ^ 8 := by fun_prop
  exact h.inv₀ fun z => by positivity

/-- `σ` is integrable on every finite-dimensional space of dimension `< 16` (here `ℝ³`, `ℝ⁶`):
bounded mass. -/
theorem integrable_presWeight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
    [μ.IsAddHaarMeasure] (hF : Module.finrank ℝ F < 16) :
    Integrable (presWeight : F → ℝ) μ := by
  have h1 := (integrable_one_add_norm (μ := μ) (r := 16) (by exact_mod_cast hF)).const_mul
    ((2 : ℝ) ^ 8)
  refine h1.mono' continuous_presWeight.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (presWeight_nonneg x)]
  unfold presWeight
  have hx := norm_nonneg x
  rw [Real.rpow_neg (by positivity), show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have hle : (1 + ‖x‖) ^ 16 ≤ 2 ^ 8 * (1 + ‖x‖ ^ 2) ^ 8 := by
    have : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖x‖)]
    calc (1 + ‖x‖) ^ 16 = ((1 + ‖x‖) ^ 2) ^ 8 := by ring
      _ ≤ (2 * (1 + ‖x‖ ^ 2)) ^ 8 := pow_le_pow_left₀ (by positivity) this 8
      _ = 2 ^ 8 * (1 + ‖x‖ ^ 2) ^ 8 := by ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ((1 + ‖x‖ ^ 2) ^ 8)⁻¹ * (1 + ‖x‖) ^ 16
      ≤ ((1 + ‖x‖ ^ 2) ^ 8)⁻¹ * (2 ^ 8 * (1 + ‖x‖ ^ 2) ^ 8) := by gcongr
    _ = 2 ^ 8 := by field_simp

theorem lintegral_presWeight_lt_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
    [μ.IsAddHaarMeasure] (hF : Module.finrank ℝ F < 16) :
    ∫⁻ x, ENNReal.ofReal (presWeight x) ∂μ < ⊤ :=
  (integrable_presWeight hF).lintegral_lt_top

theorem finrank_space : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin

theorem finrank_phase : Module.finrank ℝ Phase = 6 := by
  rw [show Module.finrank ℝ Phase = Module.finrank ℝ (Space × Space) from
    (WithLp.linearEquiv 2 ℝ (Space × Space)).finrank_eq, Module.finrank_prod, finrank_space]

/-- `|B(0, r)| = r³ |B(0, 1)|` in `ℝ³`. -/
theorem volume_closedBall_space {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : Space) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Space) 1) := by
  rw [Measure.addHaar_closedBall _ _ hr, finrank_space]

/-- The velocity-weight integral `I₀ = ∫ (1 + |v|²)⁻⁸ dv` over `ℝ³`. -/
noncomputable def velWeightMass : ℝ≥0∞ := ∫⁻ v : Space, ENNReal.ofReal (presWeight v)

theorem velWeightMass_lt_top : velWeightMass < ⊤ :=
  lintegral_presWeight_lt_top (by rw [finrank_space]; norm_num)

theorem presWeight_le_of_half {v' : Space} {z : Phase} (h : ‖v'‖ ≤ 2 * ‖z.vel‖) :
    presWeight z ≤ 4 ^ 8 * presWeight v' := by
  have h1 : presWeight z ≤ presWeight z.vel := presWeight_anti (norm_vel_le z)
  refine h1.trans ?_
  unfold presWeight
  have hv := norm_nonneg v'
  have ha : 0 < 1 + ‖z.vel‖ ^ 2 := by positivity
  have hb : 1 + ‖v'‖ ^ 2 ≤ 4 * (1 + ‖z.vel‖ ^ 2) := by nlinarith
  have h8 : (1 + ‖v'‖ ^ 2) ^ 8 ≤ 4 ^ 8 * (1 + ‖z.vel‖ ^ 2) ^ 8 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hb 8
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Weight

section PathwiseBounds

variable {E : ℝ → Space → Space} {w : ℝ → Space}

/-- **Pathwise `σ` bound** (the corresponding source passage): if `g ≤ σ`, the evolved density at a terminal point
`(y', v')` is at most `1` for `|v'| ≤ 2D` and at most `4⁸ (1 + |v'|²)⁻⁸` otherwise
(`D = |t - s| M + |w_t - w_s|` the velocity displacement), so its velocity integral is at most
`(2D)³ |B(0, 1)| + 4⁸ I₀ ≤ C (1 + D)³`. -/
theorem lintegral_vel_weight_le (hE : IsLipSpaceField E) (hw : Continuous w) {M : ℝ}
    (hM : ∀ r x, ‖E r x‖ ≤ M) (s t : ℝ) {G : Phase → Phase}
    (hGr : ∀ z', presFlow E w s (G z') t = z') {g : Phase → ℝ≥0∞}
    (hg : ∀ z, g z ≤ ENNReal.ofReal (presWeight z)) (y' : Space) :
    ∫⁻ v', g (G (phase y' v')) ≤
      ENNReal.ofReal ((2 * (|t - s| * M + ‖w t - w s‖)) ^ 3) * volume (ball (0 : Space) 1) +
        4 ^ 8 * velWeightMass := by
  set D := |t - s| * M + ‖w t - w s‖ with hD
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hD0 : 0 ≤ D := by positivity
  have hpt : ∀ v', g (G (phase y' v')) ≤ (closedBall (0 : Space) (2 * D)).indicator 1 v' +
      4 ^ 8 * ENNReal.ofReal (presWeight v') := by
    intro v'
    set z := G (phase y' v')
    have h2 := norm_presFlow_vel_sub_le hE hw hM s z t
    rw [hGr] at h2
    have e : (phase y' v').vel = v' := rfl
    rw [e] at h2
    by_cases hv : ‖v'‖ ≤ 2 * D
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hv)]
      refine (hg z).trans (le_trans ?_ le_self_add)
      rw [Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (presWeight_le_one z)
    · refine (hg z).trans (le_trans ?_ le_add_self)
      have hz : ‖v'‖ ≤ 2 * ‖z.vel‖ := by
        have := norm_sub_norm_le v' z.vel
        linarith
      rw [show (4 : ℝ≥0∞) ^ 8 = ENNReal.ofReal (4 ^ 8) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (presWeight_le_of_half hz)
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left (measurable_one.indicator measurableSet_closedBall),
    lintegral_const_mul (4 ^ 8) (f := fun v => ENNReal.ofReal (presWeight v))
      (ENNReal.measurable_ofReal.comp continuous_presWeight.measurable),
    lintegral_indicator_one measurableSet_closedBall, volume_closedBall_space (by positivity)]
  rfl

end PathwiseBounds

/-! ### The exported statements -/

section Export

universe u

/-- The moment estimate in the form consumed below. -/
theorem lintegral_ball_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Space} (hB : IsBrownian3 P B) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) {T s t : ℝ} (hst : |t - s| ≤ T) {A κ A' : ℝ} (hA : 0 ≤ A)
    (hκ : 0 ≤ κ) (hAA' : A ≤ A') (c : ℝ≥0∞) (V : ℝ≥0∞) :
    ∫⁻ ω, c * (ENNReal.ofReal ((A + κ * ‖noisePath B ν ω t - noisePath B ν ω s‖) ^ 3) * V) ∂P ≤
      c * (ENNReal.ofReal (4 * A' ^ 3 + 4 + 1728 * κ ^ 4 * T ^ 2) * V) := by
  have hm : Measurable fun ω =>
      ENNReal.ofReal ((A + κ * ‖noisePath B ν ω t - noisePath B ν ω s‖) ^ 3) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_const.mul
      ((measurable_noisePath hB.1 ν t).sub (measurable_noisePath hB.1 ν s)).norm)).pow_const 3)
  rw [lintegral_const_mul _ (hm.mul_const V), lintegral_mul_const _ hm]
  gcongr
  refine (hB.lintegral_noise_cube_le hν hst hA hκ).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

theorem abs_sub_le_of_mem {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    |t - s| ≤ T := by
  rw [abs_of_nonneg (by linarith)]; linarith

theorem mass_of_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ψ : Ω → Phase → Phase} {g : Phase → ℝ≥0∞} {η : Space → ℝ≥0∞}
    (h : ∀ φ : Space → ℝ≥0∞, Measurable φ →
      ∫⁻ z, g z * ∫⁻ ω, φ (Ψ ω z).pos ∂P = ∫⁻ y, η y * φ y) :
    ∫⁻ y, η y = ∫⁻ z, g z := by
  have := h (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at this
  exact this.symm

/-- **`pres_flow_volume`, compactly supported bounded densities** (the corresponding source passage; covers `f₀` and
`f_s⁰ + |∇_v f_s⁰|`). The constant `C` depends only on `T`, `M ≥ sup |E|`, the bound `c` and
the velocity radius `R`; it is chosen before the probability space, the Brownian motion,
`ν ∈ [0, 1]`, the `C¹` field (so it is uniform over spatial mollifications), `0 ≤ s ≤ t ≤ T`
and the density. The spatial marginal `η` of the prescribed evolution of `g` (averaged over the
noise) is measurable, has supremum `≤ C` and mass `∫ g`, and
`∫ g(z) E[φ(Y_t(z))] dz = ∫ η φ` for every measurable `φ ≥ 0`. -/
theorem pres_flow_volume_ball (T M R c : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → Space), IsBrownian3 P B → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ M) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ g : Phase → ℝ≥0∞, Measurable g → (∀ z, g z ≤ ENNReal.ofReal c) →
        (∀ z, g z ≠ 0 → ‖z.vel‖ ≤ R) →
      ∃ η : Space → ℝ≥0∞, Measurable η ∧ (∀ y, η y ≤ C) ∧ ∫⁻ y, η y = ∫⁻ z, g z ∧
        ∀ φ : Space → ℝ≥0∞, Measurable φ →
          ∫⁻ z, g z * ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P =
            ∫⁻ y, η y * φ y := by
  set R' := max R 0
  set M' := max M 0
  set V := volume (ball (0 : Space) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨ENNReal.ofReal c * (ENNReal.ofReal (4 * (R' + T * M') ^ 3 + 4 + 1728 * 1 ^ 4 * T ^ 2) *
    V), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV),
    ?_⟩
  intro Ω _ P _ B hB ν hν E DE hE hM s t hs hst htT g hg hgc hgs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hT : |t - s| ≤ T := abs_sub_le_of_mem hs hst htT
  have hR' : 0 ≤ R' := le_max_right _ _
  set k : Space → ℝ≥0∞ := fun x =>
    ENNReal.ofReal c * (ENNReal.ofReal ((R' + |t - s| * M + 1 * ‖x‖) ^ 3) * V) with hk
  have hkm : Measurable k :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp ((measurable_const.add
      (measurable_const.mul measurable_norm)).pow_const 3)).mul_const V)
  obtain ⟨η, hηm, hηC, hid⟩ := exists_marginal_density (P := P) hB.1 hB.ae_continuous ν hE s t
    hg hkm (fun w hw G _ hGr y' => by
      have h := lintegral_vel_presFlow_le (R₀ := R') hE.toIsLipSpaceField hw hM s t hGr hgc
        (fun z hz => (hgs z hz).trans (le_max_left R 0)) y'
      refine h.trans (le_of_eq ?_)
      rw [volume_closedBall_space (by positivity), hk]
      simp only [one_mul, add_assoc]
      rfl)
    (lintegral_ball_moment (A' := R' + T * M') (κ := 1) (c := ENNReal.ofReal c) (V := V)
      hB hν hT (by positivity) zero_le_one
      (by have := mul_le_mul_of_nonneg_right hT hM0
          have hM' : T * M ≤ T * M' := mul_le_mul_of_nonneg_left (le_max_left _ _)
            ((abs_nonneg _).trans hT)
          linarith))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV))
  exact ⟨η, hηm, hηC, mass_of_identity hid, hid⟩

/-- **`pres_flow_volume`, the weight `σ = (1 + |z|²)⁻⁸`** (the corresponding source passage): for every measurable
`g ≤ σ` the spatial marginal of the prescribed evolution has bounded mass (`∫ σ < ∞`) and
supremum `≤ C`, `C = C(T, M)` chosen before everything else (as in `pres_flow_volume_ball`). -/
theorem pres_flow_volume_weight (T M : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∫⁻ z : Phase, ENNReal.ofReal (presWeight z) < ⊤ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → Space), IsBrownian3 P B → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ M) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ g : Phase → ℝ≥0∞, Measurable g → (∀ z, g z ≤ ENNReal.ofReal (presWeight z)) →
      ∃ η : Space → ℝ≥0∞, Measurable η ∧ (∀ y, η y ≤ C) ∧ ∫⁻ y, η y = ∫⁻ z, g z ∧
        ∀ φ : Space → ℝ≥0∞, Measurable φ →
          ∫⁻ z, g z * ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P =
            ∫⁻ y, η y * φ y := by
  set M' := max M 0
  set V := volume (ball (0 : Space) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨1 * (ENNReal.ofReal (4 * (2 * (T * M')) ^ 3 + 4 + 1728 * 2 ^ 4 * T ^ 2) * V) +
    4 ^ 8 * velWeightMass, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.one_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV), ENNReal.mul_ne_top (by norm_num)
      velWeightMass_lt_top.ne⟩,
    lintegral_presWeight_lt_top (by rw [finrank_phase]; norm_num), ?_⟩
  intro Ω _ P _ B hB ν hν E DE hE hM s t hs hst htT g hg hgσ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hT : |t - s| ≤ T := abs_sub_le_of_mem hs hst htT
  set k : Space → ℝ≥0∞ := fun x =>
    1 * (ENNReal.ofReal ((2 * (|t - s| * M) + 2 * ‖x‖) ^ 3) * V) + 4 ^ 8 * velWeightMass
    with hk
  have hkm : Measurable k :=
    (measurable_const.mul ((ENNReal.measurable_ofReal.comp ((measurable_const.add
      (measurable_const.mul measurable_norm)).pow_const 3)).mul_const V)).add measurable_const
  have hmom := lintegral_ball_moment (c := 1) (V := V) hB hν hT
    (A := 2 * (|t - s| * M)) (A' := 2 * (T * M')) (κ := 2) (by positivity) (by norm_num)
    (by
      have := mul_le_mul_of_nonneg_right hT hM0
      have hM' : T * M ≤ T * M' := mul_le_mul_of_nonneg_left (le_max_left _ _)
        ((abs_nonneg _).trans hT)
      linarith)
  obtain ⟨η, hηm, hηC, hid⟩ := exists_marginal_density (P := P) hB.1 hB.ae_continuous ν hE s t
    hg hkm (fun w hw G _ hGr y' => by
      refine (lintegral_vel_weight_le hE.toIsLipSpaceField hw hM s t hGr hgσ y').trans
        (le_of_eq ?_)
      show _ = 1 * (ENNReal.ofReal ((2 * (|t - s| * M) + 2 * ‖w t - w s‖) ^ 3) * V) +
        4 ^ 8 * velWeightMass
      rw [one_mul]
      congr 3
      ring)
    (by
      rw [hk, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      gcongr)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.one_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV), ENNReal.mul_ne_top (by norm_num)
      velWeightMass_lt_top.ne⟩)
  exact ⟨η, hηm, hηC, mass_of_identity hid, hid⟩

/-- Bounded, compactly supported continuous phase densities fall under
`pres_flow_volume_ball`. -/
theorem exists_bound_support_of_compact {F : Phase → ℝ} (hc : Continuous F)
    (hs : HasCompactSupport F) :
    ∃ c R : ℝ, 0 ≤ R ∧ (∀ z, |F z| ≤ c) ∧ ∀ z, F z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨c, hc⟩ := hc.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  refine ⟨c, max R 0, le_max_right _ _, fun z => by simpa [Real.norm_eq_abs] using hc z,
    fun z hz => ?_⟩
  have := hR (subset_tsupport F hz)
  rw [mem_closedBall_zero_iff] at this
  exact this.trans (le_max_left _ _)

/-- **`pres_flow_volume` for `f₀`** (the corresponding source passage): the spatial marginal of the prescribed evolution of
an admissible datum `f₀` is a probability density bounded by `C = C(T, M, f₀)`, uniformly in the
Brownian motion, `ν ∈ [0, 1]`, the field with `‖E‖ ≤ M` and `0 ≤ s ≤ t ≤ T`. -/
theorem pres_flow_volume_initial {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (T M : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → Space), IsBrownian3 P B → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ M) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∃ η : Space → ℝ≥0∞, Measurable η ∧ (∀ y, η y ≤ C) ∧ ∫⁻ y, η y = 1 ∧
        ∀ φ : Space → ℝ≥0∞, Measurable φ →
          ∫⁻ z, ENNReal.ofReal (f₀ z) * ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P =
            ∫⁻ y, η y * φ y := by
  obtain ⟨c, R, -, hc, hR⟩ := exists_bound_support_of_compact hf₀.2.1.continuous hf₀.2.2.1
  obtain ⟨C, hC, h⟩ := pres_flow_volume_ball.{u} T M R c
  refine ⟨C, hC, fun P _ B hB ν hν E DE hE hM s t hs hst htT => ?_⟩
  have hint : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  obtain ⟨η, hηm, hηC, hmass, hid⟩ := h P B hB ν hν E DE hE hM s t hs hst htT
    (fun z => ENNReal.ofReal (f₀ z)) (ENNReal.measurable_ofReal.comp hf₀.2.1.continuous.measurable)
    (fun z => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc z)))
    (fun z hz => by
      have : f₀ z ≠ 0 := fun h0 => hz (by rw [h0, ENNReal.ofReal_zero])
      exact (norm_vel_le z).trans (hR z this))
  refine ⟨η, hηm, hηC, ?_, hid⟩
  rw [hmass, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf₀.1),
    hf₀.2.2.2, ENNReal.ofReal_one]

/-- The majorant `f_s⁰ + |∇_v f_s⁰|` of the corresponding source passage (the corresponding source passage). -/
noncomputable def velMajorant (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ :=
  |f s z| + ‖fderiv ℝ (fun v => f s (phase z.pos v)) z.vel‖

theorem norm_phaseDv_le : ‖Analytic.phaseDv‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [Analytic.phaseDv_apply, one_mul]
    exact (norm_phase_le 0 v).trans (by simp)

/-- Bounds and support of the majorant, uniformly in `s ∈ [0, T]`. -/
theorem velMajorant_bounds {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ c R : ℝ, 0 ≤ R ∧ ∀ s ∈ Icc 0 T,
      Continuous (velMajorant f s) ∧ (∀ z, 0 ≤ velMajorant f s z) ∧
      (∀ z, velMajorant f s z ≤ c) ∧
      ∀ z, velMajorant f s z ≠ 0 → ‖z.pos‖ ≤ R ∧ ‖z.vel‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hfs T
  have hb : Analytic.IsC1Bounded f T R₀ := ⟨hf.1, hR₀⟩
  obtain ⟨Bd, Mu, -, -, hBd, hMu⟩ := Analytic.exists_bounds hb
  -- the velocity gradient through the slice derivative
  have hderiv : ∀ s, 0 ≤ s → ∀ z : Phase,
      fderiv ℝ (fun v => f s (phase z.pos v)) z.vel =
        (Analytic.sliceDeriv f s z).comp Analytic.phaseDv := fun s hs z =>
    ((Analytic.hasFDerivAt_slice hb.contDiffOn hs (phase z.pos z.vel)).comp z.vel
      (Analytic.hasFDerivAt_phase_snd z.pos z.vel)).fderiv
  have hzero : ∀ s ∈ Icc 0 T, ∀ x v, R₀ < ‖x‖ ∨ R₀ < ‖v‖ → f s (phase x v) = 0 :=
    fun s hs x v h => by
      by_contra hne
      have := hR₀ s hs x v hne
      rcases h with h | h <;> linarith [this.1, this.2]
  refine ⟨Mu + Bd, max R₀ 0, le_max_right _ _, fun s hs => ⟨?_, fun z => by
    unfold velMajorant; positivity, fun z => ?_, fun z hz => ?_⟩⟩
  · have e : velMajorant f s = fun z => |f s z| + ‖(Analytic.sliceDeriv f s z).comp
        Analytic.phaseDv‖ := funext fun z => by rw [velMajorant, hderiv s hs.1 z]
    rw [e]
    have h1 : Continuous (f s) := Analytic.continuous_slice hb hs
    have h2 : Continuous fun z => Analytic.sliceDeriv f s z := by
      have := (Analytic.continuousOn_sliceDeriv hb.contDiffOn).comp_continuous
        (Continuous.prodMk continuous_const continuous_id) (fun z => ⟨hs.1, mem_univ _⟩)
      exact this
    exact h1.abs.add (((ContinuousLinearMap.compL ℝ Space Phase ℝ).flip
      Analytic.phaseDv).continuous.comp h2).norm
  · rw [velMajorant, hderiv s hs.1 z]
    have h2 : ‖(Analytic.sliceDeriv f s z).comp Analytic.phaseDv‖ ≤ Bd :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by have := mul_le_mul (hBd s hs z) norm_phaseDv_le (norm_nonneg _)
              ((norm_nonneg _).trans (hBd s hs z))
            simpa using this)
    linarith [hMu s hs z]
  · by_contra hcon
    have hR : R₀ < ‖z.pos‖ ∨ R₀ < ‖z.vel‖ := by
      by_contra h'
      push_neg at h'
      exact hcon ⟨h'.1.trans (le_max_left _ _), h'.2.trans (le_max_left _ _)⟩
    apply hz
    have h1 : f s z = 0 := hzero s hs z.pos z.vel hR
    have h2 : fderiv ℝ (fun v => f s (phase z.pos v)) z.vel = 0 := by
      have : (fun v => f s (phase z.pos v)) =ᶠ[𝓝 z.vel] fun _ => (0 : ℝ) := by
        rcases hR with h | h
        · exact Eventually.of_forall fun v => hzero s hs _ _ (Or.inl h)
        · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with v hv
          exact hzero s hs _ _ (Or.inr hv)
      rw [this.fderiv_eq, fderiv_const_apply]
    rw [velMajorant, h1, h2]; simp

/-- **`pres_flow_volume` for the majorant `f_s⁰ + |∇_v f_s⁰|`** (the corresponding source passage, consumed at the corresponding source passage), for the
`C¹` VP solution `f` with locally bounded support: one constant `C = C(T, M, f)` bounds, for
every `s ∈ [0, T]`, the supremum and the mass of the spatial marginal of the prescribed evolution
(from `s` to `t`) of `f_s⁰ + |∇_v f_s⁰|`. -/
theorem pres_flow_volume_majorant {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T M : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → Space), IsBrownian3 P B → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ M) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∃ η : Space → ℝ≥0∞, Measurable η ∧ (∀ y, η y ≤ C) ∧
        ∫⁻ y, η y = ∫⁻ z, ENNReal.ofReal (velMajorant f s z) ∧ ∫⁻ y, η y ≤ C ∧
        ∀ φ : Space → ℝ≥0∞, Measurable φ →
          ∫⁻ z, ENNReal.ofReal (velMajorant f s z) *
              ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P =
            ∫⁻ y, η y * φ y := by
  obtain ⟨c, R, hR, hmaj⟩ := velMajorant_bounds hf hfs T
  obtain ⟨C, hC, h⟩ := pres_flow_volume_ball.{u} T M R c
  set Cm := ENNReal.ofReal c * volume (closedBall (0 : Phase) (2 * R))
  have hCm : Cm ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  refine ⟨max C Cm, max_ne_top hC hCm, fun P _ B hB ν hν E DE hE hM s t hs hst htT => ?_⟩
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans htT⟩
  obtain ⟨hcont, h0, hc, hsupp⟩ := hmaj s hsT
  obtain ⟨η, hηm, hηC, hmass, hid⟩ := h P B hB ν hν E DE hE hM s t hs hst htT
    (fun z => ENNReal.ofReal (velMajorant f s z))
    (ENNReal.measurable_ofReal.comp hcont.measurable)
    (fun z => ENNReal.ofReal_le_ofReal (hc z))
    (fun z hz => (hsupp z fun h0' => hz (by rw [h0', ENNReal.ofReal_zero])).2)
  refine ⟨η, hηm, fun y => (hηC y).trans (le_max_left _ _), hmass, ?_, hid⟩
  rw [hmass]
  refine le_trans ?_ (le_max_right _ _)
  show _ ≤ ENNReal.ofReal c * volume (closedBall (0 : Phase) (2 * R))
  rw [← lintegral_indicator_const measurableSet_closedBall]
  refine lintegral_mono fun z => ?_
  by_cases hz : velMajorant f s z = 0
  · rw [hz, ENNReal.ofReal_zero]; exact zero_le
  · have h1 := hsupp z hz
    have hz' : z ∈ closedBall (0 : Phase) (2 * R) := by
      rw [mem_closedBall_zero_iff]
      have : ‖z‖ ≤ ‖z.pos‖ + ‖z.vel‖ := norm_phase_le z.pos z.vel
      linarith [h1.1, h1.2]
    rw [indicator_of_mem hz']
    exact ENNReal.ofReal_le_ofReal (hc z)

/-- The spatial marginal as a real density, in the form consumed by `pres_kernel_integrals`
(bounded mass and supremum). -/
theorem marginal_toReal {η : Space → ℝ≥0∞} (hηm : Measurable η) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hηC : ∀ y, η y ≤ C) (hmass : ∫⁻ y, η y < ⊤) :
    Integrable (fun y => (η y).toReal) ∧ (∀ y, 0 ≤ (η y).toReal) ∧
      ∫ y, (η y).toReal = (∫⁻ y, η y).toReal ∧ ∀ y, (η y).toReal ≤ C.toReal := by
  have hfin : ∀ y, η y ≠ ⊤ := fun y => ne_top_of_le_ne_top hC (hηC y)
  refine ⟨integrable_toReal_of_lintegral_ne_top hηm.aemeasurable hmass.ne,
    fun y => ENNReal.toReal_nonneg, integral_toReal hηm.aemeasurable
      (Eventually.of_forall fun y => (hfin y).lt_top), fun y => ENNReal.toReal_mono hC (hηC y)⟩

end Export

/-! ### The `C¹`-diffeomorphism clause -/

section Diffeo

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} {w : ℝ → Space}

/-- **The prescribed flow map is a `C¹` diffeomorphism with determinant one** (the corresponding source passage): for a
`C¹` field and a continuous noise path, `Ψ = presFlow E w s · t` has a two-sided inverse `G`
(backward integration of the random ODE, then the inverse velocity translation), and both `Ψ`
and `G` are differentiable everywhere with Jacobian determinant `1` (Liouville for the
divergence-free random ODE; the translation has derivative the identity). -/
theorem presFlow_diffeo (hE : IsC1SpaceField E DE) (hw : Continuous w) (s t : ℝ) :
    ∃ G : Phase → Phase, (∀ z, G (presFlow E w s z t) = z) ∧
      (∀ z', presFlow E w s (G z') t = z') ∧
      (∀ z, ∃ J : Phase →L[ℝ] Phase,
        HasFDerivAt (fun z => presFlow E w s z t) J z ∧ J.det = 1) ∧
      ∀ z', ∃ J : Phase →L[ℝ] Phase, HasFDerivAt G J z' ∧ J.det = 1 := by
  set hC := isC1Field_shiftField hE hw s
  set hb := isLipField_shiftField hE.toIsLipSpaceField hw s
  set c : Phase := phase 0 (w t - w s)
  refine ⟨fun z' => hb.flow t (z' - c) s, fun z => ?_, fun z' => ?_, fun z => ?_, fun z' => ?_⟩
  · simp only [c, presFlow_eq hE.toIsLipSpaceField hw, add_sub_cancel_right, hb.flow_flow_self]
  · rw [presFlow_eq hE.toIsLipSpaceField hw, hb.flow_flow, hb.flow_self, sub_add_cancel]
  · refine ⟨hC.jac s z t, ?_, hC.det_jac (trace_charDeriv DE) s z t⟩
    have e : (fun z => presFlow E w s z t) = fun z => hC.lip.flow s z t + c :=
      funext fun z => presFlow_eq hE.toIsLipSpaceField hw s z t
    rw [e]
    exact (hC.hasFDerivAt_flow s z t).add_const _
  · refine ⟨(hC.jac t (z' - c) s).comp (ContinuousLinearMap.id ℝ Phase), ?_, ?_⟩
    · exact (hC.hasFDerivAt_flow t (z' - c) s).comp z' ((hasFDerivAt_id z').sub_const c)
    · rw [ContinuousLinearMap.comp_id]; exact hC.det_jac (trace_charDeriv DE) t (z' - c) s

end Diffeo

end TerminalFieldCoulomb.Prescribed
