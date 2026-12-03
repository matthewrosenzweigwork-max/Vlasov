import Mathlib
import TerminalFieldCoulomb.Transport.TauCetiBridge
import TerminalFieldCoulomb.Transport.Quantization
import TerminalFieldCoulomb.Transport.WassersteinAPI
import TerminalFieldCoulomb.Prescribed.Characteristic
import TerminalFieldCoulomb.Frozen.IsStandardLaunch
import TerminalFieldCoulomb.Frozen.IsGlobalCollisionFreeSolution
import TerminalFieldCoulomb.Frozen.ParticlePath

/-!
# `rec_assembly_generic`, core lemmas (the corresponding source passage)

Pointwise inequalities between Wasserstein distances of empirical measures on path space.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Transport TerminalFieldCoulomb

section Pointwise

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

theorem map_empiricalMeasure {Y : Type*} [MeasurableSpace Y] {F : X → Y} (hF : Measurable F)
    (z : Fin N → X) : (empiricalMeasure z).map F = empiricalMeasure fun i => F (z i) := by
  ext s hs
  rw [Measure.map_apply hF hs, empiricalMeasure_apply _ (hF hs), empiricalMeasure_apply _ hs]
  congr 1

/-- The diagonal coupling of two finite families has squared cost the mean squared distance. -/
theorem wasserstein_two_sq_le_mean [EDist X] (hd : Measurable fun z : X × X => edist z.1 z.2)
    (a b : Fin N → X) :
    wasserstein 2 (empiricalMeasure a) (empiricalMeasure b) ^ 2 ≤
      (N : ℝ≥0∞)⁻¹ * ∑ i, edist (a i) (b i) ^ 2 := by
  set π : Measure (X × X) := empiricalMeasure fun i => (a i, b i) with hπ
  have hc : IsCoupling π (empiricalMeasure a) (empiricalMeasure b) := by
    constructor
    · show π.map Prod.fst = _
      rw [hπ, map_empiricalMeasure measurable_fst]
    · show π.map Prod.snd = _
      rw [hπ, map_empiricalMeasure measurable_snd]
  calc wasserstein 2 (empiricalMeasure a) (empiricalMeasure b) ^ 2
      ≤ eLpNorm (fun z : X × X => edist z.1 z.2) 2 π ^ 2 := by
        gcongr
        exact wasserstein_le_eLpNorm hc
    _ = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := eLpNorm_two_sq hd π
    _ = _ := by
        rw [hπ, empiricalMeasure, lintegral_smul_measure, lintegral_finsetSum_measure]
        simp only [smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_dirac' _ (hd.pow_const 2)]

end Pointwise


section Path

variable {T : ℝ} {N : ℕ}

theorem sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have : ((a + b) ^ 2 : ℝ≥0) ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    have h : ((a : ℝ) + b) ^ 2 ≤ 2 * (a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℝ) - b)]
    exact_mod_cast h
  exact_mod_cast this

/-- **Pointwise comparison** (the corresponding source passage): for a measurable `L`-Lipschitz `Φ'` and finite families,
`W₂²(emp ζ, Φ'_# ν) ≤ 2 · mean ‖ζᵢ − Φ'(zᵢ)‖² + 2 L² W₂²(emp z, ν)`. -/
theorem wasserstein_sq_le_two_add (hN : 0 < N) {L : ℝ≥0} (hL0 : L ≠ 0) {Φ' : Phase → PathSpace T}
    (hm : Measurable Φ') (hL : LipschitzWith L Φ') (ν : Measure Phase)
    (ζ : Fin N → PathSpace T) (z : Fin N → Phase) :
    wasserstein 2 (empiricalMeasure ζ) (ν.map Φ') ^ 2 ≤
      2 * ((N : ℝ≥0∞)⁻¹ * ∑ i, edist (ζ i) (Φ' (z i)) ^ 2) +
        2 * (L : ℝ≥0∞) ^ 2 * wasserstein 2 (empiricalMeasure z) ν ^ 2 := by
  have := isProbabilityMeasure_empiricalMeasure hN fun i => Φ' (z i)
  have htri := wasserstein_triangle (p := 2) (by norm_num) (empiricalMeasure ζ)
    (empiricalMeasure fun i => Φ' (z i)) (ν.map Φ')
  have h1 := wasserstein_two_sq_le_mean (measurable_edist : Measurable fun w : PathSpace T × PathSpace T => edist w.1 w.2) ζ (fun i => Φ' (z i))
  have h2 : wasserstein 2 (empiricalMeasure fun i => Φ' (z i)) (ν.map Φ') ≤
      L * wasserstein 2 (empiricalMeasure z) ν := by
    rw [← map_empiricalMeasure hm]
    exact wasserstein_map_le hL0 hm hL 2 _ _
  calc wasserstein 2 (empiricalMeasure ζ) (ν.map Φ') ^ 2
      ≤ (wasserstein 2 (empiricalMeasure ζ) (empiricalMeasure fun i => Φ' (z i)) +
          wasserstein 2 (empiricalMeasure fun i => Φ' (z i)) (ν.map Φ')) ^ 2 := by gcongr
    _ ≤ 2 * wasserstein 2 (empiricalMeasure ζ) (empiricalMeasure fun i => Φ' (z i)) ^ 2 +
          2 * wasserstein 2 (empiricalMeasure fun i => Φ' (z i)) (ν.map Φ') ^ 2 := sq_add_le _ _
    _ ≤ _ := by
        rw [mul_assoc 2 ((L : ℝ≥0∞) ^ 2)]
        refine add_le_add (mul_le_mul_right ?_ 2) (mul_le_mul_right ?_ 2)
        · exact h1
        · calc wasserstein 2 (empiricalMeasure fun i => Φ' (z i)) (ν.map Φ') ^ 2
              ≤ ((L : ℝ≥0∞) * wasserstein 2 (empiricalMeasure z) ν) ^ 2 := by gcongr
            _ = (L : ℝ≥0∞) ^ 2 * wasserstein 2 (empiricalMeasure z) ν ^ 2 := by rw [mul_pow]

/-- **Time evaluation** (the corresponding source passage, `eq:benchmark`): `W₁(emp ζ(t), μ_t) ≤ W₂(emp ζ, ν')` whenever
the time-`t` marginal of `ν'` is `μ_t`. -/
theorem wasserstein_one_eval_le (hN : 0 < N) (ζ : Fin N → PathSpace T) (t : Icc (0 : ℝ) T)
    (ν' : Measure (PathSpace T)) (μt : Measure Phase) (h : ν'.map (evalAt T t) = μt) :
    wasserstein 1 (empiricalMeasure fun i => ζ i t) μt ≤ wasserstein 2 (empiricalMeasure ζ) ν' := by
  have e : (empiricalMeasure fun i => ζ i t) = (empiricalMeasure ζ).map (evalAt T t) :=
    (map_empiricalMeasure (measurable_evalAt T t) ζ).symm
  have hp := isProbabilityMeasure_empiricalMeasure hN ζ
  rw [← h, e]
  have : IsProbabilityMeasure ((empiricalMeasure ζ).map (evalAt T t)) :=
    ⟨by rw [Measure.map_apply (measurable_evalAt T t) MeasurableSet.univ]; simp⟩
  exact (wasserstein_one_le_two _ _).trans (wasserstein_map_evalAt_le T t 2 _ _)

end Path

section Jensen

theorem lintegral_le_rpow_lintegral_sq_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂P ≤ (∫⁻ ω, g ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 2) (q := 2)
    (Real.HolderConjugate.two_two) (f := fun _ => (1 : ℝ≥0∞)) (g := g) aemeasurable_const
    hg.aemeasurable
  simpa using h

/-- Jensen for the lower Lebesgue integral. -/
theorem lintegral_le_rpow_lintegral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂P ≤ (∫⁻ ω, f ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  rw [lintegral]
  refine iSup₂_le fun g hg => ?_
  rw [← SimpleFunc.lintegral_eq_lintegral]
  refine (lintegral_le_rpow_lintegral_sq_meas g.measurable).trans ?_
  gcongr with ω
  exact hg ω

end Jensen

section Core

/-- **Core assembly** (the corresponding source passage): from `E D_N^* ≤ C₁/R` and `N^{-1/5} ≤ 1/R` to the path-law bound
(`eq:pathclaim` with rate) and the time-marginal bound (`eq:benchmark` with rate).  `ζ` are the
path-valued particles, `Z` the i.i.d. initial points, `Φ'` the characteristic map.  Only `D_N^*`
needs (a.e.) measurability: the measurability of `ω ↦ W₂²(μ̂_N(ω), Φ'_# f₀)` is not used
(advisory A1), all integrals are `lintegral`s as in the frozen `thm_simple`. -/
theorem assembly_core {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (T : ℝ) (Φ' : Phase → PathSpace T) (L : ℝ≥0), L ≠ 0 →
      Measurable Φ' → LipschitzWith L Φ' →
      ∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Fin N → Ω → Phase) (ζ : Fin N → Ω → PathSpace T),
        (∀ i, HasLaw (Z i) (densityLaw f₀) P) → iIndepFun Z P → (∀ i, AEMeasurable (ζ i) P) →
        ∀ C₁ R : ℝ, 0 ≤ C₁ → 0 < R → (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / R →
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i, edist (ζ i ω) (Φ' (Z i ω)) ^ 2 ∂P ≤ ENNReal.ofReal (C₁ / R) →
        ∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => ζ i ω) ((densityLaw f₀).map Φ') ^ 2 ∂P ≤
            ENNReal.ofReal ((2 * C₁ + 2 * (L : ℝ) ^ 2 * Cq) / R) ∧
        ∀ μt : Icc (0 : ℝ) T → Measure Phase,
          (∀ t, ((densityLaw f₀).map Φ').map (evalAt T t) = μt t) →
          ∫⁻ ω, ⨆ t : Icc (0 : ℝ) T, wasserstein 1 (empiricalMeasure fun i => ζ i ω t) (μt t) ∂P ≤
            ENNReal.ofReal (Real.sqrt ((2 * C₁ + 2 * (L : ℝ) ^ 2 * Cq) / R)) := by
  obtain ⟨C, hC⟩ := quantization hf₀
  refine ⟨max C 0, le_max_right _ _, fun T Φ' L hL0 hm hL N hN Ω _ P _ Z ζ hlaw hind hζ C₁ R hC₁ hR
    hNR hD => ?_⟩
  have hN0 : 0 < N := hN
  have hq := hC N hN Ω P Z hlaw hind
  have hqq : ∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => Z i ω) (densityLaw f₀) ^ 2 ∂P ≤
      ENNReal.ofReal (max C 0 / R) := by
    refine hq.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ max C 0 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
          gcongr; exact le_max_left _ _
      _ ≤ max C 0 * (1 / R) := by gcongr
      _ = max C 0 / R := by ring
  set D : Ω → ℝ≥0∞ := fun ω => (N : ℝ≥0∞)⁻¹ * ∑ i, edist (ζ i ω) (Φ' (Z i ω)) ^ 2 with hDdef
  have hDm : AEMeasurable D P := by
    have hs : AEMeasurable (fun ω => ∑ i, edist (ζ i ω) (Φ' (Z i ω)) ^ 2) P :=
      Finset.aemeasurable_fun_sum _ fun i _ =>
        (measurable_edist.comp_aemeasurable ((hζ i).prodMk
          (hm.comp_aemeasurable (hlaw i).aemeasurable))).pow_const 2
    exact hs.const_mul _
  have hpt : ∀ ω, wasserstein 2 (empiricalMeasure fun i => ζ i ω) ((densityLaw f₀).map Φ') ^ 2 ≤
      2 * D ω + 2 * (L : ℝ≥0∞) ^ 2 *
        wasserstein 2 (empiricalMeasure fun i => Z i ω) (densityLaw f₀) ^ 2 := fun ω =>
    wasserstein_sq_le_two_add hN0 hL0 hm hL _ _ _
  have hpath : ∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => ζ i ω)
      ((densityLaw f₀).map Φ') ^ 2 ∂P ≤ ENNReal.ofReal ((2 * C₁ + 2 * (L : ℝ) ^ 2 * max C 0) / R) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left' (hDm.const_mul 2), lintegral_const_mul' (2 : ℝ≥0∞) D (by simp),
      lintegral_const_mul' (2 * (L : ℝ≥0∞) ^ 2)
        (fun ω => wasserstein 2 (empiricalMeasure fun i => Z i ω) (densityLaw f₀) ^ 2)
        (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.coe_ne_top))]
    have e1 : (2 : ℝ≥0∞) * ∫⁻ ω, D ω ∂P ≤ ENNReal.ofReal (2 * (C₁ / R)) := by
      calc (2 : ℝ≥0∞) * ∫⁻ ω, D ω ∂P ≤ 2 * ENNReal.ofReal (C₁ / R) := mul_le_mul_right hD 2
        _ = ENNReal.ofReal (2 * (C₁ / R)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp
    have e2 : 2 * (L : ℝ≥0∞) ^ 2 * ∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => Z i ω)
        (densityLaw f₀) ^ 2 ∂P ≤ ENNReal.ofReal (2 * (L : ℝ) ^ 2 * (max C 0 / R)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      have : (2 : ℝ≥0∞) * (L : ℝ≥0∞) ^ 2 = ENNReal.ofReal 2 * ENNReal.ofReal ((L : ℝ) ^ 2) := by
        rw [ENNReal.ofReal_pow (by positivity)]; simp
      rw [this]
      gcongr
    refine (add_le_add e1 e2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  refine ⟨hpath, fun μt hmarg => ?_⟩
  have hbench : ∀ ω, (⨆ t : Icc (0 : ℝ) T, wasserstein 1 (empiricalMeasure fun i => ζ i ω t) (μt t)) ≤
      wasserstein 2 (empiricalMeasure fun i => ζ i ω) ((densityLaw f₀).map Φ') :=
    fun ω => iSup_le fun t => wasserstein_one_eval_le hN0 (fun i => ζ i ω) t _ _ (hmarg t)
  calc ∫⁻ ω, ⨆ t : Icc (0 : ℝ) T, wasserstein 1 (empiricalMeasure fun i => ζ i ω t) (μt t) ∂P
      ≤ ∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => ζ i ω) ((densityLaw f₀).map Φ') ∂P :=
        lintegral_mono hbench
    _ ≤ (∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => ζ i ω) ((densityLaw f₀).map Φ') ^ 2 ∂P) ^
          (1 / 2 : ℝ) := lintegral_le_rpow_lintegral_sq _
    _ ≤ (ENNReal.ofReal ((2 * C₁ + 2 * (L : ℝ) ^ 2 * max C 0) / R)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal (Real.sqrt ((2 * C₁ + 2 * (L : ℝ) ^ 2 * max C 0) / R)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]

end Core

section Frozen

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {f₀ : Phase → ℝ}
  {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

/-- The frozen launch filtration lies in the ambient `σ`-algebra. -/
theorem launchFiltration_le_ambient (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (t : ℝ≥0) :
    launchFiltration P X₀ V₀ W t ≤ ‹MeasurableSpace Ω› := by
  refine sup_le (sup_le hL.1.comap_le (iSup₂_le fun s _ => ?_)) ?_
  · have : Measurable fun ω i => W i s ω := measurable_pi_iff.2 fun i => hL.2.1 i s
    exact this.comap_le
  · exact MeasurableSpace.generateFrom_le fun s hs => hs.1

/-- Each tagged path `ω ↦ particlePath T X V h ω i` of a frozen solution is measurable for the
Borel `σ`-algebra of path space. -/
theorem measurable_particlePath (hL : IsStandardLaunch P N f₀ X₀ V₀ W) {ν : ℝ}
    {X V : ℝ≥0 → Ω → Fin N → Space} (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V)
    (T : ℝ) (i : Fin N) : Measurable fun ω => particlePath T X V hS.2.1 ω i := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  have h1 : Measurable fun ω => (X (s : ℝ).toNNReal ω, V (s : ℝ).toNNReal ω) :=
    (hS.1 (s : ℝ).toNNReal).mono (launchFiltration_le_ambient hL _) le_rfl
  have h2 : Measurable fun ω => phase (X (s : ℝ).toNNReal ω i) (V (s : ℝ).toNNReal ω i) :=
    (WithLp.measurable_toLp 2 (Space × Space)).comp
      (((measurable_pi_apply i).comp (measurable_fst.comp h1)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp h1)))
  exact h2

/-- **`rec_assembly_generic`** (manuscript the corresponding source passage; supporting estimate `rec_assembly_generic`).
Given `E D_N^* ≤ C₁/R` and `N^{-1/5} ≤ R^{-1}`, with
`D_N^* = N⁻¹ ∑ᵢ sup_s |Z_i^N(s) − Φ⁰(Z_i^N(0))(s)|²` (here: the squared sup-distance in path space
between the particle path and `characteristicPath` of the launch point, in the exact form of the
tagged error of the frozen `thm_simple`), the following hold, on every standard launch and every
frozen solution:
* `eq:pathclaim` with rate: `E W₂²(N⁻¹∑δ_{Z_i^N(·)}, Φ⁰_# f₀) ≤ (2 C₁ + K)/R`;
* `eq:benchmark` with rate: `E sup_{t ≤ T} W₁(μ_N(t), f_t) ≤ √((2 C₁ + K)/R)` (frozen form);
* the tagged error `E sup_s |Z_1^N(s) − Φ⁰(Z_1^N(0))(s)|² ≤ C₁/R`, provided the tagged errors
  of all particles have the same expectation (exchangeability, delivered by `rec_space_extension`).
The constant `K ≥ 0` depends only on `f₀, T, f` (through `quantization` and `rec_char_lipschitz`).
All integrals are `lintegral`s: no measurability of `ω ↦ W₂²(μ̂_N(ω), ·)` is needed (advisory A1). -/
theorem rec_assembly_generic {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {T : ℝ} (hT : 0 < T)
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
      (X V : ℝ≥0 → Ω → Fin N → Space) (ν : ℝ), IsStandardLaunch P N f₀ X₀ V₀ W →
      ∀ hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V,
      ∀ C₁ R : ℝ, 0 ≤ C₁ → 0 < R → (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / R →
      ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
          (characteristicPath T f Φ hΦ (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P ≤
        ENNReal.ofReal (C₁ / R) →
      (∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => particlePath T X V hS.2.1 ω i)
          ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P ≤
        ENNReal.ofReal ((2 * C₁ + K) / R)) ∧
      (∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
          wasserstein 1 (empiricalMeasure fun i => phase (X t.toNNReal ω i) (V t.toNNReal ω i))
            (densityLaw (f t)) ∂P ≤ ENNReal.ofReal (Real.sqrt ((2 * C₁ + K) / R))) ∧
      ∀ hN : 0 < N,
        (∀ i : Fin N, ∫⁻ ω, edist (particlePath T X V hS.2.1 ω i)
            (characteristicPath T f Φ hΦ (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P =
          ∫⁻ ω, edist (particlePath T X V hS.2.1 ω ⟨0, hN⟩)
            (characteristicPath T f Φ hΦ (phase (X₀ ω ⟨0, hN⟩) (V₀ ω ⟨0, hN⟩))) ^ 2 ∂P) →
        ∫⁻ ω, edist (particlePath T X V hS.2.1 ω ⟨0, hN⟩)
            (characteristicPath T f Φ hΦ (phase (X₀ ω ⟨0, hN⟩) (V₀ ω ⟨0, hN⟩))) ^ 2 ∂P ≤
          ENNReal.ofReal (C₁ / R) := by
  obtain ⟨Cq, hCq0, hcore⟩ := assembly_core hf₀
  obtain ⟨L, hLip⟩ := Prescribed.rec_char_lipschitz hT.le hf hfs hΦ
  have hLip' : LipschitzWith (max L 1) (characteristicPath T f Φ hΦ) :=
    hLip.weaken (le_max_left _ _)
  have hL0 : max L 1 ≠ 0 := by positivity
  have hmeas : Measurable (characteristicPath T f Φ hΦ) :=
    (Prescribed.continuous_characteristicPath hT.le hf hfs hΦ).measurable
  refine ⟨2 * ((max L 1 : ℝ≥0) : ℝ) ^ 2 * Cq, by positivity, fun N hN Ω _ P _ X₀ V₀ W X V ν hL hS
    C₁ R hC₁ hR hNR hD => ?_⟩
  have hZm : ∀ i, Measurable fun ω => phase (X₀ ω i) (V₀ ω i) := fun i =>
    (WithLp.measurable_toLp 2 (Space × Space)).comp
      (((measurable_pi_apply i).comp (measurable_fst.comp hL.1)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp hL.1)))
  have hζ := measurable_particlePath hL hS T
  obtain ⟨h1, h2⟩ := hcore T _ (max L 1) hL0 hmeas hLip' N hN Ω P
    (fun i ω => phase (X₀ ω i) (V₀ ω i)) (fun i ω => particlePath T X V hS.2.1 ω i)
    hL.2.2.2.2.1 hL.2.2.2.2.2.1 (fun i => (hζ i).aemeasurable) C₁ R hC₁ hR hNR hD
  have h2' := h2 (fun t => densityLaw (f t)) fun t =>
    Prescribed.rec_marginal_identity_path hT.le hf hfs hΦ t
  refine ⟨h1, ?_, fun hN0 hex => ?_⟩
  · refine le_trans (le_of_eq ?_) h2'
    refine lintegral_congr fun ω => ?_
    rw [iSup_subtype']
    rfl
  · have hmeasI : ∀ i, Measurable fun ω => edist (particlePath T X V hS.2.1 ω i)
        (characteristicPath T f Φ hΦ (phase (X₀ ω i) (V₀ ω i))) ^ 2 := fun i =>
      (measurable_edist.comp ((hζ i).prodMk (hmeas.comp (hZm i)))).pow_const 2
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast hN0.ne')),
      lintegral_finsetSum _ fun i _ => hmeasI i] at hD
    simp only [hex] at hD
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hN0.ne') (ENNReal.natCast_ne_top N), one_mul] at hD
    exact hD

end Frozen

end TerminalFieldCoulomb.Recovery