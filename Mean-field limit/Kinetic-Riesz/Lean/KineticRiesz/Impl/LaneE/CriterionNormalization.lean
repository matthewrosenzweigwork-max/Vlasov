module

public import KineticRiesz.Impl.LaneE.CriterionNormalizationTV
public import KineticRiesz.Impl.LaneE.CriterionNormalizationChar
public import KineticRiesz.Impl.LaneE.CriterionTV
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.lawAt
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Frozen.Shared.SurvivesOn
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn
public import KineticRiesz.Impl.LaneE.CriterionSurv
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# prop:criterion #normalization: N7 (l.1075-1102)

The C1, C2 and contiguity part of C3 for the normalization `1/N`, from the same conclusions for
eq:newton (`1/(N-1)`) for every initial law contiguous to `f₀^{⊗N}`, applied to
`Q'_N = (D_{1/b_N})_# Q_N`. The `1/N` path is `D_b z̃(b t)` (N5); contiguity of `Q'` and of the
time-`t` laws transfers through the TV bounds of N4; C2 adds the characteristic comparison N6
(Markov + dominated convergence under `f₀^{⊗N}`, then contiguity).

Uniqueness of collision-free solutions (to identify `particlePath`) is E's staged
`particlePath_eq_of_isCFSolution` (CriterionSurv, any `c`, any horizon). Newton-side measurability is
the fourth `hN1` conjunct (interface v2).
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

/-- `D_c` on configurations. -/
@[expose] noncomputable def cfgScale {N : ℕ} (c : ℝ) (Z : Config d N) : Config d N :=
  fun i => velScale c (Z i)

theorem measurable_cfgScale {N : ℕ} (c : ℝ) : Measurable (cfgScale (d := d) (N := N) c) :=
  measurable_pi_iff.2 fun i => (measurable_velScale c).comp (measurable_pi_apply i)

theorem cfgScale_cfgScale_inv {N : ℕ} {c : ℝ} (hc : c ≠ 0) (Z : Config d N) :
    cfgScale c (cfgScale c⁻¹ Z) = Z := by
  funext i; exact velScale_velScale_inv hc (Z i)

theorem prodLaw_map_cfgScale {g : Phase d → ℝ} {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (prodLaw g N).map (cfgScale a) = prodLaw (scaleDens a g) N := by
  haveI : SigmaFinite ((densMeas g).map (velScale a)) := by
    rw [map_velScale_densMeas ha]; unfold densMeas; infer_instance
  unfold prodLaw
  rw [show (cfgScale a : Config d N → Config d N) = fun x i => velScale a (x i) from rfl,
    Measure.pi_map_pi (fun _ => (measurable_velScale a).aemeasurable)]
  simp_rw [map_velScale_densMeas ha]

/-- The `1/N` solution from a solution of eq:newton on `[0,T] ⊇ [0, bT]` (N5 and restriction). -/
theorem isCFSolution_of_newton (K : Pos d → Pos d) {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 ≤ T)
    {Z : Config d N} {z : ℝ → Config d N}
    (h : IsCFSolution (pairField (((N : ℝ) - 1)⁻¹) K) T (cfgScale (normB N)⁻¹ Z) z) :
    IsCFSolution (pairField ((N : ℝ)⁻¹) K) T Z (fun t => cfgScale (normB N) (z (normB N * t))) := by
  have hb := normB_pos hN
  rw [isCFSolution_normB_iff K hN T]
  have hres := isCFSolution_mono (mul_le_of_le_one_left hT (normB_le_one N)) h
  have e : (fun u i => velScale (normB N)⁻¹
      ((fun t => cfgScale (normB N) (z (normB N * t))) (u / normB N) i)) = z := by
    funext u i
    simp only [cfgScale]
    rw [mul_div_cancel₀ _ hb.ne', velScale_inv_velScale hb.ne']
  rw [e]
  exact hres

theorem survivesOn_of_newton (K : Pos d → Pos d) {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 ≤ T)
    {Z : Config d N} (h : SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T (cfgScale (normB N)⁻¹ Z)) :
    SurvivesOn (pairField ((N : ℝ)⁻¹) K) T Z :=
  let ⟨z, hz⟩ := h; ⟨_, isCFSolution_of_newton K hN hT hz⟩

theorem normB_nonneg (N : ℕ) : 0 ≤ normB N := Real.sqrt_nonneg _

theorem normB_mul_mem {N : ℕ} {T : ℝ} (t : Icc (0 : ℝ) T) : normB N * t ∈ Icc (0 : ℝ) T :=
  ⟨mul_nonneg (normB_nonneg N) t.2.1,
    (mul_le_of_le_one_left t.2.1 (normB_le_one N)).trans t.2.2⟩

/-- The `1/N` particle path is `D_b z̃(b t)`, `z̃` the eq:newton path from `D_{1/b} Z`. -/
theorem particlePath_normB (K : Pos d → Pos d) {s CK : ℝ} (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hs0 : 0 ≤ s) {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 ≤ T)
    {Z : Config d N}
    (hS : SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T (cfgScale (normB N)⁻¹ Z))
    (t : Icc (0 : ℝ) T) :
    particlePath (pairField ((N : ℝ)⁻¹) K) T Z t =
      cfgScale (normB N) (particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T
        (cfgScale (normB N)⁻¹ Z) ⟨normB N * t, normB_mul_mem t⟩) := by
  obtain ⟨z, hz⟩ := hS
  rw [particlePath_eq_of_isCFSolution _ hKreg hK hs0 (isCFSolution_of_newton K hN hT hz) t,
    particlePath_eq_of_isCFSolution _ hKreg hK hs0 hz]

theorem edist_velScale_le {c : ℝ} (hc : |c| ≤ 1) (p q : Phase d) :
    edist (velScale c p) (velScale c q) ≤ edist p q := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (norm_velScale_sub_le hc p q)

/-- The N6 defect `sup_{t ≤ T} |D_b Φ_{bt}(D_{1/b} z) - Φ_t(z)|`. -/
@[expose] noncomputable def charDefect (Φ : ℝ → Phase d → Phase d) (T b : ℝ) (z : Phase d) : ℝ≥0∞ :=
  ⨆ t : Icc (0 : ℝ) T, edist (velScale b (Φ (b * t) (velScale b⁻¹ z))) (Φ t z)

theorem measurable_charDefect {Φ : ℝ → Phase d → Phase d} {T b : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) T, Continuous (Φ t)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Measurable (charDefect Φ T b) := by
  unfold charDefect
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_iSup fun t => ?_)
  have hbt : b * (t : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨mul_nonneg hb0 t.2.1, (mul_le_of_le_one_left t.2.1 hb1).trans t.2.2⟩
  exact (((continuous_velScale b).comp ((hc _ hbt).comp (continuous_velScale b⁻¹))).edist
    (hc _ t.2)).lowerSemicontinuous

/-- The averaged path error `N⁻¹ ∑_i sup_t |Z_i(t) - Φ_t(Z_i)|`. -/
@[expose] noncomputable def normPathErr {N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Φ : ℝ → Phase d → Phase d) (Z : Config d N) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ⨆ t : Icc (0 : ℝ) T, edist (particlePath F T Z t i) (Φ t (Z i))

/-- On survival of eq:newton from `D_{1/b} Z`: the `1/N` path error is at most the newton path
error plus the averaged characteristic defect. -/
theorem normPathErr_normB_le (K : Pos d → Pos d) {s CK : ℝ} (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hs0 : 0 ≤ s) {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 ≤ T)
    (Φ : ℝ → Phase d → Phase d) {Z : Config d N}
    (hS : SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T (cfgScale (normB N)⁻¹ Z)) :
    normPathErr (pairField ((N : ℝ)⁻¹) K) T Φ Z ≤
      normPathErr (pairField (((N : ℝ) - 1)⁻¹) K) T Φ (cfgScale (normB N)⁻¹ Z) +
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, charDefect Φ T (normB N) (Z i) := by
  unfold normPathErr
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => iSup_le fun t => ?_) bot_le
  rw [particlePath_normB K hKreg hK hs0 hN hT hS t]
  have hb := normB_pos hN
  have hb1 : |normB N| ≤ 1 := by rw [abs_of_pos hb]; exact normB_le_one N
  set P := particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T (cfgScale (normB N)⁻¹ Z) with hP
  calc edist (cfgScale (normB N) (P ⟨normB N * t, normB_mul_mem t⟩) i) (Φ t (Z i))
      ≤ edist (velScale (normB N) (P ⟨normB N * t, normB_mul_mem t⟩ i))
          (velScale (normB N) (Φ (normB N * t) (cfgScale (normB N)⁻¹ Z i))) +
        edist (velScale (normB N) (Φ (normB N * t) (velScale (normB N)⁻¹ (Z i)))) (Φ t (Z i)) :=
        edist_triangle _ _ _
    _ ≤ (⨆ u : Icc (0 : ℝ) T, edist (P u i) (Φ u (cfgScale (normB N)⁻¹ Z i))) +
        charDefect Φ T (normB N) (Z i) := by
        refine add_le_add ((edist_velScale_le hb1 _ _).trans ?_) ?_
        · exact le_iSup (fun u : Icc (0 : ℝ) T => edist (P u i) (Φ u (cfgScale (normB N)⁻¹ Z i)))
            ⟨normB N * t, normB_mul_mem t⟩
        · exact le_iSup (fun u : Icc (0 : ℝ) T =>
            edist (velScale (normB N) (Φ (normB N * u) (velScale (normB N)⁻¹ (Z i)))) (Φ u (Z i))) t

theorem tendsto_normB : Tendsto (fun N : ℕ => normB N) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
      (Eventually.of_forall normB_le_one)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have := (normB_bounds hN).2.2
    linarith
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [mem_Iio, normB, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
    linarith

/-- `∫ C (1 + |v|) f₀ < ∞` from `f₀ ≤ C w` and `∫ (1 + |v|²) w < ∞`. -/
theorem lintegral_moment_ne_top {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (C : ℝ) :
    ∫⁻ z, ENNReal.ofReal (C * (1 + ‖z.2‖)) ∂(densMeas f₀) ≠ ⊤ := by
  obtain ⟨hpd, hC1, -, a₀, Ca, -, ha01, -, hle, -, -⟩ := hf₀
  have hfm : Measurable (fun z => ENNReal.ofReal (f₀ z)) :=
    ENNReal.measurable_ofReal.comp (hC1.continuous.measurable)
  have hgm : Measurable (fun z : Phase d => ENNReal.ofReal (C * (1 + ‖z.2‖))) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  rw [densMeas, lintegral_withDensity_eq_lintegral_mul _ hfm hgm]
  have hint := hw.2.2.2.const_mul (max C 0 * |Ca| * 2)
  refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hpd.1 z)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw0 := (hw.1 z).le
  have hfw : f₀ z ≤ |Ca| * w z := by
    rcases (hpd.1 z).eq_or_lt with h | h
    · rw [← h]; positivity
    · have ha := ha01 z
      have ha2 : a₀ z ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
      calc f₀ z ≤ Ca * w z * a₀ z ^ 2 := hle z h
        _ ≤ |Ca| * w z * a₀ z ^ 2 := by gcongr; exact le_abs_self _
        _ ≤ |Ca| * w z * 1 := by gcongr
        _ = |Ca| * w z := mul_one _
  have hv : 1 + ‖z.2‖ ≤ 2 * (1 + ‖z.2‖ ^ 2) := by nlinarith [sq_nonneg (‖z.2‖ - 1)]
  have hC : C * (1 + ‖z.2‖) ≤ max C 0 * (2 * (1 + ‖z.2‖ ^ 2)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hv (le_max_right _ _))
  calc f₀ z * (C * (1 + ‖z.2‖)) ≤ f₀ z * (max C 0 * (2 * (1 + ‖z.2‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hC (hpd.1 z)
    _ ≤ (|Ca| * w z) * (max C 0 * (2 * (1 + ‖z.2‖ ^ 2))) :=
        mul_le_mul_of_nonneg_right hfw (by positivity)
    _ = max C 0 * |Ca| * 2 * ((1 + ‖z.2‖ ^ 2) * w z) := by ring

theorem lintegral_avg_prodLaw {g : Phase d → ℝ≥0∞} (hg : Measurable g) {f₀ : Phase d → ℝ}
    (hpd : IsProbDensity f₀) {N : ℕ} (hN : N ≠ 0) :
    ∫⁻ Z, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, g (Z i) ∂(prodLaw f₀ N) = ∫⁻ z, g z ∂(densMeas f₀) := by
  have := hell_densMeas_isProb hpd
  have hgi : ∀ i : Fin N, Measurable fun Z : Config d N => g (Z i) := fun i =>
    hg.comp (measurable_pi_apply i)
  have hm : Measurable fun Z : Config d N => ∑ i : Fin N, g (Z i) :=
    Finset.measurable_sum _ fun i _ => hgi i
  rw [lintegral_const_mul _ hm, lintegral_finset_sum _ (fun i _ => hgi i)]
  have h : ∀ i : Fin N, ∫⁻ Z, g (Z i) ∂(prodLaw f₀ N) = ∫⁻ z, g z ∂(densMeas f₀) := fun i => by
    unfold prodLaw
    exact (measurePreserving_eval (fun _ : Fin N => densMeas f₀) i).lintegral_comp hg
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N), one_mul]

/-- `(D_{1/b_N})_# Q_N` is contiguous to `f₀^{⊗N}` (N1 tensorized, N4 part 1). -/
theorem contiguousTo_map_cfgScale {g : Phase d → ℝ} {Q : (N : ℕ) → Measure (Config d N)}
    (hQ : ContiguousTo Q (prodLaw g))
    (hTV : Tendsto (fun N => etvDist (prodLaw (scaleDens (normB N)⁻¹ g) N) (prodLaw g N)) atTop
      (𝓝 0)) :
    ContiguousTo (fun N => (Q N).map (cfgScale (normB N)⁻¹)) (prodLaw g) := by
  intro A hA hP
  have hB : ∀ N, MeasurableSet (cfgScale (d := d) (N := N) (normB N)⁻¹ ⁻¹' A N) :=
    fun N => measurable_cfgScale _ (hA N)
  have hPB : Tendsto (fun N => prodLaw g N (cfgScale (normB N)⁻¹ ⁻¹' A N)) atTop (𝓝 0) := by
    have hsum := hP.add hTV
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [← Measure.map_apply (measurable_cfgScale _) (hA N),
      prodLaw_map_cfgScale (inv_pos.2 (normB_pos hN))]
    exact measure_le_add_etvDist (hA N)
  exact (hQ _ hB hPB).congr fun N => (Measure.map_apply (measurable_cfgScale _) (hA N)).symm

/-- N7 (l.1075-1102), C1, C2 and the contiguity part of C3 for the normalization `1/N`. -/
theorem criterion_normalization (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hN1 : ∀ Q' : (N : ℕ) → Measure (Config d N), (∀ N, IsProbabilityMeasure (Q' N)) →
      ContiguousTo Q' (prodLaw f₀) →
      Tendsto (fun N => Q' N {Z | ¬ SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T Z}) atTop (𝓝 0) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q' N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t i)
            (Φ t (Z i))}) atTop (𝓝 0)) ∧
      (∀ tN : ℕ → Icc (0 : ℝ) T,
        ContiguousTo (fun N => lawAt (pairField (((N : ℝ) - 1)⁻¹) K) T (Q' N) (tN N))
          (fun N => prodLaw (f (tN N)) N)) ∧
      ∀ (N : ℕ) (t : Icc (0 : ℝ) T),
        AEMeasurable (fun Z => particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t) (Q' N))
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hM1 : ∀ (N : ℕ) (t : Icc (0 : ℝ) T),
      AEMeasurable (fun Z => particlePath (pairField ((N : ℝ)⁻¹) K) T Z t) (Q N)) :
    Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField ((N : ℝ)⁻¹) K) T Z}) atTop (𝓝 0) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField ((N : ℝ)⁻¹) K) T Z t i)
          (Φ t (Z i))}) atTop (𝓝 0)) ∧
    ∀ tN : ℕ → Icc (0 : ℝ) T,
      ContiguousTo (fun N => lawAt (pairField ((N : ℝ)⁻¹) K) T (Q N) (tN N))
        (fun N => prodLaw (f (tN N)) N) := by
  have hpd : IsProbDensity f₀ := hf₀.1
  have hN4 := tendsto_etvDist_normB hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT f Φ hsol
  have hN6 := char_normB_tendsto hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT f Φ hsol
  have hQ'1 : ∀ N, IsProbabilityMeasure ((Q N).map (cfgScale (normB N)⁻¹)) := fun N => by
    have := hQ1 N
    exact (Measure.isProbabilityMeasure_map_iff (measurable_cfgScale _).aemeasurable).2 this
  obtain ⟨hC1, hC2, hC3, hM⟩ := hN1 (fun N => (Q N).map (cfgScale (normB N)⁻¹)) hQ'1
    (contiguousTo_map_cfgScale hQ hN4.1)
  refine ⟨?_, ?_, ?_⟩
  · -- C1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC1
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    refine (measure_mono fun Z hZ => ?_).trans
      (Measure.le_map_apply (measurable_cfgScale _).aemeasurable _)
    exact fun h => hZ (survivesOn_of_newton K hN hT0.le h)
  · -- C2
    intro ε hε
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨δ, hδ0, hδt, hδle⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ⊤ ∧ δ ≤ ε / 2 :=
      ⟨min (ε / 2) 1, (lt_min hε2 one_pos).ne',
        ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne, min_le_left _ _⟩
    have hcm : ∀ N, Measurable (charDefect Φ T (normB N)) := fun N =>
      measurable_charDefect hsol.flow_continuous (normB_nonneg N) (normB_le_one N)
    have hGm : ∀ N, Measurable (fun Z : Config d N =>
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, charDefect Φ T (normB N) (Z i)) := fun N =>
      (Finset.measurable_sum _ fun i _ => (hcm N).comp (measurable_pi_apply i)).const_mul _
    -- dominated convergence for `∫ g_{b_N} f₀`
    have hI : Tendsto (fun N : ℕ => ∫⁻ z, charDefect Φ T (normB N) z ∂(densMeas f₀)) atTop
        (𝓝 0) := by
      obtain ⟨C, hC⟩ := hN6.2
      rw [← tendsto_add_atTop_iff_nat 2]
      have hD := tendsto_lintegral_of_dominated_convergence (μ := densMeas f₀)
        (F := fun n z => charDefect Φ T (normB (n + 2)) z) (f := fun _ => (0 : ℝ≥0∞))
        (fun z => ENNReal.ofReal (C * (1 + ‖z.2‖))) (fun n => hcm (n + 2))
        (fun n => Eventually.of_forall fun z =>
          hC _ ⟨(normB_bounds (by omega)).1, normB_le_one _⟩ z)
        (lintegral_moment_ne_top hw hf₀ C)
        (Eventually.of_forall fun z =>
          (hN6.1 z).comp ((tendsto_add_atTop_iff_nat 2).2 tendsto_normB))
      simp only [lintegral_zero] at hD
      exact hD
    have hP : Tendsto (fun N => prodLaw f₀ N
        {Z | δ ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, charDefect Φ T (normB N) (Z i)}) atTop (𝓝 0) := by
      have hdiv := ENNReal.Tendsto.div_const hI (Or.inr hδ0)
      rw [ENNReal.zero_div] at hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      rw [← lintegral_avg_prodLaw (hcm N) hpd (by omega : N ≠ 0)]
      exact meas_ge_le_lintegral_div (hGm N).aemeasurable hδ0 hδt
    have hS := hQ (fun N => {Z | δ ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, charDefect Φ T (normB N) (Z i)})
      (fun N => measurableSet_le measurable_const (hGm N)) hP
    have hsum := (hC1.add (hC2 (ε / 2) hε2)).add hS
    rw [add_zero, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    refine (measure_mono (t := (cfgScale (normB N)⁻¹ ⁻¹'
        {Y | ¬ SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T Y} ∪
        cfgScale (normB N)⁻¹ ⁻¹' {Y | ε / 2 ≤ normPathErr (pairField (((N : ℝ) - 1)⁻¹) K) T Φ Y}) ∪
        {Z | δ ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, charDefect Φ T (normB N) (Z i)})
        fun Z hZ => ?_).trans ?_
    · simp only [mem_union, mem_preimage, mem_setOf_eq]
      by_cases hs : SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T (cfgScale (normB N)⁻¹ Z)
      · have hsplit := normPathErr_normB_le K hKreg hK hs0 hN hT0.le Φ hs
        by_contra hc
        push_neg at hc
        obtain ⟨⟨-, h1⟩, h2⟩ := hc
        have hlt := ENNReal.add_lt_add h1 (h2.trans_le hδle)
        rw [ENNReal.add_halves] at hlt
        exact absurd ((show ε ≤ normPathErr (pairField ((N : ℝ)⁻¹) K) T Φ Z from hZ).trans hsplit)
          (not_le.2 hlt)
      · exact Or.inl (Or.inl hs)
    · refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add ?_ ?_)) le_rfl)
      · exact Measure.le_map_apply (measurable_cfgScale _).aemeasurable _
      · exact Measure.le_map_apply (measurable_cfgScale _).aemeasurable _
  · -- C3 (contiguity)
    intro tN A hA hP
    have hA' : ∀ N, MeasurableSet (cfgScale (d := d) (N := N) (normB N) ⁻¹' A N) :=
      fun N => measurable_cfgScale _ (hA N)
    have hP' : Tendsto (fun N => prodLaw (f (normB N * (tN N : ℝ))) N
        (cfgScale (normB N) ⁻¹' A N)) atTop (𝓝 0) := by
      have hsum := hP.add hN4.2
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      rw [← Measure.map_apply (measurable_cfgScale _) (hA N),
        prodLaw_map_cfgScale (normB_pos hN)]
      exact (measure_le_add_etvDist (hA N)).trans (add_le_add le_rfl
        (le_iSup (fun t : Icc (0 : ℝ) T => etvDist (prodLaw (scaleDens (normB N)
          (f (normB N * t))) N) (prodLaw (f t) N)) (tN N)))
    have hL := hC3 (fun N => ⟨normB N * tN N, normB_mul_mem (tN N)⟩)
      (fun N => cfgScale (normB N) ⁻¹' A N) hA' hP'
    have hsum := hC1.add hL
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    refine (le_of_eq (Measure.map_apply_of_aemeasurable (hM1 N (tN N)) (hA N))).trans ((measure_mono (t :=
        cfgScale (normB N)⁻¹ ⁻¹' {Y | ¬ SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T Y} ∪
        cfgScale (normB N)⁻¹ ⁻¹' ((fun Y => particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Y
          ⟨normB N * tN N, normB_mul_mem (tN N)⟩) ⁻¹' (cfgScale (normB N) ⁻¹' A N)))
        fun Z hZ => ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_)))
    · simp only [mem_union, mem_preimage, mem_setOf_eq] at hZ ⊢
      by_cases hs : SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T (cfgScale (normB N)⁻¹ Z)
      · right
        rw [particlePath_normB K hKreg hK hs0 hN hT0.le hs] at hZ
        exact hZ
      · exact Or.inl hs
    · exact Measure.le_map_apply (measurable_cfgScale _).aemeasurable _
    · exact (Measure.le_map_apply (measurable_cfgScale _).aemeasurable _).trans
        (Measure.le_map_apply (hM N _) _)

end KineticRiesz.Impl.LaneE.Criterion
