module

public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Impl.LaneB.LemStatsD1
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible

/-!
# prop:criterion #path (lane B), part 3: `∫_0^T 𝔼_t G_N dt → 0` (l.1051-1061)

For `1 < p ≤ 2` with `sup_{t,x} 𝔼_{z'} |L_t(x, z')|^p < ∞` (lane A `kernel_rpow_weight_bound`,
`IsWeightedCharSol.weighted`, `force_bounds`), eq:singlemoment applied conditionally on `z_i`
(lane B `cond_singlemoment`, one Euclidean coordinate at a time) gives
`𝔼_t |Δ_i^k|^p ≤ 2^p (N-1)^{1-p} B`; Jensen and `|v| ≤ ∑_k |v_k|` give
`𝔼_t N⁻¹ ∑_i |Δ_i| ≤ d (2^p (N-1)^{1-p} B)^{1/p} → 0`, uniformly in `t ∈ [0,T]`.
Route note: the source applies eq:singlemoment to the vector `Δ_i`; here it is applied to each of
the `d` coordinates (the real-valued `cond_singlemoment`), which only changes the constant.
Consumed by: CriterionPath (criterion_path).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

theorem norm_le_sum_coord (v : Pos d) : ‖v‖ ≤ ∑ k, ‖EuclideanSpace.proj k v‖ := by
  have hk : ∀ k, ‖EuclideanSpace.proj k v‖ = ‖v.ofLp k‖ := fun k => by simp
  simp only [hk]
  rw [EuclideanSpace.norm_eq]
  calc √(∑ k, ‖v.ofLp k‖ ^ 2) ≤ √((∑ k, ‖v.ofLp k‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => norm_nonneg _)
    _ = ∑ k, ‖v.ofLp k‖ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_proj_le (v : Pos d) (k : Fin d) : ‖EuclideanSpace.proj k v‖ ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v k

theorem isProbabilityMeasure_densMeas_sol {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IsProbabilityMeasure (densMeas (f t)) := by
  have hf := hf₀.1
  have h0 : IsProbabilityMeasure (densMeas f₀) := by
    constructor
    rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (Filter.Eventually.of_forall hf.1), hf.2.2,
      ENNReal.ofReal_one]
  have hmeas : Measurable (Φ t) := (hsol.flow_continuous t ht).measurable
  have heq : densMeas (f t) = (densMeas f₀).map (Φ t) := (hsol.pushforward t ht).symm
  rw [heq]
  constructor
  rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]

/-- `∫ K(x - y) dρ_t(y) = F_t(x)` and integrability (definition of `vlasovForce`). -/
theorem kernel_integral_densMeas {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Pos d) :
    Integrable (fun y : Phase d => K (x - y.1)) (densMeas (f t)) ∧
      ∫ y, K (x - y.1) ∂densMeas (f t) = vlasovForce K (f t) x := by
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) :=
    ENNReal.measurable_ofReal.comp ((hsol.regular t ht).1.continuous.measurable)
  have hfin : ∀ᵐ z ∂(volume : Measure (Phase d)), ENNReal.ofReal (f t z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hconv : (fun z : Phase d => (ENNReal.ofReal (f t z)).toReal • K (x - z.1)) =
      fun z => f t z • K (x - z.1) := by
    funext z
    rw [ENNReal.toReal_ofReal (hsol.nonneg t ht z)]
  refine ⟨?_, ?_⟩
  · rw [densMeas, integrable_withDensity_iff_integrable_smul' hfm hfin, hconv]
    exact hsol.force_integrable t ht x
  · rw [densMeas, integral_withDensity_eq_integral_toReal_smul hfm hfin, hconv]
    rfl

/-- `sup_{t ∈ [0,T], x} 𝔼_{ρ_t} |K(x - y) - F_t(x)|^p ≤ B` for some `1 < p ≤ 2` (l.1052-1054). -/
theorem kernel_moment_bound (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ}
    (hT0 : 0 ≤ T) {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ p : ℝ, 1 < p ∧ p ≤ 2 ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      ∫⁻ y, ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p ∂densMeas (f t) ≤ ENNReal.ofReal B := by
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.LaneA.one_add_lt_of_eqRange hrange
    linarith
  obtain ⟨q, hq1, Bq, hBq, hb⟩ := KineticRiesz.LaneA.kernel_rpow_weight_bound hd hKreg hK hsd hw
  obtain ⟨CF, hCF⟩ := force_bounds hd hs0 hKreg hK hrange hw hT0 hsol
  obtain ⟨C0, hC0⟩ := hsol.weighted
  have hKm := measurable_kernel hKreg
  set p : ℝ := min q 2 with hp
  have hp1 : 1 < p := lt_min hq1 one_lt_two
  have hp2 : p ≤ 2 := min_le_right _ _
  have hpq : p ≤ q := min_le_left _ _
  have hp0 : 0 < p := by linarith
  set C1 : ℝ := max C0 0 with hC1
  refine ⟨p, hp1, hp2, 2 * (1 + (CF : ℝ) ^ p) + 2 * (C1 * Bq.toReal), by positivity, ?_⟩
  intro t ht x
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hpt : ∀ a : ℝ≥0∞, a ^ p ≤ 1 + a ^ q := by
    intro a
    by_cases ha : a ≤ 1
    · exact (ENNReal.rpow_le_one ha hp0.le).trans le_self_add
    · push Not at ha
      exact (ENNReal.rpow_le_rpow_of_exponent_le ha.le hpq).trans le_add_self
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≤ 2 := by
    calc (2 : ℝ≥0∞) ^ (p - 1) ≤ 2 ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := ENNReal.rpow_one 2
  have hFp : ‖vlasovForce K (f t) x‖ₑ ^ p ≤ ENNReal.ofReal ((CF : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg CF.coe_nonneg hp0.le, ← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((hCF t ht).1 x)) hp0.le
  have hpt2 : ∀ y : Phase d, ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p ≤
      ENNReal.ofReal (2 * (1 + (CF : ℝ) ^ p)) + 2 * ‖K (x - y.1)‖ₑ ^ q := by
    intro y
    calc ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p
        ≤ (‖K (x - y.1)‖ₑ + ‖vlasovForce K (f t) x‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow (enorm_sub_le) hp0.le
      _ ≤ 2 ^ (p - 1) * (‖K (x - y.1)‖ₑ ^ p + ‖vlasovForce K (f t) x‖ₑ ^ p) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1.le
      _ ≤ 2 * ((1 + ‖K (x - y.1)‖ₑ ^ q) + ENNReal.ofReal ((CF : ℝ) ^ p)) := by
          gcongr
          exact hpt _
      _ = ENNReal.ofReal (2 * (1 + (CF : ℝ) ^ p)) + 2 * ‖K (x - y.1)‖ₑ ^ q := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) (by positivity),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
          ring
  have hgm : Measurable fun y : Phase d => ‖K (x - y.1)‖ₑ ^ q :=
    (hKm.comp (measurable_const.sub measurable_fst)).enorm.pow_const _
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) :=
    ENNReal.measurable_ofReal.comp ((hsol.regular t ht).1.continuous.measurable)
  have hpw : ∀ y : Phase d, ENNReal.ofReal (f t y) * ‖K (x - y.1)‖ₑ ^ q ≤
      ENNReal.ofReal C1 * (‖K (x - y.1)‖ₑ ^ q * ENNReal.ofReal (w (y.1 - t • y.2, y.2))) := by
    intro y
    have h1 := ((hC0 t ht).1 y)
    have hw0 : 0 ≤ shearWeight w t y := (hw.1 _).le
    have hle : f t y ≤ C1 * w (y.1 - t • y.2, y.2) :=
      calc f t y ≤ C0 * shearWeight w t y := h1
        _ ≤ C1 * shearWeight w t y := mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
        _ = C1 * w (y.1 - t • y.2, y.2) := rfl
    calc ENNReal.ofReal (f t y) * ‖K (x - y.1)‖ₑ ^ q
        ≤ ENNReal.ofReal (C1 * w (y.1 - t • y.2, y.2)) * ‖K (x - y.1)‖ₑ ^ q := by
          gcongr
      _ = ENNReal.ofReal C1 * (‖K (x - y.1)‖ₑ ^ q * ENNReal.ofReal (w (y.1 - t • y.2, y.2))) := by
          rw [ENNReal.ofReal_mul (le_max_right _ _)]
          ring
  have hKq : ∫⁻ y, ‖K (x - y.1)‖ₑ ^ q ∂densMeas (f t) ≤ ENNReal.ofReal C1 * Bq := by
    rw [densMeas, lintegral_withDensity_eq_lintegral_mul _ hfm hgm]
    have e1 : ∫⁻ y : Phase d, ENNReal.ofReal C1 *
        (‖K (x - y.1)‖ₑ ^ q * ENNReal.ofReal (w (y.1 - t • y.2, y.2))) =
        ENNReal.ofReal C1 * ∫⁻ y : Phase d,
          ‖K (x - y.1)‖ₑ ^ q * ENNReal.ofReal (w (y.1 - t • y.2, y.2)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine (lintegral_mono fun y => hpw y).trans ?_
    rw [e1]
    gcongr
    exact hb t x
  calc ∫⁻ y, ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ^ p ∂densMeas (f t)
      ≤ ∫⁻ y, (ENNReal.ofReal (2 * (1 + (CF : ℝ) ^ p)) + 2 * ‖K (x - y.1)‖ₑ ^ q)
          ∂densMeas (f t) := lintegral_mono hpt2
    _ = ENNReal.ofReal (2 * (1 + (CF : ℝ) ^ p)) +
          2 * ∫⁻ y, ‖K (x - y.1)‖ₑ ^ q ∂densMeas (f t) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hgm]
    _ ≤ ENNReal.ofReal (2 * (1 + (CF : ℝ) ^ p)) + 2 * (ENNReal.ofReal C1 * Bq) := by
        gcongr
    _ = ENNReal.ofReal (2 * (1 + (CF : ℝ) ^ p) + 2 * (C1 * Bq.toReal)) := by
        have hC1n : (0 : ℝ) ≤ C1 := le_max_right _ _
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul hC1n, ENNReal.ofReal_toReal hBq, ENNReal.ofReal_ofNat]

/-- eq:singlemoment conditionally on `z_i`, one coordinate (l.1054-1058):
`𝔼 |(Δ_i)_k|^p ≤ 2^p (N-1) ((N-1)⁻¹)^p B`. -/
theorem coord_moment {ρ : Measure (Phase d)} [IsProbabilityMeasure ρ] {K : Pos d → Pos d}
    (hKm : Measurable K) {F : Pos d → Pos d} (hFm : Measurable F)
    (hint : ∀ x, Integrable (fun y : Phase d => K (x - y.1)) ρ)
    (hF : ∀ x, ∫ y, K (x - y.1) ∂ρ = F x)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {B : ℝ≥0∞}
    (hB : ∀ x, ∫⁻ y, ‖K (x - y.1) - F x‖ₑ ^ p ∂ρ ≤ B)
    {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (k : Fin d) :
    ∫⁻ Z, ‖EuclideanSpace.proj k ((((N : ℝ) - 1)⁻¹ •
        ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1)) - F (Z i).1)‖ₑ ^ p
        ∂Measure.pi (fun _ : Fin N => ρ) ≤
      2 ^ p * (((N - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (((N : ℝ) - 1)⁻¹) ^ p * B)) := by
  classical
  have hp0 : 0 < p := by linarith
  set c : ℝ := ((N : ℝ) - 1)⁻¹ with hc
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hc0 : 0 ≤ c := inv_nonneg.2 (by linarith)
  set A : Finset (Fin N) := Finset.univ.filter (· ≠ i) with hA
  have hcardN : A.card = N - 1 := by
    rw [hA, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hcard : (A.card : ℝ) = (N : ℝ) - 1 := by
    rw [hcardN, Nat.cast_sub (by omega), Nat.cast_one]
  set L := EuclideanSpace.proj (𝕜 := ℝ) k with hL
  set h : Fin N → (Fin N → Phase d) → ℝ :=
    fun j Z => c * L (K ((Z i).1 - (Z j).1) - F (Z i).1) with hh
  have hsum : ∀ Z : Fin N → Phase d, ∑ j ∈ A, h j Z =
      L (c • ∑ j ∈ A, K ((Z i).1 - (Z j).1) - F (Z i).1) := by
    intro Z
    simp only [hh, map_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
    congr 1
    rw [hc]
    field_simp
  have hxi : ∀ j : Fin N, Measurable fun Z : Fin N → Phase d => (Z j).1 := fun j =>
    (measurable_pi_apply j).fst
  have hmeas : ∀ j, Measurable (h j) := fun j =>
    measurable_const.mul (L.continuous.measurable.comp
      ((hKm.comp ((hxi i).sub (hxi j))).sub (hFm.comp (hxi i))))
  have hi : i ∉ A := by simp [hA]
  have hm : ∀ j ∈ A, AEStronglyMeasurable (h j) (Measure.pi fun _ : Fin N => ρ) :=
    fun j _ => (hmeas j).aestronglyMeasurable
  have hdep : ∀ j ∈ A, ∀ z z' : Fin N → Phase d, z j = z' j → (∀ l ∉ A, z l = z' l) →
      h j z = h j z' := by
    intro j _ z z' hzj hout
    simp only [hh, hzj, hout i hi]
  have hcent : ∀ j ∈ A, ∀ᵐ z ∂Measure.pi (fun _ : Fin N => ρ),
      Integrable (fun x => h j (Function.update z j x)) ρ ∧
        ∫ x, h j (Function.update z j x) ∂ρ = 0 := by
    intro j hj
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    refine Filter.Eventually.of_forall fun z => ?_
    have hfun : (fun x => h j (Function.update z j x)) =
        fun x : Phase d => c * L (K ((z i).1 - x.1) - F (z i).1) := by
      funext x
      simp only [hh, Function.update_self, Function.update_of_ne hij]
    have hI : Integrable (fun x : Phase d => K ((z i).1 - x.1) - F (z i).1) ρ :=
      (hint _).sub (integrable_const _)
    rw [hfun]
    refine ⟨(L.integrable_comp hI).const_mul c, ?_⟩
    rw [integral_const_mul, L.integral_comp_comm hI, integral_sub (hint _) (integrable_const _),
      hF]
    simp
  have hcsm := KineticRiesz.Impl.LaneB.LemStats.cond_singlemoment (fun _ : Fin N => ρ) A h p
    hp1 hp2 hm hdep hcent
  have hterm : ∀ j ∈ A, ∫⁻ Z, ‖h j Z‖ₑ ^ p ∂Measure.pi (fun _ : Fin N => ρ) ≤
      ENNReal.ofReal c ^ p * B := by
    intro j hj
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    set g : Phase d × Phase d → ℝ≥0∞ := fun ab => ‖K (ab.1.1 - ab.2.1) - F ab.1.1‖ₑ ^ p with hg
    have hgm : Measurable g :=
      ((hKm.comp (measurable_fst.fst.sub measurable_snd.fst)).sub
        (hFm.comp measurable_fst.fst)).enorm.pow_const _
    have hpt : ∀ Z : Fin N → Phase d, ‖h j Z‖ₑ ^ p ≤ ENNReal.ofReal c ^ p * g (Z i, Z j) := by
      intro Z
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      simp only [hh]
      rw [enorm_mul, Real.enorm_eq_ofReal hc0]
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_proj_le _ k)
    have hmp := KineticRiesz.Impl.LaneB.LemStats.measurePreserving_pair ρ hij
    calc ∫⁻ Z, ‖h j Z‖ₑ ^ p ∂Measure.pi (fun _ : Fin N => ρ)
        ≤ ∫⁻ Z, ENNReal.ofReal c ^ p * g (Z i, Z j) ∂Measure.pi (fun _ : Fin N => ρ) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal c ^ p * ∫⁻ Z, g (Z i, Z j) ∂Measure.pi (fun _ : Fin N => ρ) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal c ^ p * ∫⁻ ab, g ab ∂(ρ.prod ρ) := by
          rw [hmp.lintegral_comp hgm]
      _ ≤ ENNReal.ofReal c ^ p * ∫⁻ a, ∫⁻ b, g (a, b) ∂ρ ∂ρ := by
          gcongr
          exact lintegral_prod_le _
      _ ≤ ENNReal.ofReal c ^ p * ∫⁻ _a, B ∂ρ := by
          gcongr with a
          exact hB a.1
      _ = ENNReal.ofReal c ^ p * B := by rw [lintegral_const, measure_univ, mul_one]
  calc ∫⁻ Z, ‖L (c • ∑ j ∈ A, K ((Z i).1 - (Z j).1) - F (Z i).1)‖ₑ ^ p
        ∂Measure.pi (fun _ : Fin N => ρ)
      = ∫⁻ Z, ‖∑ j ∈ A, h j Z‖ₑ ^ p ∂Measure.pi (fun _ : Fin N => ρ) := by
        simp only [hsum]
    _ ≤ 2 ^ p * ∑ j ∈ A, ∫⁻ Z, ‖h j Z‖ₑ ^ p ∂Measure.pi (fun _ : Fin N => ρ) := hcsm
    _ ≤ 2 ^ p * ∑ j ∈ A, ENNReal.ofReal c ^ p * B := by
        gcongr with j hj
        exact hterm j hj
    _ = 2 ^ p * (((N - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal c ^ p * B)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardN]

/-- `𝔼 N⁻¹ ∑_i |Δ_i| ≤ d X_N^{1/p}` with `X_N = 2^p (N-1) ((N-1)⁻¹)^p B` (l.1058-1061). -/
theorem lintegral_err_le {ρ : Measure (Phase d)} [IsProbabilityMeasure ρ] {K : Pos d → Pos d}
    (hKm : Measurable K) {F : Pos d → Pos d} (hFm : Measurable F)
    (hint : ∀ x, Integrable (fun y : Phase d => K (x - y.1)) ρ)
    (hF : ∀ x, ∫ y, K (x - y.1) ∂ρ = F x)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ∫⁻ y, ‖K (x - y.1) - F x‖ₑ ^ p ∂ρ ≤ ENNReal.ofReal B)
    {N : ℕ} (hN : 2 ≤ N) :
    ∫⁻ Z, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, ‖(((N : ℝ) - 1)⁻¹ •
        ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1)) - F (Z i).1‖)
        ∂Measure.pi (fun _ : Fin N => ρ) ≤
      ENNReal.ofReal (d * (2 ^ p * ((N : ℝ) - 1) * (((N : ℝ) - 1)⁻¹) ^ p * B) ^ p⁻¹) := by
  classical
  have hp0 : 0 < p := by linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set c : ℝ := ((N : ℝ) - 1)⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (by linarith)
  set X : ℝ := 2 ^ p * ((N : ℝ) - 1) * c ^ p * B with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ (N : ℝ) - 1 := by linarith
    positivity
  set v : Fin N → (Fin N → Phase d) → Pos d := fun i Z =>
    (c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1)) - F (Z i).1 with hv
  have hxi : ∀ j : Fin N, Measurable fun Z : Fin N → Phase d => (Z j).1 := fun j =>
    (measurable_pi_apply j).fst
  have hvm : ∀ i, Measurable (v i) := by
    intro i
    have hs : Measurable fun Z : Fin N → Phase d =>
        ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1) :=
      Finset.measurable_sum (M := Pos d) _ fun j _ => hKm.comp ((hxi i).sub (hxi j))
    exact (hs.const_smul c).sub (hFm.comp (hxi i))
  have hgm : ∀ i (k : Fin d), Measurable fun Z => EuclideanSpace.proj (𝕜 := ℝ) k (v i Z) :=
    fun i k => (EuclideanSpace.proj k).continuous.measurable.comp (hvm i)
  have hM : ∀ i (k : Fin d), ∫⁻ Z, ‖EuclideanSpace.proj (𝕜 := ℝ) k (v i Z)‖ₑ ^ p
      ∂Measure.pi (fun _ : Fin N => ρ) ≤ ENNReal.ofReal X := by
    intro i k
    refine (coord_moment hKm hFm hint hF hp1 hp2 hB hN i k).trans (le_of_eq ?_)
    have hcast : (((N - 1 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal ((N : ℝ) - 1) := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal (2 ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le, ENNReal.ofReal_ofNat]
    have hN1 : 0 ≤ (N : ℝ) - 1 := by linarith
    have h2p : 0 ≤ (2 : ℝ) ^ p := by positivity
    have hcp : 0 ≤ c ^ p := Real.rpow_nonneg hc0 _
    rw [hcast, h2, ENNReal.ofReal_rpow_of_nonneg hc0 hp0.le, hX,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h2p hN1) hcp),
      ENNReal.ofReal_mul (mul_nonneg h2p hN1), ENNReal.ofReal_mul h2p]
    ring
  have hJ : ∀ i (k : Fin d), ∫⁻ Z, ‖EuclideanSpace.proj (𝕜 := ℝ) k (v i Z)‖ₑ
      ∂Measure.pi (fun _ : Fin N => ρ) ≤ ENNReal.ofReal (X ^ p⁻¹) := by
    intro i k
    have hj := KineticRiesz.Impl.LaneB.LemStats.lintegral_rpow_jensen
      (Measure.pi fun _ : Fin N => ρ) _ (hgm i k).aestronglyMeasurable p hp1
    have h1 := (hj.trans (hM i k))
    rw [← ENNReal.ofReal_rpow_of_nonneg hX0 (inv_nonneg.2 hp0.le)]
    calc ∫⁻ Z, ‖EuclideanSpace.proj (𝕜 := ℝ) k (v i Z)‖ₑ ∂Measure.pi (fun _ : Fin N => ρ)
        = ((∫⁻ Z, ‖EuclideanSpace.proj (𝕜 := ℝ) k (v i Z)‖ₑ
            ∂Measure.pi (fun _ : Fin N => ρ)) ^ p) ^ p⁻¹ :=
          (ENNReal.rpow_rpow_inv hp0.ne' _).symm
      _ ≤ (ENNReal.ofReal X) ^ p⁻¹ := ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hp0.le)
  have hpt : ∀ Z : Fin N → Phase d, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, ‖v i Z‖) ≤
      ENNReal.ofReal (N : ℝ)⁻¹ * ∑ i, ∑ k : Fin d, ‖EuclideanSpace.proj (𝕜 := ℝ) k (v i Z)‖ₑ := by
    intro Z
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hNpos.le),
      ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
    gcongr with i
    calc ENNReal.ofReal ‖v i Z‖ ≤ ENNReal.ofReal (∑ k : Fin d, ‖EuclideanSpace.proj k (v i Z)‖) :=
          ENNReal.ofReal_le_ofReal (norm_le_sum_coord _)
      _ = ∑ k : Fin d, ‖EuclideanSpace.proj (𝕜 := ℝ) k (v i Z)‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
          simp only [ofReal_norm]
  calc ∫⁻ Z, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, ‖v i Z‖) ∂Measure.pi (fun _ : Fin N => ρ)
      ≤ ∫⁻ Z, ENNReal.ofReal (N : ℝ)⁻¹ *
          ∑ i, ∑ k : Fin d, ‖EuclideanSpace.proj (𝕜 := ℝ) k (v i Z)‖ₑ
          ∂Measure.pi (fun _ : Fin N => ρ) := lintegral_mono hpt
    _ = ENNReal.ofReal (N : ℝ)⁻¹ * ∑ i, ∑ k : Fin d, ∫⁻ Z,
          ‖EuclideanSpace.proj (𝕜 := ℝ) k (v i Z)‖ₑ ∂Measure.pi (fun _ : Fin N => ρ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun i _ =>
            (Finset.measurable_sum _ fun k _ => (hgm i k).enorm).aemeasurable]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        exact lintegral_finsetSum' _ fun k _ => (hgm i k).enorm.aemeasurable
    _ ≤ ENNReal.ofReal (N : ℝ)⁻¹ * ∑ _i : Fin N, ∑ _k : Fin d, ENNReal.ofReal (X ^ p⁻¹) := by
        gcongr with i _ k _
        exact hJ i k
    _ = ENNReal.ofReal (d * X ^ p⁻¹) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast, ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast hNpos.ne') (ENNReal.natCast_ne_top N), one_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The time-integral input of eq:path: `∫_0^T 𝔼_t G_N dt → 0` (l.1060-1062). -/
theorem tendsto_pathErr (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ}
    (hT0 : 0 ≤ T) {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (pathErr K f T N (t, Z))
      ∂(prodLaw (f t) N)) atTop (𝓝 0) := by
  obtain ⟨p, hp1, hp2, B, hB0, hB⟩ :=
    kernel_moment_bound hd hs0 hKreg hK hrange hw hf₀ hT0 hsol
  obtain ⟨CF, hCF⟩ := force_bounds hd hs0 hKreg hK hrange hw hT0 hsol
  have hKm := measurable_kernel hKreg
  have hp0 : 0 < p := by linarith
  set r : ℕ → ℝ := fun N => d * (2 ^ p * B * ((N : ℝ) - 1) ^ (-(p - 1))) ^ p⁻¹ * T with hr
  have hbound : ∀ᶠ N : ℕ in atTop, ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
      ENNReal.ofReal (pathErr K f T N (t, Z)) ∂(prodLaw (f t) N) ≤ ENNReal.ofReal (r N) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hx : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hXeq : 2 ^ p * ((N : ℝ) - 1) * (((N : ℝ) - 1)⁻¹) ^ p * B =
        2 ^ p * B * ((N : ℝ) - 1) ^ (-(p - 1)) := by
      rw [Real.inv_rpow hx.le, show -(p - 1) = 1 - p by ring, Real.rpow_sub hx, Real.rpow_one,
        div_eq_mul_inv]
      ring
    have hpt : ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (pathErr K f T N (t, Z))
        ∂(prodLaw (f t) N) ≤
          ENNReal.ofReal (d * (2 ^ p * B * ((N : ℝ) - 1) ^ (-(p - 1))) ^ p⁻¹) := by
      intro t ht
      have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
      have hFm : Measurable (vlasovForce K (f t)) := ((hCF t ht).2.continuous).measurable
      rw [← hXeq]
      have key := lintegral_err_le (ρ := densMeas (f t)) hKm hFm
        (fun x => (kernel_integral_densMeas hsol ht x).1)
        (fun x => (kernel_integral_densMeas hsol ht x).2) hp1.le hp2 hB0 (hB t ht) hN
      refine le_of_eq_of_le ?_ key
      simp only [prodLaw, pathErr, accErr, pairField, clampT_of_mem ht]
    calc ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (pathErr K f T N (t, Z)) ∂(prodLaw (f t) N)
        ≤ ∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (d * (2 ^ p * B * ((N : ℝ) - 1) ^ (-(p - 1))) ^ p⁻¹) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = ENNReal.ofReal (r N) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hlim : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => ((N : ℝ) - 1) ^ (-(p - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp h1
    have h3 : Tendsto (fun N : ℕ => (2 ^ p * B * ((N : ℝ) - 1) ^ (-(p - 1))) ^ p⁻¹) atTop
        (𝓝 ((2 ^ p * B * 0) ^ p⁻¹)) :=
      (tendsto_const_nhds.mul h2).rpow_const (Or.inr (inv_nonneg.2 hp0.le))
    rw [mul_zero, Real.zero_rpow (inv_ne_zero hp0.ne')] at h3
    have h4 := (tendsto_const_nhds (x := (d : ℝ))).mul (h3.mul_const T)
    simpa [hr, mul_assoc] using h4
  have hlim' : Tendsto (fun N => ENNReal.ofReal (r N)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Filter.Eventually.of_forall fun _ => zero_le) hbound

end KineticRiesz.Impl.LaneE.Criterion
