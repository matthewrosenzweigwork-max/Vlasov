module

public import KineticRiesz.Impl.LaneE.CriterionNormalizationSqrt
public import KineticRiesz.Impl.LaneE.CriterionNormalizationFlow
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Frozen.Shared.vlasovTStar

/-!
# prop:criterion #normalization: N2 and N3 (l.1081-1089)

`‖√((D_a)_# f_t) - √f_t‖₂ ≤ C |a - 1|` (N2) and `‖√f_{t'} - √f_t‖₂ ≤ C |t' - t|` (N3), uniformly on
`[0,T]`. Route: `f_t = f₀ ∘ Ψ_t` (flow package); the √-segment bound with eq:glaeser for `f₀`
(Lane B's `norm_fderiv_le_sqrt`, from the eq:length witness); the segment stays within `κ` of a
free shear of a fixed point, so the weight on it is compared (Harnack) with a sheared weight; then
Tonelli in `(τ, z)`, the velocity rescaling and the free shear reduce to `∫ (1 + |v|²) w < ∞`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

/-- Tonelli step shared by N2 and N3. -/
theorem lintegral_sq_sqrt_comp_le {g w : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hnn : ∀ z, 0 ≤ g z) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ z, ‖fderiv ℝ g z‖ ≤ G * Real.sqrt (w z) * Real.sqrt (g z))
    (p q : Phase d → Phase d) (H : ℝ → Phase d → ℝ)
    (hHm : Measurable fun x : Phase d × ℝ => H x.2 x.1)
    (hpt : ∀ z, ∀ τ ∈ Ioc (0 : ℝ) 1,
      (G / 2) ^ 2 * ‖p z - q z‖ ^ 2 * w (q z + τ • (p z - q z)) ≤ H τ z)
    {B : ℝ≥0∞} (hB : ∀ τ ∈ Ioc (0 : ℝ) 1, ∫⁻ z, ENNReal.ofReal (H τ z) ≤ B) :
    ∫⁻ z, ENNReal.ofReal ((Real.sqrt (g (p z)) - Real.sqrt (g (q z))) ^ 2) ≤ B := by
  have step1 : ∀ z, ENNReal.ofReal ((Real.sqrt (g (p z)) - Real.sqrt (g (q z))) ^ 2) ≤
      ∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (H τ z) := by
    intro z
    refine (ofReal_sq_sqrt_sub_sqrt_le hg hnn hw hw0 hG0 hG (p z) (q z)).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hpt z τ hτ)
  have hmeas : Measurable fun x : Phase d × ℝ => ENNReal.ofReal (H x.2 x.1) :=
    ENNReal.measurable_ofReal.comp hHm
  calc ∫⁻ z, ENNReal.ofReal ((Real.sqrt (g (p z)) - Real.sqrt (g (q z))) ^ 2)
      ≤ ∫⁻ z, ∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (H τ z) := lintegral_mono step1
    _ = ∫⁻ τ in Ioc (0 : ℝ) 1, ∫⁻ z, ENNReal.ofReal (H τ z) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ _τ in Ioc (0 : ℝ) 1, B := setLIntegral_mono' measurableSet_Ioc hB
    _ = B := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

variable {w : Phase d → ℝ}

/-- W1: `∫ |v|² w_s(x, c v) ≤ (3/2)^{d+2} ∫ (1+|v|²) w` for `c ≥ 2/3`. -/
theorem lintegral_sq_shearWeight_velScale_le (hw : IsAdmissibleWeight w) (s : ℝ) {c : ℝ}
    (hc : 2 / 3 ≤ c) :
    ∫⁻ z : Phase d, ENNReal.ofReal (‖z.2‖ ^ 2 * shearWeight w s (velScale c z)) ≤
      ENNReal.ofReal ((3 / 2) ^ (d + 2)) *
        ∫⁻ y : Phase d, ENNReal.ofReal ((1 + ‖y.2‖ ^ 2) * w y) := by
  have hc0 : 0 < c := by linarith
  have hwc : Continuous w := hw.2.1.continuous
  set F : Phase d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (‖(velScale c⁻¹ y).2‖ ^ 2 * shearWeight w s y) with hF
  have e1 : ∫⁻ z : Phase d, ENNReal.ofReal (‖z.2‖ ^ 2 * shearWeight w s (velScale c z)) =
      ∫⁻ z, F (velScale c z) := by
    refine lintegral_congr fun z => ?_
    rw [hF]; simp only; rw [velScale_inv_velScale hc0.ne']
  rw [e1, lintegral_comp_velScale hc0.ne']
  have e2 : ∀ y : Phase d, F y = ENNReal.ofReal ((c⁻¹) ^ 2) *
      ENNReal.ofReal (‖y.2‖ ^ 2 * w (y.1 - s • y.2, y.2)) := by
    intro y
    rw [hF, ← ENNReal.ofReal_mul (by positivity)]
    simp only [velScale, shearWeight, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc0)]
    ring
  simp_rw [e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : Measurable fun y : Phase d => ENNReal.ofReal (‖y.2‖ ^ 2 * w y) :=
    ENNReal.measurable_ofReal.comp ((continuous_snd.norm.pow 2).mul hwc).measurable
  rw [lintegral_comp_shear s hm]
  have h3 : ∫⁻ y : Phase d, ENNReal.ofReal (‖y.2‖ ^ 2 * w y) ≤
      ∫⁻ y : Phase d, ENNReal.ofReal ((1 + ‖y.2‖ ^ 2) * w y) :=
    lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (hw.1 y).le)
  have hcinv : c⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ hc0 (by norm_num)]; linarith
  have hk : |(c ^ d)⁻¹| * (c⁻¹) ^ 2 ≤ (3 / 2) ^ (d + 2) := by
    rw [abs_of_pos (by positivity), ← inv_pow, ← pow_add]
    exact pow_le_pow_left₀ (inv_nonneg.2 hc0.le) hcinv _
  calc ENNReal.ofReal |(c ^ d)⁻¹| * (ENNReal.ofReal (c⁻¹ ^ 2) *
        ∫⁻ y : Phase d, ENNReal.ofReal (‖y.2‖ ^ 2 * w y))
      = ENNReal.ofReal (|(c ^ d)⁻¹| * (c⁻¹) ^ 2) *
          ∫⁻ y : Phase d, ENNReal.ofReal (‖y.2‖ ^ 2 * w y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ _ := by gcongr

/-- W2: `∫ (|v| + k)² w_s ≤ (2 + 2k²) ∫ (1+|v|²) w`. -/
theorem lintegral_sq_add_shearWeight_le (hw : IsAdmissibleWeight w) (s k : ℝ) :
    ∫⁻ z : Phase d, ENNReal.ofReal ((‖z.2‖ + k) ^ 2 * shearWeight w s z) ≤
      ENNReal.ofReal (2 + 2 * k ^ 2) *
        ∫⁻ y : Phase d, ENNReal.ofReal ((1 + ‖y.2‖ ^ 2) * w y) := by
  have hwc : Continuous w := hw.2.1.continuous
  have hm : Measurable fun y : Phase d => ENNReal.ofReal ((‖y.2‖ + k) ^ 2 * w y) :=
    ENNReal.measurable_ofReal.comp (((continuous_snd.norm.add continuous_const).pow 2).mul
      hwc).measurable
  have e : ∫⁻ z : Phase d, ENNReal.ofReal ((‖z.2‖ + k) ^ 2 * shearWeight w s z) =
      ∫⁻ z : Phase d, ENNReal.ofReal ((‖(z.1 - s • z.2, z.2).2‖ + k) ^ 2 *
        w (z.1 - s • z.2, z.2)) := rfl
  rw [e, lintegral_comp_shear s hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hw.1 y).le
  nlinarith [sq_nonneg (‖y.2‖ - k), sq_nonneg k, sq_nonneg (‖y.2‖ * k), norm_nonneg y.2]

/-- The common constants: eq:glaeser for `f₀`, Harnack for `w`, `∫ (1 + |v|²) w`. -/
theorem hell_constants {f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) :
    ∃ G Cw : ℝ, 0 ≤ G ∧ 0 ≤ Cw ∧
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ G * Real.sqrt (w z) * Real.sqrt (f₀ z)) ∧
      (∀ z h : Phase d, w (z + h) ≤ Real.exp (Cw * ‖h‖) * w z) ∧
      ∫⁻ y : Phase d, ENNReal.ofReal ((1 + ‖y.2‖ ^ 2) * w y) ≠ ⊤ := by
  obtain ⟨hpd, hc1, -, a₀, C, ha⟩ :=
    (KineticRiesz.Impl.LaneB.Vacuum.isLengthAdmissible_iff).1 hf₀
  obtain ⟨Cw, hCw0, hH⟩ := KineticRiesz.Impl.LaneA.ForceC1.weight_harnack hw
  refine ⟨max C 0 * Real.sqrt (max C 0), Cw, by positivity, hCw0, fun z => ?_, hH, ?_⟩
  · exact KineticRiesz.Impl.LaneB.Vacuum.Glaeser.norm_fderiv_le_sqrt hc1 hpd.1 hw.1 ha z
  · rw [← ofReal_integral_eq_lintegral_ofReal hw.2.2.2
      (Filter.Eventually.of_forall fun y => mul_nonneg (by positivity) (hw.1 y).le)]
    exact ENNReal.ofReal_ne_top

/-- Displacement algebra: the segment from `q` to `p` is within `κ` of the matching convex
combination of the anchors. -/
theorem norm_segment_sub_le {q p A B : Phase d} {κ τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hq : ‖q - A‖ ≤ κ) (hp : ‖p - B‖ ≤ κ) :
    ‖(q + τ • (p - q)) - ((1 - τ) • A + τ • B)‖ ≤ κ := by
  have e : (q + τ • (p - q)) - ((1 - τ) • A + τ • B) = (1 - τ) • (q - A) + τ • (p - B) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
  calc ‖(1 - τ) • (q - A) + τ • (p - B)‖ ≤ ‖(1 - τ) • (q - A)‖ + ‖τ • (p - B)‖ := norm_add_le _ _
    _ = (1 - τ) * ‖q - A‖ + τ * ‖p - B‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hτ.1]
    _ ≤ (1 - τ) * κ + τ * κ :=
        add_le_add (mul_le_mul_of_nonneg_left hq h1) (mul_le_mul_of_nonneg_left hp hτ.1)
    _ = κ := by ring

/-- Harnack from an anchor within `κ`. -/
theorem weight_le_of_near {Cw κ : ℝ} (hCw : 0 ≤ Cw)
    (hH : ∀ z h : Phase d, w (z + h) ≤ Real.exp (Cw * ‖h‖) * w z) (hw0 : ∀ z, 0 ≤ w z)
    {y A : Phase d} (hy : ‖y - A‖ ≤ κ) : w y ≤ Real.exp (Cw * κ) * w A := by
  have := hH A (y - A)
  rw [add_sub_cancel] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left hy hCw)) (hw0 A))

/-- The Bochner integral of a nonnegative continuous function bounded through its lintegral. -/
theorem integral_le_of_lintegral_le {F : Phase d → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hFc : Continuous F)
    {c : ℝ} (hc : 0 ≤ c) (h : ∫⁻ z, ENNReal.ofReal (F z) ≤ ENNReal.ofReal c) :
    ∫ z, F z ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0)
    hFc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc h

/-- The free-shear anchor `S_t z = (x - t v, v)`; `shearWeight w t z = w (S_t z)`. -/
theorem shear_combo (z : Phase d) (t t' τ : ℝ) :
    (1 - τ) • ((z.1 - t • z.2, z.2) : Phase d) + τ • (z.1 - t' • z.2, z.2) =
      (z.1 - ((1 - τ) * t + τ * t') • z.2, z.2) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]; module
  · simp only [Prod.snd_add, Prod.smul_snd]; module

theorem scale_combo (z : Phase d) (t b τ : ℝ) :
    (1 - τ) • ((z.1 - t • z.2, z.2) : Phase d) + τ • (z.1 - t • (b • z.2), b • z.2) =
      ((velScale (1 - τ + τ * b) z).1 - t • (velScale (1 - τ + τ * b) z).2,
        (velScale (1 - τ + τ * b) z).2) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, velScale]; module
  · simp only [Prod.snd_add, Prod.smul_snd, velScale]; module

theorem norm_velScale_sub (a : ℝ) (z : Phase d) :
    ‖velScale a z - z‖ = |a - 1| * ‖z.2‖ := by
  have e : velScale a z - z = ((0 : Pos d), (a - 1) • z.2) := by
    refine Prod.ext ?_ ?_
    · simp [velScale]
    · simp [velScale, sub_smul]
  rw [e, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs]
  exact max_eq_right (by positivity)

/-- N3 (l.1087-1089): `‖√f_{t'} - √f_t‖₂ ≤ C |t' - t|` on `[0,T]`. -/
theorem hellinger_time_le (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T,
      ∫ z, (Real.sqrt (f t' z) - Real.sqrt (f t z)) ^ 2 ≤ C * (t' - t) ^ 2 := by
  obtain ⟨G, Cw, hG0, hCw0, hG, hH, hM⟩ := hell_constants hw hf₀
  obtain ⟨L, B, Ψ, Λ, κ, hΛ0, hκ0, -, -, -, hinv, hΨL, hfΨ, hdisp, hspeed⟩ :=
    flow_package hd hKreg hK hrange hw hf₀ hT0.le hsol
  have hwc : Continuous w := hw.2.1.continuous
  have hw0 : ∀ z, 0 ≤ w z := fun z => (hw.1 z).le
  set M := ∫⁻ y : Phase d, ENNReal.ofReal ((1 + ‖y.2‖ ^ 2) * w y) with hMdef
  set E := Real.exp (Cw * κ) with hE
  set Kc := (G / 2) ^ 2 * Λ ^ 2 * E with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨Kc * (2 + 2 * (2 * κ) ^ 2) * M.toReal, fun t ht t' ht' => ?_⟩
  have hc1 : ContDiff ℝ 1 f₀ := hf₀.2.1
  have hnn : ∀ z, 0 ≤ f₀ z := hf₀.1.1
  set H : ℝ → Phase d → ℝ := fun τ z =>
    Kc * (t' - t) ^ 2 * ((‖z.2‖ + 2 * κ) ^ 2 * shearWeight w ((1 - τ) * t + τ * t') z) with hHdef
  have hHm : Measurable fun x : Phase d × ℝ => H x.2 x.1 := by
    refine Continuous.measurable ?_
    simp only [hHdef, shearWeight]
    fun_prop
  have hpt : ∀ z, ∀ τ ∈ Ioc (0 : ℝ) 1,
      (G / 2) ^ 2 * ‖Ψ t' z - Ψ t z‖ ^ 2 * w (Ψ t z + τ • (Ψ t' z - Ψ t z)) ≤ H τ z := by
    intro z τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
    -- displacement
    set y := Ψ t z with hy
    have hy1 : Φ t y = z := (hinv t ht z).1
    have hy2 : Ψ t' (Φ t' y) = y := (hinv t' ht' y).2
    have hyv : ‖y.2‖ ≤ ‖z.2‖ + κ := by
      have h1 := (norm_snd_le (Ψ t z - (z.1 - t • z.2, z.2))).trans (hdisp t ht z)
      simp only [Prod.snd_sub] at h1
      have := norm_sub_norm_le y.2 z.2
      linarith
    have hpq : ‖Ψ t' z - Ψ t z‖ ≤ Λ * (|t - t'| * (‖z.2‖ + 2 * κ)) := by
      have h1 := hΨL t' ht' (Φ t y) (Φ t' y)
      have hs := hspeed t ht t' ht' y
      rw [hy1, hy2, dist_eq_norm, dist_eq_norm] at h1
      rw [hy1] at hs
      refine h1.trans (mul_le_mul_of_nonneg_left (hs.trans ?_) hΛ0)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    -- weight on the segment
    have hseg := norm_segment_sub_le hτ' (hdisp t ht z) (hdisp t' ht' z)
    rw [shear_combo] at hseg
    have hwγ := weight_le_of_near hCw0 hH hw0 hseg
    have hsw : w (z.1 - ((1 - τ) * t + τ * t') • z.2, z.2) =
        shearWeight w ((1 - τ) * t + τ * t') z := rfl
    rw [hsw] at hwγ
    have hsw0 : 0 ≤ shearWeight w ((1 - τ) * t + τ * t') z := hw0 _
    have hpq2 : ‖Ψ t' z - Ψ t z‖ ^ 2 ≤ Λ ^ 2 * (t' - t) ^ 2 * (‖z.2‖ + 2 * κ) ^ 2 := by
      have h0 : 0 ≤ ‖Ψ t' z - Ψ t z‖ := norm_nonneg _
      calc ‖Ψ t' z - Ψ t z‖ ^ 2 ≤ (Λ * (|t - t'| * (‖z.2‖ + 2 * κ))) ^ 2 :=
            pow_le_pow_left₀ h0 hpq 2
        _ = Λ ^ 2 * (t' - t) ^ 2 * (‖z.2‖ + 2 * κ) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs, ← sq_abs (t - t'), abs_sub_comm, sq_abs]; ring
    calc (G / 2) ^ 2 * ‖Ψ t' z - Ψ t z‖ ^ 2 * w (Ψ t z + τ • (Ψ t' z - Ψ t z))
        ≤ (G / 2) ^ 2 * (Λ ^ 2 * (t' - t) ^ 2 * (‖z.2‖ + 2 * κ) ^ 2) *
            (E * shearWeight w ((1 - τ) * t + τ * t') z) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpq2 (by positivity)) hwγ (hw0 _)
            (by positivity)
      _ = H τ z := by rw [hHdef, hKc]; ring
  have hB : ∀ τ ∈ Ioc (0 : ℝ) 1, ∫⁻ z, ENNReal.ofReal (H τ z) ≤
      ENNReal.ofReal (Kc * (t' - t) ^ 2) * (ENNReal.ofReal (2 + 2 * (2 * κ) ^ 2) * M) := by
    intro τ _
    simp_rw [hHdef]
    have e : ∀ z : Phase d, ENNReal.ofReal (Kc * (t' - t) ^ 2 *
        ((‖z.2‖ + 2 * κ) ^ 2 * shearWeight w ((1 - τ) * t + τ * t') z)) =
        ENNReal.ofReal (Kc * (t' - t) ^ 2) *
          ENNReal.ofReal ((‖z.2‖ + 2 * κ) ^ 2 * shearWeight w ((1 - τ) * t + τ * t') z) :=
      fun z => ENNReal.ofReal_mul (by positivity)
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact lintegral_sq_add_shearWeight_le hw _ _
  have key := lintegral_sq_sqrt_comp_le hc1 hnn hwc hw0 hG0 hG (Ψ t') (Ψ t) H hHm hpt hB
  have hfe : ∀ z, (Real.sqrt (f t' z) - Real.sqrt (f t z)) ^ 2 =
      (Real.sqrt (f₀ (Ψ t' z)) - Real.sqrt (f₀ (Ψ t z))) ^ 2 := fun z => by
    rw [hfΨ t ht z, hfΨ t' ht' z]
  have hcont : Continuous fun z => (Real.sqrt (f t' z) - Real.sqrt (f t z)) ^ 2 := by
    have h1 := (hsol.regular t' ht').1.continuous
    have h2 := (hsol.regular t ht).1.continuous
    fun_prop
  refine integral_le_of_lintegral_le (fun z => sq_nonneg _) hcont (by positivity) ?_
  simp_rw [hfe]
  refine key.trans (le_of_eq ?_)
  conv_lhs => rw [← ENNReal.ofReal_toReal hM]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Scalar bounds for `|a - 1| < 1/2`: `α = a^{-d/2}`. -/
theorem scale_consts {a : ℝ} (ha : |a - 1| < 1 / 2) :
    0 < a ∧ (a ^ d)⁻¹ ≤ 2 ^ d ∧ (a⁻¹ - 1) ^ 2 ≤ 4 * (a - 1) ^ 2 ∧ 2 / 3 ≤ a⁻¹ ∧
      (Real.sqrt ((a ^ d)⁻¹) - 1) ^ 2 ≤ (2 ^ d * d * (3 / 2) ^ (d - 1)) ^ 2 * (a - 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have ha0 : 0 < a := by linarith
  have hhalf : 1 / 2 ≤ a := by linarith
  have hinv2 : a⁻¹ ≤ 2 := by rw [inv_le_comm₀ ha0 (by norm_num)]; linarith
  have hpow : (a ^ d)⁻¹ ≤ 2 ^ d := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 ha0.le) hinv2 d
  refine ⟨ha0, hpow, ?_, ?_, ?_⟩
  · have e : a⁻¹ - 1 = a⁻¹ * (1 - a) := by field_simp
    rw [e, mul_pow]
    have : (a⁻¹) ^ 2 ≤ 4 := by nlinarith [inv_nonneg.2 ha0.le]
    nlinarith [sq_nonneg (1 - a), sq_nonneg (a - 1)]
  · rw [le_inv_comm₀ (by norm_num) ha0]; linarith
  · set α := Real.sqrt ((a ^ d)⁻¹)
    have hα0 : 0 ≤ α := Real.sqrt_nonneg _
    have hα2 : α ^ 2 = (a ^ d)⁻¹ := Real.sq_sqrt (by positivity)
    have hsq : (α - 1) ^ 2 ≤ (α ^ 2 - 1) ^ 2 := by
      have : (α ^ 2 - 1) ^ 2 - (α - 1) ^ 2 = (α - 1) ^ 2 * ((α + 1) ^ 2 - 1) := by ring
      nlinarith [sq_nonneg (α - 1), sq_nonneg α]
    have hgeo := abs_pow_sub_pow_le a 1 d
    rw [one_pow, abs_one] at hgeo
    have hmax : max |a| 1 ≤ 3 / 2 := max_le (by rw [abs_of_pos ha0]; linarith) (by norm_num)
    have hgeo' : |a ^ d - 1| ≤ |a - 1| * d * (3 / 2) ^ (d - 1) :=
      hgeo.trans (by gcongr)
    have he : α ^ 2 - 1 = (a ^ d)⁻¹ * (1 - a ^ d) := by
      rw [hα2]; field_simp
    have hb : |α ^ 2 - 1| ≤ 2 ^ d * d * (3 / 2) ^ (d - 1) * |a - 1| := by
      rw [he, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
      calc (a ^ d)⁻¹ * |a ^ d - 1| ≤ 2 ^ d * (|a - 1| * d * (3 / 2) ^ (d - 1)) :=
            mul_le_mul hpow hgeo' (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc (α - 1) ^ 2 ≤ (α ^ 2 - 1) ^ 2 := hsq
      _ = |α ^ 2 - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (2 ^ d * d * (3 / 2) ^ (d - 1) * |a - 1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := by rw [mul_pow, sq_abs]

/-- N2 (l.1081-1087): `‖√((D_a)_# f_t) - √f_t‖₂ ≤ C |a - 1|` for `a` near one, uniformly on `[0,T]`. -/
theorem hellinger_scaleDens_le (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ a : ℝ, |a - 1| < δ → ∀ t ∈ Icc (0 : ℝ) T,
      ∫ z, (Real.sqrt (scaleDens a (f t) z) - Real.sqrt (f t z)) ^ 2 ≤ C * (a - 1) ^ 2 := by
  obtain ⟨G, Cw, hG0, hCw0, hG, hH, hM⟩ := hell_constants hw hf₀
  obtain ⟨L, B, Ψ, Λ, κ, hΛ0, hκ0, -, -, -, hinv, hΨL, hfΨ, hdisp, -⟩ :=
    flow_package hd hKreg hK hrange hw hf₀ hT0.le hsol
  have hwc : Continuous w := hw.2.1.continuous
  have hw0 : ∀ z, 0 ≤ w z := fun z => (hw.1 z).le
  set M := ∫⁻ y : Phase d, ENNReal.ofReal ((1 + ‖y.2‖ ^ 2) * w y) with hMdef
  set E := Real.exp (Cw * κ) with hE
  set Kc := (G / 2) ^ 2 * Λ ^ 2 * E with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set K₁ : ℝ := 2 ^ d * d * (3 / 2) ^ (d - 1)
  set C₁ : ℝ := 2 * 2 ^ d * (Kc * 4 * ((3 / 2) ^ (d + 2) * M.toReal)) + 2 * K₁ ^ 2 with hC₁
  refine ⟨C₁, 1 / 2, by norm_num, fun a ha t ht => ?_⟩
  obtain ⟨ha0, hpow, hinvsq, hinv23, hαb⟩ := scale_consts (d := d) ha
  have hc1 : ContDiff ℝ 1 f₀ := hf₀.2.1
  have hnn : ∀ z, 0 ≤ f₀ z := hf₀.1.1
  have hΨc : Continuous (Ψ t) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ0⟩) fun z z' => ?_).continuous
    exact hΨL t ht z z'
  set P : Phase d → ℝ := fun z => Real.sqrt (f₀ (Ψ t (velScale a⁻¹ z))) with hP
  set Q : Phase d → ℝ := fun z => Real.sqrt (f₀ (Ψ t z)) with hQ
  set α := Real.sqrt ((a ^ d)⁻¹) with hα
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  -- (1) the `P - Q` part
  set H : ℝ → Phase d → ℝ := fun τ z =>
    Kc * (a⁻¹ - 1) ^ 2 * (‖z.2‖ ^ 2 * shearWeight w t (velScale (1 - τ + τ * a⁻¹) z)) with hHdef
  have hHm : Measurable fun x : Phase d × ℝ => H x.2 x.1 := by
    refine Continuous.measurable ?_
    simp only [hHdef, shearWeight, velScale]
    fun_prop
  have hpt : ∀ z, ∀ τ ∈ Ioc (0 : ℝ) 1,
      (G / 2) ^ 2 * ‖Ψ t (velScale a⁻¹ z) - Ψ t z‖ ^ 2 *
        w (Ψ t z + τ • (Ψ t (velScale a⁻¹ z) - Ψ t z)) ≤ H τ z := by
    intro z τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
    have hpq : ‖Ψ t (velScale a⁻¹ z) - Ψ t z‖ ≤ Λ * (|a⁻¹ - 1| * ‖z.2‖) := by
      have := hΨL t ht (velScale a⁻¹ z) z
      rwa [dist_eq_norm, dist_eq_norm, norm_velScale_sub] at this
    have hpq2 : ‖Ψ t (velScale a⁻¹ z) - Ψ t z‖ ^ 2 ≤ Λ ^ 2 * (a⁻¹ - 1) ^ 2 * ‖z.2‖ ^ 2 := by
      calc ‖Ψ t (velScale a⁻¹ z) - Ψ t z‖ ^ 2 ≤ (Λ * (|a⁻¹ - 1| * ‖z.2‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpq 2
        _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
    have hdp := hdisp t ht (velScale a⁻¹ z)
    have hseg := norm_segment_sub_le hτ' (hdisp t ht z) hdp
    have e : (1 - τ) • ((z.1 - t • z.2, z.2) : Phase d) +
        τ • ((velScale a⁻¹ z).1 - t • (velScale a⁻¹ z).2, (velScale a⁻¹ z).2) =
        ((velScale (1 - τ + τ * a⁻¹) z).1 - t • (velScale (1 - τ + τ * a⁻¹) z).2,
          (velScale (1 - τ + τ * a⁻¹) z).2) := scale_combo z t a⁻¹ τ
    rw [e] at hseg
    have hwγ := weight_le_of_near hCw0 hH hw0 hseg
    have hsw : w ((velScale (1 - τ + τ * a⁻¹) z).1 - t • (velScale (1 - τ + τ * a⁻¹) z).2,
        (velScale (1 - τ + τ * a⁻¹) z).2) =
        shearWeight w t (velScale (1 - τ + τ * a⁻¹) z) := rfl
    rw [hsw] at hwγ
    calc (G / 2) ^ 2 * ‖Ψ t (velScale a⁻¹ z) - Ψ t z‖ ^ 2 *
          w (Ψ t z + τ • (Ψ t (velScale a⁻¹ z) - Ψ t z))
        ≤ (G / 2) ^ 2 * (Λ ^ 2 * (a⁻¹ - 1) ^ 2 * ‖z.2‖ ^ 2) *
            (E * shearWeight w t (velScale (1 - τ + τ * a⁻¹) z)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpq2 (by positivity)) hwγ (hw0 _) (by positivity)
      _ = H τ z := by rw [hHdef, hKc]; ring
  have hB : ∀ τ ∈ Ioc (0 : ℝ) 1, ∫⁻ z, ENNReal.ofReal (H τ z) ≤
      ENNReal.ofReal (Kc * (a⁻¹ - 1) ^ 2) * (ENNReal.ofReal ((3 / 2) ^ (d + 2)) * M) := by
    intro τ hτ
    have hc : 2 / 3 ≤ 1 - τ + τ * a⁻¹ := by nlinarith [hτ.1, hτ.2]
    simp_rw [hHdef]
    have e : ∀ z : Phase d, ENNReal.ofReal (Kc * (a⁻¹ - 1) ^ 2 *
        (‖z.2‖ ^ 2 * shearWeight w t (velScale (1 - τ + τ * a⁻¹) z))) =
        ENNReal.ofReal (Kc * (a⁻¹ - 1) ^ 2) *
          ENNReal.ofReal (‖z.2‖ ^ 2 * shearWeight w t (velScale (1 - τ + τ * a⁻¹) z)) :=
      fun z => ENNReal.ofReal_mul (by positivity)
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact lintegral_sq_shearWeight_velScale_le hw t hc
  have hPQ := lintegral_sq_sqrt_comp_le hc1 hnn hwc hw0 hG0 hG (fun z => Ψ t (velScale a⁻¹ z))
    (Ψ t) H hHm hpt hB
  -- (2) the `Q` part: `∫ Q² = 1`
  have hQ2 : ∫⁻ z, ENNReal.ofReal (Q z ^ 2) = 1 := by
    have hprob := densMeas_isProbabilityMeasure_of_sol hf₀ hsol ht
    have h1 := hprob.measure_univ
    rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [← h1]
    refine lintegral_congr fun z => ?_
    rw [hQ, Real.sq_sqrt (hnn _), hfΨ t ht z]
  -- (3) assemble
  have hpt2 : ∀ z, (Real.sqrt (scaleDens a (f t) z) - Real.sqrt (f t z)) ^ 2 ≤
      2 * α ^ 2 * (P z - Q z) ^ 2 + 2 * (α - 1) ^ 2 * Q z ^ 2 := by
    intro z
    have e1 : Real.sqrt (scaleDens a (f t) z) = α * P z := by
      rw [scaleDens, Real.sqrt_mul (by positivity), hP]
      simp only
      rw [hfΨ t ht]
      rfl
    have e2 : Real.sqrt (f t z) = Q z := by rw [hQ, hfΨ t ht z]
    rw [e1, e2]
    nlinarith [sq_nonneg (α * (P z - Q z) - (α - 1) * Q z)]
  have hcont : Continuous fun z => (Real.sqrt (scaleDens a (f t) z) - Real.sqrt (f t z)) ^ 2 := by
    have h1 := (hsol.regular t ht).1.continuous
    unfold scaleDens
    fun_prop
  have hPc : Continuous P := by
    rw [hP]; have := hc1.continuous
    exact Real.continuous_sqrt.comp (this.comp (hΨc.comp (continuous_velScale _)))
  have hQc : Continuous Q := by
    rw [hQ]; exact Real.continuous_sqrt.comp (hc1.continuous.comp hΨc)
  refine integral_le_of_lintegral_le (fun z => sq_nonneg _) hcont (by positivity) ?_
  have hα2 : α ^ 2 = (a ^ d)⁻¹ := Real.sq_sqrt (by positivity)
  calc ∫⁻ z, ENNReal.ofReal ((Real.sqrt (scaleDens a (f t) z) - Real.sqrt (f t z)) ^ 2)
      ≤ ∫⁻ z, (ENNReal.ofReal (2 * α ^ 2) * ENNReal.ofReal ((P z - Q z) ^ 2) +
          ENNReal.ofReal (2 * (α - 1) ^ 2) * ENNReal.ofReal (Q z ^ 2)) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt2 z)
    _ = ENNReal.ofReal (2 * α ^ 2) * (∫⁻ z, ENNReal.ofReal ((P z - Q z) ^ 2)) +
          ENNReal.ofReal (2 * (α - 1) ^ 2) * (∫⁻ z, ENNReal.ofReal (Q z ^ 2)) := by
        have hm : Measurable fun z => ENNReal.ofReal (2 * α ^ 2) * ENNReal.ofReal ((P z - Q z) ^ 2) :=
          measurable_const.mul (ENNReal.measurable_ofReal.comp
            (((hPc.sub hQc).pow 2).measurable))
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * α ^ 2) * (ENNReal.ofReal (Kc * (a⁻¹ - 1) ^ 2) *
          (ENNReal.ofReal ((3 / 2) ^ (d + 2)) * M)) + ENNReal.ofReal (2 * (α - 1) ^ 2) * 1 := by
        rw [hQ2]; gcongr
    _ = ENNReal.ofReal (2 * α ^ 2 * (Kc * (a⁻¹ - 1) ^ 2 * ((3 / 2) ^ (d + 2) * M.toReal)) +
          2 * (α - 1) ^ 2) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hM]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_one,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (C₁ * (a - 1) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hα2, hC₁]
        have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
        have hX0 : 0 ≤ (3 / 2 : ℝ) ^ (d + 2) * M.toReal := by positivity
        have t1 : 2 * (a ^ d)⁻¹ * (Kc * (a⁻¹ - 1) ^ 2 * ((3 / 2) ^ (d + 2) * M.toReal)) ≤
            2 * 2 ^ d * (Kc * (4 * (a - 1) ^ 2) * ((3 / 2) ^ (d + 2) * M.toReal)) := by
          gcongr
        have t2 : 2 * (α - 1) ^ 2 ≤ 2 * (K₁ ^ 2 * (a - 1) ^ 2) := by gcongr
        nlinarith [t1, t2]

end KineticRiesz.Impl.LaneE.Criterion
