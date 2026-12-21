module

public import KineticRiesz.Impl.LaneI.X7gHLSStrongLrLayer

set_option autoImplicit false

/-!
# X7g IC.6.5c (part 3): the strong `L^r` bound for the centred maximal function

`maxFn_strong_lr`: for `1 ≤ d` and `1 < r`, there is `C > 0` with `∫ (M G)^r ≤ C ∫ G^r` for measurable
`G : Pos d → ℝ≥0∞`, where `M = RU1b.maxFn volume`. Route: truncation `min (M G) N`, the real layer cake
(part 2), the weak level bound (part 1), Tonelli, the one-level bound (part 2), and monotone convergence in `N`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set Metric
open scoped ENNReal

/-- The centred maximal function is measurable (its strict superlevel sets are open). -/
lemma measurable_maxFn {d : ℕ} (G : KineticRiesz.Pos d → ℝ≥0∞) :
    Measurable (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G) :=
  measurable_of_Ioi fun α =>
    (KineticRiesz.Impl.LaneI.RU1b.isOpen_lt_maxFn (μ := volume) G α).measurableSet

/-- `⨆_N min(a, N)^r = a^r` in `ℝ≥0∞` for `0 < r`. -/
lemma iSup_min_rpow (a : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ⨆ N : ℕ, (min a (N : ℝ≥0∞)) ^ r = a ^ r := by
  have hmono : Monotone (fun N : ℕ => min a (N : ℝ≥0∞)) :=
    fun N N' h => min_le_min_left _ (Nat.cast_le.2 h)
  have hsup : ⨆ N : ℕ, min a (N : ℝ≥0∞) = a := by
    refine le_antisymm (iSup_le fun N => min_le_left _ _) ?_
    by_cases ha : a = ⊤
    · subst ha
      have h1 : ⨆ N : ℕ, min (⊤ : ℝ≥0∞) (N : ℝ≥0∞) = ⨆ N : ℕ, (N : ℝ≥0∞) :=
        iSup_congr fun N => min_eq_right le_top
      rw [h1, ENNReal.iSup_natCast]
    · have hN : a ≤ ((⌈a.toReal⌉₊ : ℕ) : ℝ≥0∞) := by
        calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
          _ ≤ ENNReal.ofReal ((⌈a.toReal⌉₊ : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
          _ = ((⌈a.toReal⌉₊ : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
      exact le_iSup_of_le ⌈a.toReal⌉₊ (le_min le_rfl hN)
  have h1 : Filter.Tendsto (fun N : ℕ => min a (N : ℝ≥0∞)) Filter.atTop
      (nhds (⨆ N : ℕ, min a (N : ℝ≥0∞))) :=
    tendsto_atTop_iSup hmono
  rw [hsup] at h1
  have h2 : Filter.Tendsto (fun N : ℕ => (min a (N : ℝ≥0∞)) ^ r) Filter.atTop (nhds (a ^ r)) :=
    ((ENNReal.continuous_rpow_const (y := r)).tendsto a).comp h1
  have hmono' : Monotone (fun N : ℕ => (min a (N : ℝ≥0∞)) ^ r) :=
    fun N N' h => ENNReal.rpow_le_rpow (hmono h) hr.le
  have h3 : Filter.Tendsto (fun N : ℕ => (min a (N : ℝ≥0∞)) ^ r) Filter.atTop
      (nhds (⨆ N : ℕ, (min a (N : ℝ≥0∞)) ^ r)) :=
    tendsto_atTop_iSup hmono'
  exact tendsto_nhds_unique h3 h2

/-- Truncated layer cake, bounded by the Tonelli integrand (weak level bound of part 1). -/
lemma trunc_layer_le {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 1 < r) {G : KineticRiesz.Pos d → ℝ≥0∞}
    (hG : Measurable G) (N : ℕ) :
    ∫⁻ x, (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)) ^ r
      ≤ ∫⁻ t in Ioi (0:ℝ), ∫⁻ y, (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (r * t ^ (r - 1))
          * ((ENNReal.ofReal (t / 2))⁻¹ * (if ENNReal.ofReal (t / 2) < G y then G y else 0))) := by
  have hMm : Measurable (fun x => min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)) :=
    (measurable_maxFn G).min measurable_const
  have hfm : Measurable (fun x =>
      (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)).toReal) :=
    hMm.ennreal_toReal
  have hfnn : ∀ x, 0 ≤ (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)).toReal :=
    fun x => ENNReal.toReal_nonneg
  have hconv : ∀ x, (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)) ^ r
      = ENNReal.ofReal ((min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)).toReal ^ r) := by
    intro x
    have hne : min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
    rw [← ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg) (show (0:ℝ) ≤ r by linarith),
      ENNReal.ofReal_toReal hne]
  have hLHS : ∫⁻ x, (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)) ^ r
      = ∫⁻ x, ENNReal.ofReal ((min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)).toReal ^ r) :=
    lintegral_congr fun x => hconv x
  rw [hLHS, lintegral_rpow_eq_layer hr hfnn hfm]
  refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
  have ht0 : (0:ℝ) < t := ht
  have hset : volume {x : KineticRiesz.Pos d |
        t < (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)).toReal}
      ≤ volume {x : KineticRiesz.Pos d | ENNReal.ofReal t < KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x} := by
    apply measure_mono
    intro x hx
    have hx' : t < (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)).toReal := hx
    have hne : min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
    have h1 : ENNReal.ofReal t < min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞) :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hne).2 hx'
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hle := hset.trans (volume_maxFn_gt_le hd hG ht0)
  have hy : Measurable (fun y : KineticRiesz.Pos d =>
      if ENNReal.ofReal (t / 2) < G y then G y else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hG) hG measurable_const
  have hite : ∫⁻ y, (if ENNReal.ofReal (t / 2) < G y then G y else 0)
      = ∫⁻ y, indicator {y | ENNReal.ofReal (t / 2) < G y} G y :=
    lintegral_congr fun y => by
      by_cases h : ENNReal.ofReal (t / 2) < G y <;> simp [h]
  have hF : ∫⁻ y, (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (r * t ^ (r - 1))
          * ((ENNReal.ofReal (t / 2))⁻¹ * (if ENNReal.ofReal (t / 2) < G y then G y else 0)))
      = (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (r * t ^ (r - 1))
          * ((ENNReal.ofReal (t / 2))⁻¹ * ∫⁻ y, indicator {y | ENNReal.ofReal (t / 2) < G y} G y)) := by
    have hB : Measurable (fun y : KineticRiesz.Pos d =>
        (ENNReal.ofReal (t / 2))⁻¹ * (if ENNReal.ofReal (t / 2) < G y then G y else 0)) :=
      measurable_const.mul hy
    have hC : Measurable (fun y : KineticRiesz.Pos d =>
        ENNReal.ofReal (r * t ^ (r - 1)) * ((ENNReal.ofReal (t / 2))⁻¹
          * (if ENNReal.ofReal (t / 2) < G y then G y else 0))) :=
      measurable_const.mul hB
    rw [lintegral_const_mul _ hC, lintegral_const_mul _ hB, lintegral_const_mul _ hy, hite]
  rw [hF]
  calc _ ≤ (4 ^ d * (ENNReal.ofReal (t / 2))⁻¹ * ∫⁻ y, indicator {y | ENNReal.ofReal (t / 2) < G y} G y)
        * ENNReal.ofReal (r * t ^ (r - 1)) := by gcongr
    _ = (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (r * t ^ (r - 1))
          * ((ENNReal.ofReal (t / 2))⁻¹ * ∫⁻ y, indicator {y | ENNReal.ofReal (t / 2) < G y} G y)) := by
        ring

/-- Tonelli and the one-level bound: the truncated integral is at most `4^d C_r ∫ G^r`. -/
lemma trunc_le_const {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 1 < r) {G : KineticRiesz.Pos d → ℝ≥0∞}
    (hG : Measurable G) (N : ℕ) :
    ∫⁻ x, (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)) ^ r
      ≤ (4 : ℝ≥0∞) ^ d * ENNReal.ofReal (r * 2 ^ r / (r - 1)) * ∫⁻ y, G y ^ r := by
  refine (trunc_layer_le hd hr hG N).trans ?_
  have hmeas : Measurable (fun p : ℝ × KineticRiesz.Pos d => (4 : ℝ≥0∞) ^ d
      * (ENNReal.ofReal (r * p.1 ^ (r - 1))
          * ((ENNReal.ofReal (p.1 / 2))⁻¹
              * (if ENNReal.ofReal (p.1 / 2) < G p.2 then G p.2 else 0)))) := by
    have h1 : Measurable (fun p : ℝ × KineticRiesz.Pos d => ENNReal.ofReal (r * p.1 ^ (r - 1))) :=
      ((measurable_fst.pow_const (r - 1)).const_mul r).ennreal_ofReal
    have hof : Measurable (fun p : ℝ × KineticRiesz.Pos d => ENNReal.ofReal (p.1 / 2)) :=
      (measurable_fst.div_const 2).ennreal_ofReal
    have h2 : Measurable (fun p : ℝ × KineticRiesz.Pos d => (ENNReal.ofReal (p.1 / 2))⁻¹) :=
      hof.inv
    have h3 : Measurable (fun p : ℝ × KineticRiesz.Pos d =>
        if ENNReal.ofReal (p.1 / 2) < G p.2 then G p.2 else 0) :=
      Measurable.ite (measurableSet_lt hof (hG.comp measurable_snd)) (hG.comp measurable_snd)
        measurable_const
    exact measurable_const.mul (h1.mul (h2.mul h3))
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0:ℝ)))
    (ν := (volume : Measure (KineticRiesz.Pos d)))
    (f := fun (t : ℝ) (y : KineticRiesz.Pos d) => (4 : ℝ≥0∞) ^ d
      * (ENNReal.ofReal (r * t ^ (r - 1))
          * ((ENNReal.ofReal (t / 2))⁻¹ * (if ENNReal.ofReal (t / 2) < G y then G y else 0))))
    hmeas.aemeasurable
  rw [hswap]
  calc ∫⁻ y, ∫⁻ t in Ioi (0:ℝ), (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (r * t ^ (r - 1))
          * ((ENNReal.ofReal (t / 2))⁻¹ * (if ENNReal.ofReal (t / 2) < G y then G y else 0)))
        ≤ ∫⁻ y, (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (r * 2 ^ r / (r - 1)) * G y ^ r) := by
          refine lintegral_mono fun y => ?_
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num))]
          exact mul_le_mul_of_nonneg_left (level_weight_le hr (G y)) zero_le
    _ = (4 : ℝ≥0∞) ^ d * ENNReal.ofReal (r * 2 ^ r / (r - 1)) * ∫⁻ y, G y ^ r := by
          have hGr : Measurable (fun y : KineticRiesz.Pos d => G y ^ r) := hG.pow_const r
          have hKG : Measurable (fun y : KineticRiesz.Pos d =>
              ENNReal.ofReal (r * 2 ^ r / (r - 1)) * G y ^ r) := measurable_const.mul hGr
          rw [lintegral_const_mul _ hKG, lintegral_const_mul _ hGr]
          ring

/-- IC.6.5c: strong `L^r` bound for the centred maximal function on `Pos d` (`1 ≤ d`, `1 < r`). -/
theorem maxFn_strong_lr {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ G : KineticRiesz.Pos d → ℝ≥0∞, Measurable G →
      ∫⁻ x, (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ r
        ≤ ENNReal.ofReal C * ∫⁻ y, G y ^ r := by
  have hK : 0 < r * 2 ^ r / (r - 1) :=
    div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) r)) (by linarith)
  refine ⟨4 ^ d * (r * 2 ^ r / (r - 1)), mul_pos (by positivity) hK, fun G hG => ?_⟩
  have hC : ENNReal.ofReal (4 ^ d * (r * 2 ^ r / (r - 1)))
      = (4 : ℝ≥0∞) ^ d * ENNReal.ofReal (r * 2 ^ r / (r - 1)) := by
    rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 4 ^ d by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [hC]
  have hmono : Monotone (fun (N : ℕ) (x : KineticRiesz.Pos d) =>
      (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)) ^ r) := by
    intro N N' h x
    exact ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.2 h)) (by linarith)
  calc ∫⁻ x, (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ r
      = ∫⁻ x, ⨆ N : ℕ, (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)) ^ r :=
        lintegral_congr fun x => (iSup_min_rpow _ (show (0:ℝ) < r by linarith)).symm
    _ = ⨆ N : ℕ, ∫⁻ x, (min (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) (N : ℝ≥0∞)) ^ r :=
        lintegral_iSup (fun N => ((measurable_maxFn G).min measurable_const).pow_const r) hmono
    _ ≤ (4 : ℝ≥0∞) ^ d * ENNReal.ofReal (r * 2 ^ r / (r - 1)) * ∫⁻ y, G y ^ r :=
        iSup_le fun N => trunc_le_const hd hr hG N

end KineticRiesz.Impl.LaneI.X7gHLS
