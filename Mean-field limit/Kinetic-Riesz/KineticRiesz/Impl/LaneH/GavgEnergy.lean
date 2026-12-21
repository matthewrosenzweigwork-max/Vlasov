module

public import KineticRiesz.Impl.LaneH.Clouds
public import KineticRiesz.Impl.LaneD.FieldConv
public import KineticRiesz.Frozen.Shared.VlasovEnergyFinite
public import KineticRiesz.Frozen.Shared.vlasovEnergy
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# lem:gavg v3, node G11a: `VlasovEnergyFinite s f°` (author H)

Source l.7660-7663 (`f° = law(C, P + U₋)`, a density with compactly supported or exponentially decaying
factors) and l.7864-7908 (the energy of `f°` is the limit in eq:Eavg, so it is finite).

* `norm_Uminus_le`: `|U₋| ≤ M` on `tsupport G₀`, from the packet's velocity bound and the uniform limit;
* `secondMoment_lt_top`: `∫ |y|² p < ∞` for `p` of either kind;
* `kineticPart_fCirc_lt_top`, `interactionPos_fCirc_lt_top` (`0 < s < d`), `interactionNeg_lt_top` (`s > 0`);
* `vlasovEnergyFinite_fCirc`.

Consumers: the assembly (clause `VlasovEnergyFinite s (fCirc …)`) and G9 (kinetic truncation of `f°`).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology Set KineticRiesz KineticRiesz.LaneH
open scoped ENNReal

variable {d : ℕ}

/-- `|U₋| ≤ M` on the initial support: limit of the velocity bound `hM` (l.7786). -/
theorem norm_Uminus_le {G0 : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {Um : Phase d → Pos d}
    {M : ℝ} (hM : ∀ z ∈ tsupport G0, ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Um atBot (tsupport G0)) :
    ∀ z ∈ tsupport G0, ‖Um z‖ ≤ M := fun z hz =>
  le_of_tendsto' ((hUm.tendsto_at hz).norm) fun t => hM z hz t

theorem isProbabilityMeasure_densMeas {G0 : Phase d → ℝ} (hG0 : IsProbDensity G0) :
    IsProbabilityMeasure (densMeas G0) := by
  constructor
  unfold densMeas
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hG0.2.1 (ae_of_all _ hG0.1), hG0.2.2, ENNReal.ofReal_one]

/-- The velocity law `μ = law(U₋)` is carried by `closedBall 0 M`. -/
theorem map_compl_closedBall_eq_zero {G0 : Phase d → ℝ} (hG0m : Measurable G0)
    {Um : Phase d → Pos d} (hU : AEMeasurable Um (densMeas G0)) {M : ℝ}
    (hUM : ∀ w, G0 w ≠ 0 → ‖Um w‖ ≤ M) :
    (densMeas G0).map Um (Metric.closedBall 0 M)ᶜ = 0 := by
  rw [Measure.map_apply_of_aemeasurable hU Metric.isClosed_closedBall.measurableSet.compl]
  have hsub : Um ⁻¹' (Metric.closedBall 0 M)ᶜ ⊆ {w | G0 w = 0} := fun w hw => by
    by_contra h
    exact hw (by rw [mem_closedBall_zero_iff]; exact hUM w h)
  refine measure_mono_null hsub ?_
  unfold densMeas
  rw [withDensity_apply _ (measurableSet_eq_fun hG0m measurable_const)]
  refine (setLIntegral_congr_fun (measurableSet_eq_fun hG0m measurable_const)
    (fun w hw => by rw [show G0 w = 0 from hw, ENNReal.ofReal_zero])).trans ?_
  simp

/-- `|y|² e^{-⟨y⟩} ≤ e (d+3)! (1+|y|)^{-(d+1)}`. -/
theorem sq_mul_exp_le (y : Pos d) :
    ‖y‖ ^ 2 * Real.exp (-Real.sqrt (1 + ‖y‖ ^ 2)) ≤
      Real.exp 1 * (d + 3).factorial * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) := by
  set t : ℝ := 1 + ‖y‖ with ht
  have hy0 := norm_nonneg y
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hsq : ‖y‖ ≤ Real.sqrt (1 + ‖y‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have he : Real.exp (-Real.sqrt (1 + ‖y‖ ^ 2)) ≤ Real.exp 1 * Real.exp (-t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hf := Real.pow_div_factorial_le_exp t ht0.le (d + 3)
  have hfac : (0 : ℝ) < (d + 3).factorial := by exact_mod_cast Nat.factorial_pos _
  have hexp : Real.exp (-t) * t ^ (d + 3) ≤ (d + 3).factorial := by
    rw [div_le_iff₀ hfac] at hf
    rw [Real.exp_neg]
    calc (Real.exp t)⁻¹ * t ^ (d + 3) ≤ (Real.exp t)⁻¹ * (Real.exp t * (d + 3).factorial) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (d + 3).factorial := by field_simp
  have hw : (1 + ‖y‖) ^ (-((d : ℝ) + 1)) = (t ^ (d + 1))⁻¹ := by
    rw [← ht, Real.rpow_neg ht0.le, show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hw]
  have htd : 0 < t ^ (d + 1) := by positivity
  have hy2 : ‖y‖ ^ 2 ≤ t ^ 2 := by gcongr; linarith
  calc ‖y‖ ^ 2 * Real.exp (-Real.sqrt (1 + ‖y‖ ^ 2))
      ≤ t ^ 2 * (Real.exp 1 * Real.exp (-t)) :=
        mul_le_mul hy2 he (Real.exp_pos _).le (by positivity)
    _ = Real.exp 1 * (Real.exp (-t) * t ^ (d + 3)) * (t ^ (d + 1))⁻¹ := by
        field_simp; ring
    _ ≤ Real.exp 1 * (d + 3).factorial * (t ^ (d + 1))⁻¹ := by gcongr

/-- `∫ |y|² p(y) dy < ∞` for `p` of either kind. -/
theorem secondMoment_lt_top {positiveKind : Bool} {p : Pos d → ℝ} (hp : RadialKind positiveKind p) :
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * p y) < ⊤ := by
  cases positiveKind with
  | false =>
    have hle : ∀ y, ‖y‖ ^ 2 * p y ≤ p y := fun y => by
      by_cases hy : 1 ≤ ‖y‖
      · rw [hp.supp rfl y hy, mul_zero]
      · have h1 : ‖y‖ ^ 2 ≤ 1 := by
          have := norm_nonneg y
          nlinarith
        nlinarith [hp.1.1 y]
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hle y)).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hp.1.2.1 (ae_of_all _ hp.1.1)]
    exact ENNReal.ofReal_lt_top
  | true =>
    obtain ⟨κ, hκ⟩ := hp.2.2.2 rfl
    have hκ0 : 0 ≤ κ := by
      have h := hp.1.1 0
      rw [hκ] at h
      exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h
    have hint : Integrable (fun y : Pos d =>
        κ * (Real.exp 1 * (d + 3).factorial * (1 + ‖y‖) ^ (-((d : ℝ) + 1)))) :=
      ((integrable_one_add_norm (by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith)).const_mul
        _).const_mul _
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (?_ : ‖y‖ ^ 2 * p y ≤ _)).trans_lt
      (hint.lintegral_lt_top)
    rw [hκ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sq_mul_exp_le y) hκ0

/-- The velocity factor `J(v) = ∫ p(v - u) dμ(u)` of `f°` and its measurability. -/
theorem measurable_velFactor {p : Pos d → ℝ} (hpc : Continuous p) (μ : Measure (Pos d))
    [SFinite μ] : Measurable (fun v => ∫ u, p (v - u) ∂μ) :=
  ((hpc.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.integral_prod_right'
    (f := fun vu : Pos d × Pos d => p (vu.1 - vu.2))).measurable

theorem ofReal_velFactor_le {p : Pos d → ℝ} (hp : IsProbDens p) (μ : Measure (Pos d)) {w : Pos d → ℝ} (hw : ∀ v, 0 ≤ w v) (v : Pos d) :
    ENNReal.ofReal (w v * ∫ u, p (v - u) ∂μ) ≤ ∫⁻ u, ENNReal.ofReal (w v * p (v - u)) ∂μ := by
  rw [← integral_const_mul]
  by_cases hi : Integrable (fun u => w v * p (v - u)) μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u => mul_nonneg (hw v) (hp.1 _))).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

theorem rieszPotential_nonneg_of_pos {s : ℝ} (hs : 0 < s) (x : Pos d) : 0 ≤ rieszPotential s x := by
  unfold rieszPotential
  split_ifs with h
  · exact absurd h hs.ne'
  · exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le

/-- `H₋ = 0` for `s > 0`. -/
theorem interactionNeg_lt_top {s : ℝ} (hs : 0 < s) (f : Phase d → ℝ) : interactionNeg s f < ⊤ := by
  unfold interactionNeg
  have h0 : ∀ q : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (q.1 - q.2)) *
      spatialDensityL f q.1 * spatialDensityL f q.2 = 0 := fun q => by
    rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 (rieszPotential_nonneg_of_pos hs _)), zero_mul,
      zero_mul]
  simp only [h0, lintegral_zero, ENNReal.zero_lt_top]

section FCirc

variable {positiveKind : Bool} {c p : Pos d → ℝ} {G0 : Phase d → ℝ} {Um : Phase d → Pos d}

theorem lintegral_ofReal_shift {p : Pos d → ℝ} (hp : IsProbDens p) (u : Pos d) :
    ∫⁻ v, ENNReal.ofReal (p (v - u)) = 1 := by
  rw [lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (p y)) u,
    ← ofReal_integral_eq_lintegral_ofReal hp.2.1 (ae_of_all _ hp.1), hp.2.2, ENNReal.ofReal_one]

/-- `ρ_{f°}(x) ≤ c(x)` (lower integral). -/
theorem spatialDensityL_fCirc_le (hc0 : ∀ x, 0 ≤ c x) (hp : IsProbDens p) (hpc : Continuous p)
    (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z) (hU : AEMeasurable Um (densMeas G0))
    [IsProbabilityMeasure ((densMeas G0).map Um)] (x : Pos d) :
    spatialDensityL (fCirc c p G0 Um) x ≤ ENNReal.ofReal (c x) := by
  set μ := (densMeas G0).map Um
  unfold spatialDensityL
  simp only [fCirc_eq hG0m hG0nn hU hpc]
  calc ∫⁻ v, ENNReal.ofReal (c x * ∫ u, p (v - u) ∂μ)
      ≤ ∫⁻ v, ∫⁻ u, ENNReal.ofReal (c x * p (v - u)) ∂μ :=
        lintegral_mono fun v => ofReal_velFactor_le hp μ (w := fun _ => c x) (fun _ => hc0 x) v
    _ = ∫⁻ u, (∫⁻ v, ENNReal.ofReal (c x * p (v - u))) ∂μ :=
        lintegral_lintegral_swap (μ := volume) (ν := μ)
          (f := fun v u => ENNReal.ofReal (c x * p (v - u))) ((continuous_const.mul (hpc.comp
          (continuous_fst.sub continuous_snd))).measurable.ennreal_ofReal.aemeasurable)
    _ = ∫⁻ _u, ENNReal.ofReal (c x) ∂μ := by
        refine lintegral_congr fun u => ?_
        simp only [ENNReal.ofReal_mul (hc0 x)]
        rw [lintegral_const_mul (f := fun v => ENNReal.ofReal (p (v - u))) _
          (hpc.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal,
          lintegral_ofReal_shift hp u, mul_one]
    _ = ENNReal.ofReal (c x) := by simp

/-- `H₊(f°) < ∞` for `0 < s < d`. -/
theorem interactionPos_fCirc_lt_top (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (hc : RadialKind positiveKind c) (hp : RadialKind positiveKind p) (hG0m : Measurable G0)
    (hG0nn : ∀ z, 0 ≤ G0 z) (hU : AEMeasurable Um (densMeas G0))
    [IsProbabilityMeasure ((densMeas G0).map Um)] :
    interactionPos s (fCirc c p G0 Um) < ⊤ := by
  obtain ⟨Mc, hMc⟩ := hc.bdd
  have hc0 := hc.1.1
  have hcc := hc.continuous
  have hsd' : s - 1 + 1 < d := by linarith
  have hn := KineticRiesz.LaneA.integrable_nearOne hd hsd'
  set K : ℝ := (1 / s) * (Mc * (∫ y : Pos d, KineticRiesz.LaneA.nearOne (s - 1) y) + 1) with hK
  have hgm := KineticRiesz.Impl.LaneD.FieldConv.measurable_rieszPotential (d := d) s
  have hinner : ∀ x : Pos d, ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y) * c y) ≤
      ENNReal.ofReal K := fun x => by
    have hbi : Integrable (fun y => (1 / s) *
        (KineticRiesz.LaneA.nearOne (s - 1) (x - y) * Mc + c y)) :=
      (((hn.comp_sub_left x).mul_const Mc).add hc.1.2.1).const_mul _
    have hval : ∫ y, (1 / s) * (KineticRiesz.LaneA.nearOne (s - 1) (x - y) * Mc + c y) = K := by
      rw [integral_const_mul, integral_add ((hn.comp_sub_left x).mul_const Mc) hc.1.2.1,
        integral_mul_const, integral_sub_left_eq_self (fun y => KineticRiesz.LaneA.nearOne (s - 1) y)
          volume x, hc.1.2.2, hK]
      ring
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hbi (ae_of_all _ fun y => mul_nonneg
      (by positivity) (add_nonneg (mul_nonneg (KineticRiesz.LaneA.nearOne_nonneg _ _)
        ((hc0 y).trans (hMc y))) (hc0 y)))]
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    have hg := KineticRiesz.Impl.LaneD.FieldConv.abs_rieszPotential_le_bdd hs (x - y)
    have hn0 := KineticRiesz.LaneA.nearOne_nonneg (d := d) (s - 1) (x - y)
    have hcy := hc0 y
    have hcM := hMc y
    have hs1 : 0 ≤ 1 / s := by positivity
    calc rieszPotential s (x - y) * c y ≤ |rieszPotential s (x - y)| * c y :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hcy
      _ ≤ (1 / s) * (KineticRiesz.LaneA.nearOne (s - 1) (x - y) + 1) * c y :=
          mul_le_mul_of_nonneg_right hg hcy
      _ = (1 / s) * (KineticRiesz.LaneA.nearOne (s - 1) (x - y) * c y + c y) := by ring
      _ ≤ (1 / s) * (KineticRiesz.LaneA.nearOne (s - 1) (x - y) * Mc + c y) := by gcongr
  unfold interactionPos
  calc ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (q.1 - q.2)) *
        spatialDensityL (fCirc c p G0 Um) q.1 * spatialDensityL (fCirc c p G0 Um) q.2
      ≤ ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (c q.1) *
          ENNReal.ofReal (rieszPotential s (q.1 - q.2) * c q.2) := by
        refine lintegral_mono fun q => ?_
        rw [ENNReal.ofReal_mul (rieszPotential_nonneg_of_pos hs _)]
        calc ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * spatialDensityL (fCirc c p G0 Um) q.1 *
              spatialDensityL (fCirc c p G0 Um) q.2
            ≤ ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * ENNReal.ofReal (c q.1) *
                ENNReal.ofReal (c q.2) :=
              mul_le_mul' (mul_le_mul' le_rfl (spatialDensityL_fCirc_le hc0 hp.1 hp.continuous
                hG0m hG0nn hU _)) (spatialDensityL_fCirc_le hc0 hp.1 hp.continuous hG0m hG0nn hU _)
          _ = _ := by ring
    _ = ∫⁻ x, ENNReal.ofReal (c x) * ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y) * c y) := by
        have hmeas : AEMeasurable (fun q : Pos d × Pos d => ENNReal.ofReal (c q.1) *
            ENNReal.ofReal (rieszPotential s (q.1 - q.2) * c q.2))
            ((volume : Measure (Pos d)).prod volume) :=
          ((hcc.comp continuous_fst).measurable.ennreal_ofReal.mul
            (((hgm.comp (measurable_fst.sub measurable_snd)).mul
              (hcc.comp continuous_snd).measurable).ennreal_ofReal)).aemeasurable
        rw [show (volume : Measure (Pos d × Pos d)) = (volume : Measure (Pos d)).prod volume from rfl,
          lintegral_prod _ hmeas]
        refine lintegral_congr fun x => ?_
        dsimp only
        rw [lintegral_const_mul (f := fun y => ENNReal.ofReal (rieszPotential s (x - y) * c y)) _ ((hgm.comp (measurable_const.sub measurable_id)).mul
          hcc.measurable).ennreal_ofReal]
    _ ≤ ∫⁻ x, ENNReal.ofReal (c x) * ENNReal.ofReal K :=
        lintegral_mono fun x => mul_le_mul' le_rfl (hinner x)
    _ = ENNReal.ofReal K := by
        rw [lintegral_mul_const _ hcc.measurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hc.1.2.1 (ae_of_all _ hc0), hc.1.2.2,
          ENNReal.ofReal_one, one_mul]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- `∫ |v|² f° < ∞` when `law(U₋)` is carried by `closedBall 0 M`. -/
theorem kineticPart_fCirc_lt_top (hc : RadialKind positiveKind c) (hp : RadialKind positiveKind p)
    (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z) (hU : AEMeasurable Um (densMeas G0))
    [IsProbabilityMeasure ((densMeas G0).map Um)] {M : ℝ}
    (hμM : (densMeas G0).map Um (Metric.closedBall 0 M)ᶜ = 0) :
    kineticPart (fCirc c p G0 Um) < ⊤ := by
  set μ := (densMeas G0).map Um with hμ
  have hc0 := hc.1.1
  have hpc := hp.continuous
  have hp0 := hp.1.1
  set J : Pos d → ℝ := fun v => ∫ u, p (v - u) ∂μ with hJ
  have hJm : Measurable J := measurable_velFactor hpc μ
  set m2 : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * p y) with hm2
  have hm2t : m2 < ⊤ := secondMoment_lt_top hp
  set K : ℝ≥0∞ := 2 * m2 + ENNReal.ofReal (2 * M ^ 2) with hK
  have hKt : K < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hm2t, ENNReal.ofReal_lt_top⟩
  have hae : ∀ᵐ u ∂μ, u ∈ Metric.closedBall (0 : Pos d) M := by
    rw [ae_iff]
    convert hμM using 2
  have hu : ∀ u ∈ Metric.closedBall (0 : Pos d) M,
      ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2 * p (v - u)) ≤ K := fun u hu => by
    rw [mem_closedBall_zero_iff] at hu
    have hpt : ∀ v, ENNReal.ofReal (‖v‖ ^ 2 * p (v - u)) ≤
        2 * ENNReal.ofReal (‖v - u‖ ^ 2 * p (v - u)) + ENNReal.ofReal (2 * M ^ 2) *
          ENNReal.ofReal (p (v - u)) := fun v => by
      have hq := hp0 (v - u)
      have hn : ‖v‖ ≤ ‖v - u‖ + M := by
        calc ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
          _ ≤ ‖v - u‖ + M := by linarith
      have hsq : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * M ^ 2 := by
        have h0 := norm_nonneg v
        nlinarith [sq_nonneg (‖v - u‖ - M)]
      calc ENNReal.ofReal (‖v‖ ^ 2 * p (v - u))
          ≤ ENNReal.ofReal (2 * (‖v - u‖ ^ 2 * p (v - u)) + 2 * M ^ 2 * p (v - u)) :=
            ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * M ^ 2), ENNReal.ofReal_ofNat]
    have hpm : Measurable p := hpc.measurable
    have hm1 : Measurable fun v => ENNReal.ofReal (‖v - u‖ ^ 2 * p (v - u)) := by fun_prop
    have hm2 : Measurable fun v => ENNReal.ofReal (p (v - u)) := by fun_prop
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul 2 hm1,
      lintegral_const_mul _ hm2,
      lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (‖y‖ ^ 2 * p y)) u,
      lintegral_ofReal_shift hp.1 u, mul_one]
  have hpm : Measurable p := hpc.measurable
  have hcm : Measurable c := hc.continuous.measurable
  unfold kineticPart
  have hpt : ∀ z : Phase d, ENNReal.ofReal (‖z.2‖ ^ 2 * fCirc c p G0 Um z) =
      ENNReal.ofReal (c z.1) * ENNReal.ofReal (‖z.2‖ ^ 2 * J z.2) := fun z => by
    rw [fCirc_eq hG0m hG0nn hU hpc, ← ENNReal.ofReal_mul (hc0 _)]
    congr 1
    simp only [hJ]
    ring
  have hg : Measurable fun v => ENNReal.ofReal (‖v‖ ^ 2 * J v) := by fun_prop
  rw [lintegral_congr hpt,
    show (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume from rfl,
    lintegral_prod_mul hcm.ennreal_ofReal.aemeasurable hg.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal hc.1.2.1 (ae_of_all _ hc0), hc.1.2.2, ENNReal.ofReal_one,
    one_mul]
  have hsw : Measurable (Function.uncurry fun v u : Pos d => ENNReal.ofReal (‖v‖ ^ 2 * p (v - u))) := by
    unfold Function.uncurry
    fun_prop
  calc ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2 * J v)
      ≤ ∫⁻ v, ∫⁻ u, ENNReal.ofReal (‖v‖ ^ 2 * p (v - u)) ∂μ :=
        lintegral_mono fun v => ofReal_velFactor_le hp.1 μ (w := fun v => ‖v‖ ^ 2)
          (fun v => by positivity) v
    _ = ∫⁻ u, (∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2 * p (v - u))) ∂μ :=
        lintegral_lintegral_swap (μ := volume) (ν := μ)
          (f := fun v u => ENNReal.ofReal (‖v‖ ^ 2 * p (v - u))) hsw.aemeasurable
    _ ≤ ∫⁻ _u, K ∂μ := lintegral_mono_ae (hae.mono fun u hu' => hu u hu')
    _ = K := by simp
    _ < ⊤ := hKt

/-- **G11a.** `VlasovEnergyFinite s f°` for `0 < s < d`. -/
theorem vlasovEnergyFinite_fCirc (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (hc : RadialKind positiveKind c) (hp : RadialKind positiveKind p) (hG0 : IsProbDensity G0)
    (hG0m : Measurable G0) (hU : AEMeasurable Um (densMeas G0)) {M : ℝ}
    (hUM : ∀ w, G0 w ≠ 0 → ‖Um w‖ ≤ M) :
    VlasovEnergyFinite s (fCirc c p G0 Um) := by
  have := isProbabilityMeasure_densMeas hG0
  have : IsProbabilityMeasure ((densMeas G0).map Um) := (Measure.isProbabilityMeasure_map_iff hU).2 inferInstance
  exact ⟨kineticPart_fCirc_lt_top hc hp hG0m hG0.1 hU (map_compl_closedBall_eq_zero hG0m hU hUM),
    interactionPos_fCirc_lt_top hd hs hsd hc hp hG0m hG0.1 hU, interactionNeg_lt_top hs _⟩

/-- The bound `hUM` from the packet clauses `hM`, `hUm` of the anchor. -/
theorem norm_Uminus_le_of_ne_zero {G0 : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Um : Phase d → Pos d} {M : ℝ} (hM : ∀ z ∈ tsupport G0, ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Um atBot (tsupport G0)) :
    ∀ w, G0 w ≠ 0 → ‖Um w‖ ≤ M := fun w hw =>
  norm_Uminus_le hM hUm w (subset_tsupport _ hw)

end FCirc

end KineticRiesz.Impl.LaneH
