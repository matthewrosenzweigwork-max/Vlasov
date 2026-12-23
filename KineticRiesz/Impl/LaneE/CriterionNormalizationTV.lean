module

public import KineticRiesz.Impl.LaneE.CriterionNormalizationHell
public import KineticRiesz.Impl.LaneE.CriterionHellinger

/-!
# prop:criterion #normalization: N4 (l.1094-1099)

`‖((D_{1/b})_# f₀)^{⊗N} - P_0‖_TV + sup_{t ≤ T} ‖((D_b)_# f_{bt})^{⊗N} - P_t‖_TV ≤ C_T N^{-1/2}`,
from H2 (`TV ≤ 2√N ‖√g - √h‖₂`), N2, N3 and `1 - b_N ≤ 1/N`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

theorem normB_bounds {N : ℕ} (hN : 2 ≤ N) :
    1 / 2 ≤ normB N ∧ normB N ≤ 1 ∧ 1 - normB N ≤ 1 / N := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq := normB_sq (N := N) (by omega)
  have hb0 := (normB_pos hN).le
  have hb1 := normB_le_one N
  have e : 1 - normB N ^ 2 = 1 / N := by rw [hsq]; field_simp; ring
  refine ⟨?_, hb1, ?_⟩
  · have : (1 : ℝ) / 4 ≤ normB N ^ 2 := by
      rw [hsq, le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · rw [← e]; nlinarith

/-- A continuous nonnegative density of a probability measure is a probability density. -/
theorem isProbDensity_of_continuous {g : Phase d → ℝ} (hc : Continuous g) (h0 : ∀ z, 0 ≤ g z)
    (h1 : IsProbabilityMeasure (densMeas g)) : IsProbDensity g := by
  have hu := h1.measure_univ
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hint : Integrable g := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0), hu]
    exact ENNReal.one_lt_top
  refine ⟨h0, hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hc.aestronglyMeasurable,
    hu, ENNReal.toReal_one]

theorem isProbDensity_scaleDens {g : Phase d → ℝ} (hg : IsProbDensity g) (hc : Continuous g)
    {a : ℝ} (ha : 0 < a) : IsProbDensity (scaleDens a g) := by
  have := hell_densMeas_isProb hg
  refine isProbDensity_of_continuous ?_ (fun z => mul_nonneg (by positivity) (hg.1 _)) ?_
  · unfold scaleDens; fun_prop
  · rw [← map_velScale_densMeas ha]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_velScale a).aemeasurable).2 this

/-- `TV ≤ 2 √N √(C ε²)`-type bounds tend to zero. -/
theorem tendsto_ofReal_div_sqrt (c : ℝ) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (c / Real.sqrt N)) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have := h.const_mul c
  simpa [div_eq_mul_inv, Function.comp_def] using this

/-- `2 √N · c · (2/N) ≤ 4 c / √N`. -/
theorem two_sqrt_mul_le {N : ℕ} (hN : 1 ≤ N) {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hxN : x ≤ 2 / N) : 2 * Real.sqrt N * (c * x) ≤ 4 * c / Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  rw [le_div_iff₀ hs]
  have : x * N ≤ 2 := by rwa [le_div_iff₀ hN0] at hxN
  calc 2 * Real.sqrt N * (c * x) * Real.sqrt N = 2 * c * (x * (Real.sqrt N * Real.sqrt N)) := by
        ring
    _ = 2 * c * (x * N) := by rw [hss]
    _ ≤ 2 * c * 2 := by gcongr
    _ = 4 * c := by ring

/-- From a Hellinger bound `∫ (√g - √h)² ≤ C x²` to `TV ≤ 2 √N √C |x|`. -/
theorem etvDist_le_of_hellinger {g h : Phase d → ℝ} (hg : IsProbDensity g) (hh : IsProbDensity h)
    (N : ℕ) {C x : ℝ} (hC : ∫ z, (Real.sqrt (g z) - Real.sqrt (h z)) ^ 2 ≤ C * x ^ 2) :
    etvDist (prodLaw g N) (prodLaw h N) ≤
      ENNReal.ofReal (2 * Real.sqrt N * (Real.sqrt (max C 0) * |x|)) := by
  refine (etvDist_prodLaw_le hg hh N).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  calc Real.sqrt (∫ z, (Real.sqrt (g z) - Real.sqrt (h z)) ^ 2)
      ≤ Real.sqrt (max C 0 * x ^ 2) :=
        Real.sqrt_le_sqrt (hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    _ = Real.sqrt (max C 0) * |x| := by
        rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq_eq_abs]

/-- N4 (l.1094-1099): both TV distances are `O(N^{-1/2})`, hence tend to zero. -/
theorem tendsto_etvDist_normB (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    Tendsto (fun N => etvDist (prodLaw (scaleDens (normB N)⁻¹ f₀) N) (prodLaw f₀ N)) atTop (𝓝 0) ∧
    Tendsto (fun N => ⨆ t : Icc (0 : ℝ) T,
      etvDist (prodLaw (scaleDens (normB N) (f (normB N * t))) N) (prodLaw (f t) N)) atTop (𝓝 0) := by
  obtain ⟨C2, δ, hδ, hN2⟩ :=
    hellinger_scaleDens_le hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT f Φ hsol
  obtain ⟨C3, hN3⟩ := hellinger_time_le hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT f Φ hsol
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT0.le⟩
  have hf0 := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.f_zero_eq hf₀ hsol hT0.le
  have hft : ∀ t ∈ Icc (0 : ℝ) T, IsProbDensity (f t) := fun t ht =>
    isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht)
      (densMeas_isProbabilityMeasure_of_sol hf₀ hsol ht)
  have hfc : ∀ t ∈ Icc (0 : ℝ) T, Continuous (f t) := fun t ht => (hsol.regular t ht).1.continuous
  -- eventually `N ≥ 2` and `2/N < δ`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ (2 : ℝ) / N < δ := by
    filter_upwards [eventually_ge_atTop (max 2 (N₀ + 1))] with N hN
    refine ⟨le_of_max_le_left hN, ?_⟩
    have hN' : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast le_of_max_le_right hN
    have hNpos : (0 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) N₀]
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN₀
    nlinarith [mul_le_mul_of_nonneg_right hN' hδ.le]
  set c2 := Real.sqrt (max C2 0)
  set c3 := Real.sqrt (max C3 0)
  have hc2 : 0 ≤ c2 := Real.sqrt_nonneg _
  have hc3 : 0 ≤ c3 := Real.sqrt_nonneg _
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_ofReal_div_sqrt (4 * c2)) (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev] with N ⟨hN, hNδ⟩
    obtain ⟨hb12, hb1, hbN⟩ := normB_bounds hN
    have hb0 : 0 < normB N := normB_pos hN
    have hx : |(normB N)⁻¹ - 1| ≤ 2 / N := by
      rw [abs_of_nonneg (by rw [sub_nonneg, one_le_inv₀ hb0]; exact hb1)]
      have e : (normB N)⁻¹ - 1 = (1 - normB N) / normB N := by field_simp
      rw [e, div_le_iff₀ hb0]
      have h2 : (2 : ℝ) / N * (1 / 2) ≤ 2 / N * normB N := by
        gcongr
      have h3 : (2 : ℝ) / N * (1 / 2) = 1 / N := by ring
      linarith
    have hH := hN2 (normB N)⁻¹ (hx.trans_lt hNδ) 0 h0T
    rw [hf0] at hH
    refine (etvDist_le_of_hellinger (isProbDensity_scaleDens hf₀.1 hf₀.2.1.continuous
      (inv_pos.2 hb0)) hf₀.1 N hH).trans (ENNReal.ofReal_le_ofReal ?_)
    exact two_sqrt_mul_le (by omega) hc2 (abs_nonneg _) hx
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_ofReal_div_sqrt (4 * c2 + 4 * (c3 * T))) (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev] with N ⟨hN, hNδ⟩
    obtain ⟨hb12, hb1, hbN⟩ := normB_bounds hN
    have hb0 : 0 < normB N := normB_pos hN
    refine iSup_le fun t => ?_
    have ht := t.2
    have hbt : normB N * t ∈ Icc (0 : ℝ) T :=
      ⟨mul_nonneg hb0.le ht.1, (mul_le_of_le_one_left ht.1 hb1).trans ht.2⟩
    have hx : |normB N - 1| ≤ 2 / N := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have : (1 : ℝ) / N ≤ 2 / N := by gcongr; norm_num
      linarith
    have hH2 := hN2 (normB N) (hx.trans_lt hNδ) _ hbt
    have hH3 := hN3 t ht _ hbt
    have t1 := etvDist_le_of_hellinger (isProbDensity_scaleDens (hft _ hbt) (hfc _ hbt) hb0)
      (hft _ hbt) N hH2
    have t2 := etvDist_le_of_hellinger (hft _ hbt) (hft _ ht) N hH3
    refine (etvDist_triangle _ (prodLaw (f (normB N * t)) N) _).trans ((add_le_add t1 t2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx3 : |normB N * t - t| ≤ T * (2 / N) := by
      have e : normB N * (t : ℝ) - t = -((1 - normB N) * t) := by ring
      rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) ht.1), mul_comm]
      exact mul_le_mul ht.2 (hbN.trans (by gcongr; norm_num)) (by linarith) hT0.le
    have a1 := two_sqrt_mul_le (by omega) hc2 (abs_nonneg _) hx
    have a2 : 2 * Real.sqrt N * (c3 * |normB N * t - t|) ≤ 4 * (c3 * T) / Real.sqrt N := by
      have := two_sqrt_mul_le (N := N) (c := c3 * T) (x := 2 / N) (by omega) (by positivity)
        (by positivity) le_rfl
      calc 2 * Real.sqrt N * (c3 * |normB N * t - t|)
          ≤ 2 * Real.sqrt N * (c3 * (T * (2 / N))) := by gcongr
        _ = 2 * Real.sqrt N * (c3 * T * (2 / N)) := by ring
        _ ≤ _ := this
    rw [add_div]
    linarith

end KineticRiesz.Impl.LaneE.Criterion
