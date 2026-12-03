import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaLimitMass

/-!
# Removal of the local regularization: density and `L^q` bound off the diagonals
(`hier_zeta_limit`, ordinary branch; the corresponding source passage)

Source (the corresponding source passage): "For `w = 1` the limiting marginal has the same norm bound. Indeed, on compacts off
the retained diagonals the weights agree for small `ζ`, weak compactness in `L^q` identifies the
density with the weak limit of the actual marginals, and exhaustion gives the global bound. There
is zero limiting mass on diagonals."

Measure-theoretic core (no abstract `L^q` duality theory is used):
* `lintegral_rpow_le_of_dual`: testing against the explicit truncations `(g ∧ M)^{q-1} 1_{S_M}`
  and Fatou recover `∫ g^q ≤ A^q` from `∫ F g ≤ A ‖F‖_{q'}`.
* `exists_density_of_dual_bound`: a weighted bound `∫ F P dμ ≤ A ‖F‖_{q'}` on the pieces `K_n`
  (with `P > 0` there and `μ(⋃ K_n)ᶜ = 0`) gives, BEFORE any Radon–Nikodym step, the absolute
  continuity `μ ≪ Leb` (test `F = 1_S`: `∫_S P dμ ≤ A Leb(S)^{1/q'}`); then `μ = H dZ`, and
  `‖P H‖_q ≤ A`.
* `offDiagPiece k j`: `‖Z‖ ≤ j` and retained separations `≥ 1/(j+1)` (compact, exhausting the
  complement of the retained diagonals).
* `retWeight_zeta_eq_local`: the POTENTIAL half of the kernel split (`g * ψ_ζ = g` for
  `|x| > ζ`, `potentialSmooth_eq_of_gt`) makes `P_k^{ζ} = P_k` (exact `g_L`) on a piece once
  `ζ < 1/(j+1)`.
* `zeta_dual_bound_offDiag`: bounded convergence `ζₙ → 0`, weight agreement and Hölder give the
  duality bound on each piece.
* `exists_density_of_zeta_limit`: assembly (zero diagonal mass as a hypothesis on `X`).
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

/-- Truncation identity `x^{q-1} x = x^q` for finite `x` and `q > 1`. -/
theorem ennreal_rpow_sub_one_mul_self {x : ℝ≥0∞} (hx : x ≠ ⊤) {q : ℝ} (hq : 1 < q) :
    x ^ (q - 1) * x = x ^ q := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < q)]
  · conv_lhs => rhs; rw [← ENNReal.rpow_one x]
    rw [← ENNReal.rpow_add _ _ h0 hx]; ring_nf

/-- **`L^q` bound by testing truncations, `ℝ≥0∞` form.** If `∫⁻ F g ≤ A ‖F‖_{q'}` for every measurable
`F ≥ 0` (`q' = q/(q-1)`), and the space is exhausted by sets of finite measure, then
`∫⁻ g^q ≤ A^q`. -/
theorem lintegral_rpow_le_of_dual {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} (hg : Measurable g) {q : ℝ} (hq : 1 < q) {A : ℝ≥0∞}
    {S : ℕ → Set α} (hSm : ∀ n, MeasurableSet (S n)) (hSμ : ∀ n, μ (S n) ≠ ⊤)
    (hSmono : Monotone S) (hSU : ∀ x, ∃ n, x ∈ S n)
    (hdual : ∀ F : α → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x * g x ∂μ ≤ A * (∫⁻ x, F x ^ (q / (q - 1)) ∂μ) ^ ((q - 1) / q)) :
    ∫⁻ x, g x ^ q ∂μ ≤ A ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set gM : ℕ → α → ℝ≥0∞ := fun n => (S n).indicator fun x => min (g x) n with hgM
  have hgMm : ∀ n, Measurable (gM n) := fun n =>
    (hg.min measurable_const).indicator (hSm n)
  have hgMle : ∀ n x, gM n x ≤ n := fun n x => by
    simp only [hgM, indicator]; split_ifs
    · exact min_le_right _ _
    · exact zero_le
  have hgMg : ∀ n x, gM n x ≤ g x := fun n x => by
    simp only [hgM, indicator]; split_ifs
    · exact min_le_left _ _
    · exact zero_le
  -- each truncation obeys the bound
  have hstep : ∀ n, ∫⁻ x, gM n x ^ q ∂μ ≤ A ^ q := by
    intro n
    set I := ∫⁻ x, gM n x ^ q ∂μ with hI
    have hIfin : I ≠ ⊤ := by
      have : I ≤ ∫⁻ x, (S n).indicator (fun _ => (n : ℝ≥0∞) ^ q) x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ S n
        · rw [indicator_of_mem hx]
          exact ENNReal.rpow_le_rpow (hgMle n x) hq0.le
        · simp [hgM, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq0]
      refine ne_top_of_le_ne_top ?_ this
      rw [lintegral_indicator_const (hSm n)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp)) (hSμ n)
    have hfin : ∀ x, gM n x ≠ ⊤ := fun x => ne_top_of_le_ne_top (by simp) (hgMle n x)
    have h1 : I ≤ ∫⁻ x, gM n x ^ (q - 1) * g x ∂μ := by
      refine lintegral_mono fun x => ?_
      rw [← ennreal_rpow_sub_one_mul_self (hfin x) hq]
      exact mul_le_mul_right (hgMg n x) _
    have h2 : ∫⁻ x, (gM n x ^ (q - 1)) ^ (q / (q - 1)) ∂μ = I := by
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.rpow_mul]; congr 1; field_simp
    have h3 := h1.trans (hdual _ ((hgMm n).pow_const _))
    rw [h2] at h3
    rcases eq_or_ne I 0 with h0 | h0
    · rw [h0]; exact zero_le
    have hsplit : I = I ^ (1 / q) * I ^ ((q - 1) / q) := by
      rw [← ENNReal.rpow_add _ _ h0 hIfin]
      have : 1 / q + (q - 1) / q = 1 := by field_simp; ring
      rw [this, ENNReal.rpow_one]
    have hX0 : I ^ ((q - 1) / q) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, h0, hIfin]
    have hXt : I ^ ((q - 1) / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin
    have h4 : I ^ (1 / q) ≤ A := by
      nth_rewrite 1 [hsplit] at h3
      exact (ENNReal.mul_le_mul_iff_left hX0 hXt).1 h3
    calc I = (I ^ (1 / q)) ^ q := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ A ^ q := ENNReal.rpow_le_rpow h4 hq0.le
  -- Fatou
  have hlim : ∀ x, Tendsto (fun n => gM n x ^ q) atTop (𝓝 (g x ^ q)) := by
    intro x
    obtain ⟨n₀, hn₀⟩ := hSU x
    have ht : Tendsto (fun n : ℕ => min (g x) (n : ℝ≥0∞)) atTop (𝓝 (g x)) := by
      have := (tendsto_const_nhds (x := g x)).min ENNReal.tendsto_nat_nhds_top
      simpa using this
    have ht' : Tendsto (fun n => gM n x) atTop (𝓝 (g x)) := by
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      simp only [hgM, indicator_of_mem (hSmono hn hn₀)]
    exact (ENNReal.continuous_rpow_const.tendsto _).comp ht'
  calc ∫⁻ x, g x ^ q ∂μ = ∫⁻ x, liminf (fun n => gM n x ^ q) atTop ∂μ :=
        lintegral_congr fun x => ((hlim x).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, gM n x ^ q ∂μ) atTop :=
        lintegral_liminf_le fun n => (hgMm n).pow_const _
    _ ≤ A ^ q := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hstep n)


/-- **Absolute continuity and `L^q` density from an off-diagonal duality bound.** Let `μ` be a
finite measure carried by `⋃ₙ Kₙ` (monotone), on which the weight `Pw` is positive. If every
bounded measurable `F ≥ 0` vanishing off some `Kₙ` satisfies `∫ F Pw dμ ≤ A ‖F‖_{L^{q'}(ν)}`,
then `μ = H ν` with `‖Pw H‖_{L^q(ν)} ≤ A`. -/
theorem exists_density_of_dual_bound {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [SigmaFinite ν] {Pw : α → ℝ} (hPm : Measurable Pw) {q : ℝ} (hq : 1 < q)
    {A : ℝ} (hA : 0 ≤ A) {K : ℕ → Set α} (hKm : ∀ n, MeasurableSet (K n)) (hKmono : Monotone K)
    (hKpos : ∀ n, ∀ x ∈ K n, 0 < Pw x) (hKfull : μ (⋃ n, K n)ᶜ = 0)
    {S : ℕ → Set α} (hSm : ∀ n, MeasurableSet (S n)) (hSν : ∀ n, ν (S n) ≠ ⊤)
    (hSmono : Monotone S) (hSU : ∀ x, ∃ n, x ∈ S n)
    (hdual : ∀ n (F : α → ℝ≥0∞), Measurable F → (∃ c, c ≠ ⊤ ∧ ∀ x, F x ≤ c) →
      (∀ x, x ∉ K n → F x = 0) →
      ∫⁻ x, F x * ENNReal.ofReal (Pw x) ∂μ ≤
        ENNReal.ofReal A * (∫⁻ x, F x ^ (q / (q - 1)) ∂ν) ^ ((q - 1) / q)) :
    ∃ H : α → ℝ, Measurable H ∧ (∀ x, 0 ≤ H x) ∧
      μ = ν.withDensity (fun x => ENNReal.ofReal (H x)) ∧
      Integrable (fun x => ‖Pw x * H x‖ ^ q) ν ∧
      (∫ x, ‖Pw x * H x‖ ^ q ∂ν) ^ (1 / q) ≤ A := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set D := ⋃ n, K n with hD
  set Pe : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Pw x) with hPe
  have hPem : Measurable Pe := ENNReal.measurable_ofReal.comp hPm
  have hDae : ∀ᵐ x ∂μ, x ∈ D := measure_eq_zero_iff_ae_notMem.1 hKfull |>.mono fun x hx => by
    simpa using hx
  -- Step 1: the bound for every measurable `F ≥ 0`
  have hall : ∀ F : α → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x * Pe x ∂μ ≤ ENNReal.ofReal A * (∫⁻ x, F x ^ (q / (q - 1)) ∂ν) ^ ((q - 1) / q) := by
    intro F hF
    set Fn : ℕ → α → ℝ≥0∞ := fun n => (K n).indicator fun x => min (F x) n with hFn
    have hFnle : ∀ n x, Fn n x ≤ F x := fun n x => by
      simp only [hFn, Set.indicator]; split_ifs
      · exact min_le_left _ _
      · exact zero_le
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Fn n x * Pe x) atTop (𝓝 (F x * Pe x)) := by
      filter_upwards [hDae] with x hx
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.1 hx
      have ht : Tendsto (fun n : ℕ => min (F x) (n : ℝ≥0∞)) atTop (𝓝 (F x)) := by
        simpa using (tendsto_const_nhds (x := F x)).min ENNReal.tendsto_nat_nhds_top
      have ht' : Tendsto (fun n => Fn n x) atTop (𝓝 (F x)) := by
        refine ht.congr' ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        simp only [hFn, Set.indicator_of_mem (hKmono hn hn₀)]
      exact ENNReal.Tendsto.mul_const ht' (Or.inr ENNReal.ofReal_ne_top)
    have hFnm : ∀ n, Measurable (Fn n) := by
      intro n
      exact Measurable.indicator (hF.min measurable_const) (hKm n)
    calc ∫⁻ x, F x * Pe x ∂μ = ∫⁻ x, liminf (fun n => Fn n x * Pe x) atTop ∂μ :=
          lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, Fn n x * Pe x ∂μ) atTop :=
          lintegral_liminf_le fun n => (hFnm n).mul hPem
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨n, hn⟩ := hb.exists
          refine hn.trans ((hdual n (Fn n) (hFnm n) ⟨n, by simp, fun x => ?_⟩ fun x hx => ?_).trans ?_)
          · simp only [hFn, Set.indicator]; split_ifs
            · exact min_le_right _ _
            · exact zero_le
          · simp [hFn, Set.indicator_of_notMem hx]
          · gcongr with x
            exact hFnle n x
  -- Step 2: absolute continuity, from `∫_S Pw dμ ≤ A ν(S)^{1/q'}`
  have hexp : 0 < (q - 1) / q := div_pos hq1 hq0
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs => ?_
    have h1 := hall (s.indicator 1) (measurable_one.indicator hs)
    have h2 : ∫⁻ x, s.indicator 1 x ^ (q / (q - 1)) ∂ν = 0 := by
      have : ∀ x, s.indicator (1 : α → ℝ≥0∞) x ^ (q / (q - 1)) = s.indicator 1 x := fun x => by
        by_cases hx : x ∈ s
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (div_pos hq0 hq1)]
      simp only [this, lintegral_indicator_one hs, hνs]
    rw [h2, ENNReal.zero_rpow_of_pos hexp, mul_zero, nonpos_iff_eq_zero] at h1
    rw [lintegral_eq_zero_iff (f := fun x => s.indicator 1 x * Pe x)
      ((measurable_one.indicator hs).mul hPem)] at h1
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h1, hDae] with x hx hxD
    intro hxs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxD
    have := hx
    simp only [Set.indicator_of_mem hxs, Pi.one_apply, one_mul, Pi.zero_apply,
      hPe, ENNReal.ofReal_eq_zero] at this
    exact absurd (hKpos n x hn) (not_lt.2 this)
  -- Step 3: the Radon–Nikodym density and the truncation bound
  set h := μ.rnDeriv ν with hh
  have hhm : Measurable h := Measure.measurable_rnDeriv μ ν
  have hμ : ν.withDensity h = μ := Measure.withDensity_rnDeriv_eq μ ν hac
  set g : α → ℝ≥0∞ := fun x => h x * Pe x with hg
  have hgq : ∫⁻ x, g x ^ q ∂ν ≤ ENNReal.ofReal A ^ q := by
    refine lintegral_rpow_le_of_dual (hhm.mul hPem) hq hSm hSν hSmono hSU fun F hF => ?_
    have := hall F hF
    rw [← hμ, lintegral_withDensity_eq_lintegral_mul _ hhm (g := fun x => F x * Pe x)
      (hF.mul hPem)] at this
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) this
    simp only [Pi.mul_apply]; ring
  -- Step 4: the real density `H = h.toReal`
  set H : α → ℝ := fun x => (h x).toReal with hH
  have hHm : Measurable H := hhm.ennreal_toReal
  have hlt : ∀ᵐ x ∂ν, h x < ⊤ := Measure.rnDeriv_lt_top μ ν
  have hDcm : MeasurableSet Dᶜ := (MeasurableSet.iUnion hKm).compl
  have hzero : ∀ᵐ x ∂ν, x ∈ Dᶜ → h x = 0 := by
    have h1 : ∫⁻ x in Dᶜ, h x ∂ν = 0 := by rw [← withDensity_apply _ hDcm, hμ, hKfull]
    rw [lintegral_eq_zero_iff hhm] at h1
    exact (ae_restrict_iff' hDcm).1 h1
  have hkey : ∀ᵐ x ∂ν, ENNReal.ofReal (‖Pw x * H x‖ ^ q) = g x ^ q := by
    filter_upwards [hlt, hzero] with x hx hx0
    by_cases hxD : x ∈ D
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxD
      have hP := hKpos n x hn
      have hH0 : 0 ≤ H x := ENNReal.toReal_nonneg
      rw [Real.norm_of_nonneg (mul_nonneg hP.le hH0),
        ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hP.le hH0) hq0.le,
        ENNReal.ofReal_mul hP.le, hH, ENNReal.ofReal_toReal hx.ne, hg, mul_comm]
    · have h0 := hx0 hxD
      simp [hH, hg, h0, ENNReal.zero_rpow_of_pos hq0, Real.zero_rpow hq0.ne']
  have hfm : Measurable fun x => ‖Pw x * H x‖ ^ q := ((hPm.mul hHm).norm).pow_const _
  have hlin : ∫⁻ x, ENNReal.ofReal (‖Pw x * H x‖ ^ q) ∂ν ≤ ENNReal.ofReal A ^ q :=
    (lintegral_congr_ae hkey).trans_le hgq
  have hint : Integrable (fun x => ‖Pw x * H x‖ ^ q) ν :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)).2
      (hlin.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top))⟩
  refine ⟨H, hHm, fun x => ENNReal.toReal_nonneg, ?_, hint, ?_⟩
  · rw [← hμ]
    refine withDensity_congr_ae ?_
    filter_upwards [hlt] with x hx
    simp only [hH, ENNReal.ofReal_toReal hx.ne]
  · have hI : ∫ x, ‖Pw x * H x‖ ^ q ∂ν ≤ A ^ q := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity)
        hfm.aestronglyMeasurable]
      calc (∫⁻ x, ENNReal.ofReal (‖Pw x * H x‖ ^ q) ∂ν).toReal
          ≤ (ENNReal.ofReal A ^ q).toReal :=
            ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) hlin
        _ = A ^ q := by rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hA]
    calc (∫ x, ‖Pw x * H x‖ ^ q ∂ν) ^ (1 / q) ≤ (A ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun x => by positivity) hI (by positivity)
      _ = A := by rw [← Real.rpow_mul hA, mul_one_div_cancel hq0.ne', Real.rpow_one]
/-- The compact pieces off the retained diagonals:
`‖Z‖ ≤ j` and all retained position separations at least `1/(j+1)`. -/
def offDiagPiece (k j : ℕ) : Set (Fin k → Phase1) :=
  {Z | ‖Z‖ ≤ j ∧ ∀ i i', i ≠ i' → 1 / ((j : ℝ) + 1) ≤ ‖(Z i).1 - (Z i').1‖}

theorem isClosed_offDiagPiece (k j : ℕ) : IsClosed (offDiagPiece k j) := by
  have : offDiagPiece k j = {Z : Fin k → Phase1 | ‖Z‖ ≤ j} ∩
      ⋂ i, ⋂ i', ⋂ (_ : i ≠ i'), {Z | 1 / ((j : ℝ) + 1) ≤ ‖(Z i).1 - (Z i').1‖} := by
    ext Z; simp [offDiagPiece]
  rw [this]
  refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun i =>
    isClosed_iInter fun i' => isClosed_iInter fun _ => isClosed_le continuous_const ?_)
  fun_prop

theorem offDiagPiece_mono (k : ℕ) : Monotone (offDiagPiece k) := by
  intro j j' hj Z ⟨h1, h2⟩
  have hj' : (j : ℝ) ≤ j' := by exact_mod_cast hj
  refine ⟨h1.trans hj', fun i i' hii' => le_trans ?_ (h2 i i' hii')⟩
  gcongr

theorem exists_mem_offDiagPiece {k : ℕ} {Z : Fin k → Phase1}
    (hZ : ∀ i i', i ≠ i' → (Z i).1 ≠ (Z i').1) : ∃ j, Z ∈ offDiagPiece k j := by
  have h1 : ∀ᶠ j : ℕ in atTop, ‖Z‖ ≤ j := (tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have h2 : ∀ᶠ j : ℕ in atTop, ∀ i i', i ≠ i' → 1 / ((j : ℝ) + 1) ≤ ‖(Z i).1 - (Z i').1‖ := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro i'
    by_cases hii' : i = i'
    · exact Eventually.of_forall fun _ h => absurd hii' h
    · have hd : 0 < ‖(Z i).1 - (Z i').1‖ := norm_pos_iff.2 (sub_ne_zero.2 (hZ i i' hii'))
      have ht : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [ht.eventually (eventually_le_nhds hd)] with j hj _ using hj
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  exact ⟨j, hj1, hj2⟩

/-- Weights agree when the pair potentials agree on the retained differences. -/
theorem retWeight_congr_pairs {N k : ℕ} {G₁ G₂ : Space → ℝ} {Z : Fin k → Phase1}
    (h : ∀ i i', i ≠ i' → G₁ ((Z i).1 - (Z i').1) = G₂ ((Z i).1 - (Z i').1)) :
    retWeight N G₁ Z = retWeight N G₂ Z := by
  have : retEnergy N G₁ Z = retEnergy N G₂ Z := by
    rw [retEnergy_eq, retEnergy_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' hi' => h i i' ?_
    exact (ne_of_lt (Finset.mem_Ioi.1 hi'))
  change (1 + retEnergy N G₁ Z / k) ^ (8 * k) = (1 + retEnergy N G₂ Z / k) ^ (8 * k)
  rw [this]

/-- On a piece off the diagonals the `g_L` weight is positive and bounded. -/
theorem retWeight_potentialLocal_pos_bdd {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) (N k j : ℕ) :
    (∀ Z ∈ offDiagPiece k j, 0 < retWeight N (potentialLocal ψ a) Z) ∧
      ∃ C : ℝ, ∀ Z ∈ offDiagPiece k j, retWeight N (potentialLocal ψ a) Z ≤ C := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hpair : ∀ Z ∈ offDiagPiece k j, ∀ i i', i ≠ i' →
      0 ≤ potentialLocal ψ a ((Z i).1 - (Z i').1) ∧
        potentialLocal ψ a ((Z i).1 - (Z i').1) ≤ (j : ℝ) + 1 := by
    intro Z hZ i i' hii'
    have hd := hZ.2 i i' hii'
    have hdpos : 0 < ‖(Z i).1 - (Z i').1‖ := lt_of_lt_of_le (by positivity) hd
    refine ⟨hψ.potentialLocal_nonneg ha (norm_pos_iff.1 hdpos), ?_⟩
    refine (potentialLocal_le_coulombPotential hψ ha _).trans ?_
    unfold coulombPotential
    rw [one_div] at hd
    exact (inv_le_comm₀ hdpos hj1).2 hd
  have hE : ∀ Z ∈ offDiagPiece k j, 0 ≤ retEnergy N (potentialLocal ψ a) Z ∧
      retEnergy N (potentialLocal ψ a) Z ≤
        k * (1 + 2 * (j : ℝ) ^ 2) + 2 / (N : ℝ) * (k * (k * ((j : ℝ) + 1))) := by
    intro Z hZ
    rw [retEnergy_eq]
    have hnZ : ∀ i, ‖(Z i).1‖ ≤ j ∧ ‖(Z i).2‖ ≤ j := fun i =>
      ⟨(norm_fst_le _).trans ((norm_le_pi_norm Z i).trans hZ.1),
        (norm_snd_le _).trans ((norm_le_pi_norm Z i).trans hZ.1)⟩
    have hP : ∀ i, ∀ i' ∈ Finset.Ioi i, 0 ≤ potentialLocal ψ a ((Z i).1 - (Z i').1) ∧
        potentialLocal ψ a ((Z i).1 - (Z i').1) ≤ (j : ℝ) + 1 := fun i i' hi' =>
      hpair Z hZ i i' (ne_of_lt (Finset.mem_Ioi.1 hi'))
    have hN : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
    refine ⟨add_nonneg (Finset.sum_nonneg fun i _ => by positivity)
      (mul_nonneg hN (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' hi' => (hP i i' hi').1)),
      add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hN)⟩
    · calc ∑ i, (1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2) ≤ ∑ _i : Fin k, (1 + 2 * (j : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i _ => by
              have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnZ i).1 2
              have h2 := pow_le_pow_left₀ (norm_nonneg _) (hnZ i).2 2
              linarith
        _ = k * (1 + 2 * (j : ℝ) ^ 2) := by simp; ring
    · calc ∑ i, ∑ i' ∈ Finset.Ioi i, potentialLocal ψ a ((Z i).1 - (Z i').1)
          ≤ ∑ i : Fin k, ∑ _i' : Fin k, ((j : ℝ) + 1) :=
            Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun i' hi' => (hP i i' hi').2).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => hj1.le)
        _ = k * (k * ((j : ℝ) + 1)) := by simp; ring
  refine ⟨fun Z hZ => ?_, ⟨(1 + (k * (1 + 2 * (j : ℝ) ^ 2) +
    2 / (N : ℝ) * (k * (k * ((j : ℝ) + 1)))) / k) ^ (8 * k), fun Z hZ => ?_⟩⟩
  · change 0 < (1 + retEnergy N (potentialLocal ψ a) Z / k) ^ (8 * k)
    have := (hE Z hZ).1
    positivity
  · change (1 + retEnergy N (potentialLocal ψ a) Z / k) ^ (8 * k) ≤
      (1 + (k * (1 + 2 * (j : ℝ) ^ 2) + 2 / (N : ℝ) * (k * (k * ((j : ℝ) + 1)))) / k) ^ (8 * k)
    have := (hE Z hZ).1
    gcongr
    exact (hE Z hZ).2

/-- **Weight agreement off the diagonals** (kernel split, potential half, the corresponding source passage/the corresponding source passage): for
`0 < ζ < 1/(j+1)`, `P_k` with `G_ζ = g * ψ_ζ − g * ψ_a` equals `P_k` with `g_L` on the piece. -/
theorem retWeight_zeta_eq_local {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ζ a : ℝ}
    (hζ : 0 < ζ) {N k j : ℕ} (hζj : ζ < 1 / ((j : ℝ) + 1)) {Z : Fin k → Phase1}
    (hZ : Z ∈ offDiagPiece k j) :
    retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z =
      retWeight N (potentialLocal ψ a) Z := by
  refine retWeight_congr_pairs fun i i' hii' => ?_
  rw [hψ.potentialSmooth_eq_of_gt hζ (hζj.trans_le (hZ.2 i i' hii'))]
  rfl

/-- **Duality bound off the retained diagonals for `ζₙ → 0`** (the corresponding source passage: "on compacts off the
retained diagonals the weights agree for small `ζ`"). `X` is the exact retained configuration,
`Xₙ` the `ζₙ`-regularized ones, with densities `ρₙ` obeying `‖P^{ζₙ}_k ρₙ‖_q ≤ A`; the
observables converge (bounded convergence). Then every bounded measurable `F ≥ 0` vanishing off a
piece satisfies `∫ F P_k d Law(X) ≤ A ‖F‖_{q'}` (Hölder), `P_k` with the exact `g_L`. -/
theorem zeta_dual_bound_offDiag {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {N k : ℕ} {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) {q A : ℝ} (hq : 1 < q) {X : Ω → Fin k → Phase1} (hX : Measurable X)
    {Xn : ℕ → Ω → Fin k → Phase1}
    (hconv : ∀ g : (Fin k → Phase1) → ℝ, Measurable g → (∃ C, ∀ Z, |g Z| ≤ C) →
      Tendsto (fun n => ∫ ω, g (Xn n ω) ∂P) atTop (𝓝 (∫ ω, g (X ω) ∂P)))
    {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hζa : ∀ n, ζ n < a) (hζ0 : Tendsto ζ atTop (𝓝 0))
    {ρ : ℕ → (Fin k → Phase1) → ℝ} (hρm : ∀ n, Measurable (ρ n)) (hρ0 : ∀ n Z, 0 ≤ ρ n Z)
    (hρ : ∀ n (φ : (Fin k → Phase1) → ℝ), Measurable φ → (∃ c, ∀ Z, |φ Z| ≤ c) →
      ∫ ω, φ (Xn n ω) ∂P = ∫ Z, φ Z * ρ n Z)
    (hint : ∀ n, Integrable fun Z =>
      ‖retWeight N (fun x => potentialSmooth ψ (ζ n) x - potentialSmooth ψ a x) Z * ρ n Z‖ ^ q)
    (hbd : ∀ n, (∫ Z,
      ‖retWeight N (fun x => potentialSmooth ψ (ζ n) x - potentialSmooth ψ a x) Z * ρ n Z‖ ^ q) ^
        (1 / q) ≤ A)
    (j : ℕ) (F : (Fin k → Phase1) → ℝ≥0∞) (hF : Measurable F) (hFb : ∃ c, c ≠ ⊤ ∧ ∀ Z, F Z ≤ c)
    (hF0 : ∀ Z, Z ∉ offDiagPiece k j → F Z = 0) :
    ∫⁻ Z, F Z * ENNReal.ofReal (retWeight N (potentialLocal ψ a) Z) ∂(P.map X) ≤
      ENNReal.ofReal A * (∫⁻ Z, F Z ^ (q / (q - 1))) ^ ((q - 1) / q) := by
  obtain ⟨c, hc, hFc⟩ := hFb
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq' : 0 < q / (q - 1) := div_pos hq0 hq1
  set Pw := retWeight (k := k) N (potentialLocal ψ a) with hPw
  set Gz : ℕ → Space → ℝ := fun n x => potentialSmooth ψ (ζ n) x - potentialSmooth ψ a x
    with hGz
  obtain ⟨hpos, Cj, hCj⟩ := retWeight_potentialLocal_pos_bdd hψ ha N k j
  have hPm : Measurable Pw := measurable_retWeight (measurable_potentialLocal hψ ha)
  set f : (Fin k → Phase1) → ℝ := fun Z => (F Z).toReal with hf
  have hfm : Measurable f := hF.ennreal_toReal
  have hf0 : ∀ Z, 0 ≤ f Z := fun Z => ENNReal.toReal_nonneg
  have hfc : ∀ Z, f Z ≤ c.toReal := fun Z => ENNReal.toReal_mono hc (hFc Z)
  have hfK : ∀ Z, Z ∉ offDiagPiece k j → f Z = 0 := fun Z hZ => by simp [hf, hF0 Z hZ]
  set φ : (Fin k → Phase1) → ℝ := fun Z => f Z * Pw Z with hφ
  have hφm : Measurable φ := hfm.mul hPm
  have hφ0 : ∀ Z, 0 ≤ φ Z := fun Z => by
    by_cases hZ : Z ∈ offDiagPiece k j
    · exact mul_nonneg (hf0 Z) (hpos Z hZ).le
    · simp [hφ, hfK Z hZ]
  have hφb : ∀ Z, |φ Z| ≤ c.toReal * max Cj 0 := fun Z => by
    rw [abs_of_nonneg (hφ0 Z)]
    by_cases hZ : Z ∈ offDiagPiece k j
    · exact mul_le_mul (hfc Z) ((hCj Z hZ).trans (le_max_left _ _)) (hpos Z hZ).le
        ENNReal.toReal_nonneg
    · simp only [hφ, hfK Z hZ, zero_mul]; positivity
  -- the left side as a real integral against the exact law
  have hL : ∫⁻ Z, F Z * ENNReal.ofReal (Pw Z) ∂(P.map X) = ENNReal.ofReal (∫ ω, φ (X ω) ∂P) := by
    rw [← integral_map hX.aemeasurable hφm.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ hφ0)]
    · refine lintegral_congr fun Z => ?_
      rw [hφ, ENNReal.ofReal_mul (hf0 Z), hf, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hc (hFc Z))]
    · exact (integrable_const (c.toReal * max Cj 0)).mono' hφm.aestronglyMeasurable
        (ae_of_all _ fun Z => (Real.norm_eq_abs _).le.trans (hφb Z))
  -- `f ∈ L^{q'}`: bounded with support in a set of finite measure
  have hKm : MeasurableSet (offDiagPiece k j) := (isClosed_offDiagPiece k j).measurableSet
  have hKfin : volume (offDiagPiece k j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (μ := volume)
      (t := Set.univ.pi fun _ : Fin k => Metric.closedBall (0 : Phase1) j) fun Z hZ => ?_)
    · rw [volume_pi_pi]
      exact ENNReal.prod_ne_top fun i _ => (measure_closedBall_lt_top).ne
    · intro i _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_pi_norm Z i).trans hZ.1
  have hfind : (offDiagPiece k j).indicator f = f := by
    funext Z; by_cases hZ : Z ∈ offDiagPiece k j
    · simp [hZ]
    · simp [hZ, hfK Z hZ]
  have hfLp : MemLp f (ENNReal.ofReal (q / (q - 1))) volume := by
    rw [← hfind, memLp_indicator_iff_restrict hKm]
    have : IsFiniteMeasure (volume.restrict (offDiagPiece k j)) :=
      isFiniteMeasure_restrict.2 hKfin
    exact MemLp.of_bound hfm.aestronglyMeasurable c.toReal (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (hf0 Z)]; exact hfc Z)
  have hHC : (q / (q - 1)).HolderConjugate q := by
    have := Real.HolderConjugate.conjExponent hq
    rw [Real.conjExponent] at this
    exact this.symm
  -- the bound at every small `ζₙ`
  have hev : ∀ᶠ n in atTop, ∫ ω, φ (Xn n ω) ∂P ≤
      (∫ Z, f Z ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) * A := by
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    filter_upwards [hζ0.eventually (eventually_lt_nhds hj)] with n hn
    rw [hρ n φ hφm ⟨_, hφb⟩]
    set g : (Fin k → Phase1) → ℝ := fun Z => retWeight N (Gz n) Z * ρ n Z with hg
    have hg0 : ∀ Z, 0 ≤ g Z := fun Z =>
      mul_nonneg (Comparison.weightP_pos (N := N)
        (zetaPotential_weight_hyp hψ (hζ n) (hζa n)).2.2.1 _).le (hρ0 n Z)
    have hgm : Measurable g :=
      (measurable_retWeight (zetaPotential_weight_hyp hψ (hζ n) (hζa n)).1.continuous.measurable).mul
        (hρm n)
    have heq : ∀ Z, φ Z * ρ n Z = f Z * g Z := fun Z => by
      by_cases hZ : Z ∈ offDiagPiece k j
      · simp only [hφ, hg, hPw, Gz, retWeight_zeta_eq_local hψ (hζ n) hn hZ]; ring
      · simp [hφ, hg, hfK Z hZ]
    have hgLp : MemLp g (ENNReal.ofReal q) volume := by
      refine (integrable_norm_rpow_iff hgm.aestronglyMeasurable (by simpa using hq0)
        ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.toReal_ofReal hq0.le]
      exact hint n
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hHC (ae_of_all _ hf0) (ae_of_all _ hg0) hfLp hgLp
    have hgq : (∫ Z, g Z ^ q) ^ (1 / q) ≤ A := by
      refine le_of_eq_of_le ?_ (hbd n)
      congr 1; refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      simp only [hg, Gz]; rw [Real.norm_of_nonneg (hg0 Z)]
    simp only [heq]
    exact hH.trans (mul_le_mul_of_nonneg_left hgq (by positivity))
  have hlim := le_of_tendsto (hconv φ hφm ⟨_, hφb⟩) hev
  rw [hL]
  -- convert the right side
  have hfq : Integrable fun Z => f Z ^ (q / (q - 1)) := by
    have := hfLp.integrable_norm_rpow (by simpa using hq') ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq'.le, Real.norm_of_nonneg (hf0 _)] using this
  have hR : ENNReal.ofReal ((∫ Z, f Z ^ (q / (q - 1))) ^ (1 / (q / (q - 1)))) =
      (∫⁻ Z, F Z ^ (q / (q - 1))) ^ ((q - 1) / q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun Z => by have := hf0 Z; positivity)
      (by positivity), ofReal_integral_eq_lintegral_ofReal hfq
        (ae_of_all _ fun Z => by have := hf0 Z; positivity), one_div_div]
    congr 1
    refine lintegral_congr fun Z => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (hf0 Z) hq'.le, hf,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hc (hFc Z))]
  calc ENNReal.ofReal (∫ ω, φ (X ω) ∂P)
      ≤ ENNReal.ofReal ((∫ Z, f Z ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) * A) :=
        ENNReal.ofReal_le_ofReal hlim
    _ = ENNReal.ofReal A * (∫⁻ Z, F Z ^ (q / (q - 1))) ^ ((q - 1) / q) := by
        rw [ENNReal.ofReal_mul (by positivity), hR, mul_comm]

theorem exists_perm_extend {k N : ℕ} (e ι : Fin k ↪ Fin N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, σ (e i) = ι i := by
  classical
  let r : {x // x ∈ Set.range e} ≃ {x // x ∈ Set.range ι} :=
    (Equiv.ofInjective e e.injective).symm.trans (Equiv.ofInjective ι ι.injective)
  refine ⟨r.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
  simp [r]

theorem markSplit_castPS_fst {k m N : ℕ} (hkm : k + m = N) (y : PS N) (i : Fin k) :
    (markSplit k m (castPS hkm.symm y)).1 i =
      (y.1 (Fin.cast hkm (Fin.castAdd m i)), y.2 (Fin.cast hkm (Fin.castAdd m i))) := by
  subst hkm
  simp [markSplit, splitEquiv_apply_fst, labelEquiv_apply]

theorem volume_closedBall_pi_ne_top (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : Fin k → Phase1) r) ≠ ⊤ := by
  rw [closedBall_pi _ hr, volume_pi_pi]
  exact ENNReal.prod_ne_top fun i _ => (measure_closedBall_lt_top).ne

/-- **Exact-law density with the ordinary `L^q` bound** (abstract form of the corresponding source passage "weak compactness
in `L^q` identifies the density …, and exhaustion gives the global bound. There is zero limiting
mass on diagonals."): if the retained configuration `X` has a.s. distinct positions and the
hypotheses of `zeta_dual_bound_offDiag` hold, then `Law(X) = H dZ` with `‖P_k H‖_q ≤ A`
(`P_k` with the exact `g_L`). -/
theorem exists_density_of_zeta_limit {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {N k : ℕ} {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ}
    (ha : 0 < a) {q A : ℝ} (hq : 1 < q) {X : Ω → Fin k → Phase1} (hX : Measurable X)
    (hdiag : ∀ᵐ ω ∂P, ∀ i i', i ≠ i' → (X ω i).1 ≠ (X ω i').1)
    {Xn : ℕ → Ω → Fin k → Phase1}
    (hconv : ∀ g : (Fin k → Phase1) → ℝ, Measurable g → (∃ C, ∀ Z, |g Z| ≤ C) →
      Tendsto (fun n => ∫ ω, g (Xn n ω) ∂P) atTop (𝓝 (∫ ω, g (X ω) ∂P)))
    {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hζa : ∀ n, ζ n < a) (hζ0 : Tendsto ζ atTop (𝓝 0))
    {ρ : ℕ → (Fin k → Phase1) → ℝ} (hρm : ∀ n, Measurable (ρ n)) (hρ0 : ∀ n Z, 0 ≤ ρ n Z)
    (hρ : ∀ n (φ : (Fin k → Phase1) → ℝ), Measurable φ → (∃ c, ∀ Z, |φ Z| ≤ c) →
      ∫ ω, φ (Xn n ω) ∂P = ∫ Z, φ Z * ρ n Z)
    (hint : ∀ n, Integrable fun Z =>
      ‖retWeight N (fun x => potentialSmooth ψ (ζ n) x - potentialSmooth ψ a x) Z * ρ n Z‖ ^ q)
    (hbd : ∀ n, (∫ Z,
      ‖retWeight N (fun x => potentialSmooth ψ (ζ n) x - potentialSmooth ψ a x) Z * ρ n Z‖ ^ q) ^
        (1 / q) ≤ A) :
    ∃ H : (Fin k → Phase1) → ℝ, Measurable H ∧ (∀ Z, 0 ≤ H Z) ∧
      P.map X = volume.withDensity (fun Z => ENNReal.ofReal (H Z)) ∧
      Integrable (fun Z => ‖retWeight N (potentialLocal ψ a) Z * H Z‖ ^ q) ∧
      (∫ Z, ‖retWeight N (potentialLocal ψ a) Z * H Z‖ ^ q) ^ (1 / q) ≤ A := by
  have hA : 0 ≤ A := (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _).trans (hbd 0)
  have := sigmaFinite_volume_pi k
  have hKm : ∀ j, MeasurableSet (offDiagPiece k j) := fun j =>
    (isClosed_offDiagPiece k j).measurableSet
  refine exists_density_of_dual_bound (P.map X) volume
    (measurable_retWeight (measurable_potentialLocal hψ ha)) hq hA hKm (offDiagPiece_mono k)
    (fun j => (retWeight_potentialLocal_pos_bdd hψ ha N k j).1) ?_
    (S := fun n => Metric.closedBall (0 : Fin k → Phase1) n) (fun n => Metric.isClosed_closedBall.measurableSet)
    (fun n => volume_closedBall_pi_ne_top k (Nat.cast_nonneg n))
    (fun n n' h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)) ?_
    (zeta_dual_bound_offDiag P hψ ha hq hX hconv hζ hζa hζ0 hρm hρ0 hρ hint hbd)
  · rw [Measure.map_apply hX (MeasurableSet.iUnion hKm).compl]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hdiag] with ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not, Set.mem_iUnion]
    exact exists_mem_offDiagPiece hω
  · intro Z
    obtain ⟨n, hn⟩ := exists_nat_ge ‖Z‖
    exact ⟨n, by rw [Metric.mem_closedBall, dist_zero_right]; exact hn⟩

end TerminalFieldCoulomb.Hierarchy
