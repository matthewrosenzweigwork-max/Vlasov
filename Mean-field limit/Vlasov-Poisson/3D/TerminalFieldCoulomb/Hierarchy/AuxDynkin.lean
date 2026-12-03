import Mathlib
import HRS.Stochastic.Ito
import HRS.Stochastic.SDE

/-!
# Dynkin's formula for additive-noise SDEs (supporting estimate `hier_smooth_regularity`, forward equation)

Source (the corresponding source passage, the corresponding source passage): the marked equation `eq:markedeq` is obtained by testing "the full
forward equation" of the auxiliary process at smooth approximation against a smooth test; the corresponding source passage:
"The weak equation then gives its time-integrated form".  The forward (Kolmogorov / Fokker–Planck)
equation in weak form is the expectation form of Itô's formula: for a strong solution `Y` of
`dY = b(s, Y) ds + ∑_k σ_k dW^k` (global, `τ = ⊤`) and a test `f ∈ C^{1,2}([0,T] × E)` with `f`,
`D_x f` and the generator drift bounded,

  `E f(t, Y_t) = E f(0, Y_0) + ∫_0^t E[(∂_s f + D_x f[b] + ½ ∑_k D_x² f[σ_k, σ_k])(s, Y_s)] ds`.

General HRS layer (any finite-dimensional `E`, any finite index set of noises); the auxiliary
specialization is in `AuxForwardEq`.

* `genDrift T f b σ s y`: the generator applied to `f`, `∂_s f + D_x f[b] + ½ ∑ D_x² f[σ_k, σ_k]`
  (time derivative within `[0, T]`, as in `HRS.itoDrift`).
* `dynkin_additive`: the identity above, for every `t ∈ [0, T]`.

Route: `HRS.ito_formula` applied to the Itô process of `Y`; the martingale term is an `L²` Itô
integral (bounded `D_x f`, constant integrand `σ`) with mean zero; Fubini for the bounded jointly
measurable drift term.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

section Dynkin

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

/-- The generator of `dY = b ds + ∑ σ_k dW^k` applied to `f`:
`∂_s f + D_x f[b] + ½ ∑_k D_x² f[σ_k, σ_k]` (time derivative within `[0, T]`). -/
noncomputable def genDrift (T : ℝ) (f : ℝ → E → ℝ) (b : ℝ → E → E) (σ : ι → E) (s : ℝ)
    (y : E) : ℝ :=
  derivWithin (fun r => f r y) (Icc 0 T) s + fderiv ℝ (f s) y (b s y) +
    (1 / 2) * ∑ k, fderiv ℝ (fderiv ℝ (f s)) y (σ k) (σ k)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A path continuous on every `[0, t]` gives an everywhere continuous path after freezing it at
its time-`0` value on `(-∞, 0]`. -/
theorem continuous_comp_max_zero {y : ℝ → E} (h : ∀ t, 0 ≤ t → ContinuousOn y (Icc 0 t)) :
    Continuous fun s => y (max s 0) := by
  have hc : ContinuousOn y (Ici 0) := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    refine ((h (x + 1) (by linarith)) x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  exact hc.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Joint continuity of the generator drift on `[0, T] × E`. -/
theorem continuousOn_genDrift {T : ℝ} {f : ℝ → E → ℝ} (hf : HRS.IsC12On T univ f)
    {b : ℝ → E → E} (hb : Continuous (uncurry b)) (σ : ι → E) :
    ContinuousOn (fun p : ℝ × E => genDrift T f b σ p.1 p.2) (Icc 0 T ×ˢ univ) := by
  unfold genDrift
  refine (hf.cont_deriv.add (hf.cont_fderiv.clm_apply hb.continuousOn)).add
    (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => ?_))
  exact (hf.cont_fderiv₂.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- **Dynkin's formula** (weak forward equation, expectation form) for a global strong solution of
an additive-noise SDE with continuous drift: for `f ∈ C^{1,2}([0,T] × E)` with `|f|`, `‖D_x f‖` and
the generator drift bounded by `C` on `[0, T] × E`, and every `t ∈ [0, T]`,
`E f(t, Y_t) = E f(0, Y_0) + ∫_0^t E[genDrift(s, Y_s)] ds`. -/
theorem dynkin_additive [IsProbabilityMeasure P] (hW : HRS.IsBrownianFiltration P ℱ W)
    {b : ℝ → E → E} (hb : Continuous (uncurry b)) {σ : ι → E} {Y₀ : Ω → E}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → E}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ (fun _ => ⊤) Y)
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E → ℝ} (hf : HRS.IsC12On T univ f) {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C)
    (hDf : ∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C)
    (hG : ∀ t ∈ Icc 0 T, ∀ y, |genDrift T f b σ t y| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ ω, f t (Y t ω) ∂P = ∫ ω, f 0 (Y₀ ω) ∂P +
      ∫ s in Icc 0 t, ∫ ω, genDrift T f b σ s (Y s ω) ∂P := by
  -- the path frozen on `(-∞, 0]`
  set Y' : ℝ → Ω → E := fun s ω => Y (max s 0) ω with hY'def
  have hY'c : ∀ ω, Continuous fun s => Y' s ω := fun ω =>
    continuous_comp_max_zero fun t ht => hY.cont ω t ht (WithTop.coe_lt_top t)
  have hY'ad : ∀ s, Measurable[ℱ s] (Y' s) := by
    intro s
    by_cases hs : 0 ≤ s
    · simp only [hY'def, max_eq_left hs]; exact hY.adapted s
    · have : Y' s = Y₀ := by
        funext ω; simp only [hY'def, max_eq_right (le_of_not_ge hs)]; exact hY.init ω
      rw [this]; exact hY₀ s
  have hbs : ∀ s, Continuous (b s) := fun s => hb.comp (continuous_const.prodMk continuous_id)
  set bproc : ℝ → Ω → E := fun s ω => b (max s 0) (Y' s ω) with hbprocdef
  have hbm : ∀ s, Measurable[ℱ s] (bproc s) := fun s => (hbs _).measurable.comp (hY'ad s)
  have hbc : ∀ ω, Continuous fun s => bproc s ω := fun ω =>
    hb.comp ((continuous_id.max continuous_const).prodMk (hY'c ω))
  have hbprog : IsProgressive ℱ bproc :=
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (hbm t).stronglyMeasurable) hbc).isProgressive
  have hbL1 : HRS.IsProgressiveLocL1 P ℱ bproc :=
    ⟨hbprog, fun _ => Eventually.of_forall fun ω => (hbc ω).integrableOn_Icc⟩
  have hΦ : HRS.IsProgressiveLocL2E P ℱ (fun (_ : ℝ) (_ : Ω) => σ) := by
    refine ⟨isProgressive_const ℱ _, fun _ => ae_of_all _ fun ω => ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hΦ2 : ∀ T' : ℝ, ∫⁻ ω, (∫⁻ s in Icc 0 T', ∑ k, ‖(fun (_ : ℝ) (_ : Ω) => σ) s ω k‖ₑ ^ 2) ∂P
      < ∞ := by
    intro T'
    simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  set X := HRS.itoProcess P ℱ W Y₀ bproc (fun _ _ => σ) with hXdef
  have hXY : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → X s ω = Y s ω := by
    filter_upwards [hY.eq, HRS.localItoIntegralE_const hW σ] with ω h1 h2 s hs
    obtain ⟨_, heq⟩ := h1 s hs (WithTop.coe_lt_top _)
    simp only [hXdef, HRS.itoProcess, h2 s]
    rw [heq]
    congr 2
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [hbprocdef, hY'def, max_eq_left hr.1]
  have hito := HRS.ito_formula hW hT f hf Y₀ hY₀ bproc hbL1 (fun _ _ => σ) hΦ
  dsimp only at hito
  have hXprog : IsProgressive ℱ X := HRS.isProgressive_itoProcess Y₀ hY₀ bproc hbprog _
  have hL2 := HRS.isProgressiveL2_itoIntegrand f hf C hDf X hXprog (fun _ _ => σ) hΦ hΦ2
  have hLeq := HRS.localItoIntegral_eq_itoIntegral hW hL2
  have hMint : Integrable (HRS.itoIntegral P ℱ W
      (HRS.itoIntegrand T univ f X (fun _ _ => σ)) t) P :=
    (HRS.memLp_two_itoIntegral hW hL2 t).integrable one_le_two
  have hMmean := HRS.integral_itoIntegral hW hL2 t
  -- the clamped drift integrand and Fubini
  set cl : ℝ → ℝ := fun s => max 0 (min s T) with hcldef
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm : ∀ s, cl s ∈ Icc 0 T := fun s =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hcl_eq : ∀ s ∈ Icc 0 t, cl s = s := fun s hs => by
    simp only [hcldef, min_eq_left (hs.2.trans ht.2), max_eq_right hs.1]
  have hGc := continuousOn_genDrift hf hb σ
  set g : Ω → ℝ → ℝ := fun ω s => genDrift T f b σ (cl s) (Y (cl s) ω) with hgdef
  have hYT : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T) := fun ω =>
    hY.cont ω T hT (WithTop.coe_lt_top T)
  have hgc : ∀ ω, Continuous fun s => g ω s := by
    intro ω
    have h1 : Continuous fun s => Y (cl s) ω := (hYT ω).comp_continuous hclc hclm
    exact hGc.comp_continuous (hclc.prodMk h1) fun s => ⟨hclm s, mem_univ _⟩
  have hgy : ∀ s ∈ Icc 0 T, Continuous fun y => genDrift T f b σ s y := fun s hs =>
    hGc.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hs, mem_univ _⟩
  have hgm : ∀ s, Measurable fun ω => g ω s := fun s =>
    (hgy _ (hclm s)).measurable.comp ((hY.adapted (cl s)).mono (ℱ.le _) le_rfl)
  have hgj : Measurable (uncurry g) := by
    have := measurable_uncurry_of_continuous_of_measurable (u := fun s ω => g ω s) hgc hgm
    exact this.comp measurable_swap
  have hgint : Integrable (uncurry g) (P.prod (volume.restrict (Icc 0 t))) := by
    refine Integrable.of_bound hgj.aestronglyMeasurable C (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hG _ (hclm p.2) (Y (cl p.2) p.1)
  have hswap := integral_integral_swap hgint
  -- the pointwise identity
  have hpt : ∀ᵐ ω ∂P, f t (Y t ω) = f 0 (Y₀ ω) + (∫ s in Icc 0 t, g ω s) +
      HRS.itoIntegral P ℱ W (HRS.itoIntegrand T univ f X (fun _ _ => σ)) t ω := by
    filter_upwards [hito, hXY, hLeq] with ω h1 h2 h3
    have he := (h1.2 t ht)
    rw [show HRS.itoProcess P ℱ W Y₀ bproc (fun _ _ => σ) = X from rfl, h2 t ht.1, h3 t] at he
    rw [he]
    congr 2
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [hgdef, hcl_eq s hs, HRS.itoDrift, genDrift, h2 s hs.1, hbprocdef, hY'def,
      max_eq_left hs.1]
  -- integrability of the pieces
  have hf0 : Integrable (fun ω => f 0 (Y₀ ω)) P := by
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hc : Continuous (f 0) := hf.cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y => ⟨h0T, mem_univ _⟩
    have hm : Measurable fun ω => f 0 (Y₀ ω) :=
      hc.measurable.comp ((hY₀ 0).mono (ℱ.le 0) le_rfl)
    refine Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun ω => ?_)
    simpa [Real.norm_eq_abs] using hfC 0 h0T (Y₀ ω)
  have hI : Integrable (fun ω => ∫ s in Icc 0 t, g ω s) P := hgint.integral_prod_left
  have e1 : ∫ ω, (f 0 (Y₀ ω) + ∫ s in Icc 0 t, g ω s) +
      HRS.itoIntegral P ℱ W (HRS.itoIntegrand T univ f X (fun _ _ => σ)) t ω ∂P =
      (∫ ω, (f 0 (Y₀ ω) + ∫ s in Icc 0 t, g ω s) ∂P) +
      ∫ ω, HRS.itoIntegral P ℱ W (HRS.itoIntegrand T univ f X (fun _ _ => σ)) t ω ∂P :=
    integral_add (hf0.add hI) hMint
  have e2 : ∫ ω, (f 0 (Y₀ ω) + ∫ s in Icc 0 t, g ω s) ∂P =
      (∫ ω, f 0 (Y₀ ω) ∂P) + ∫ ω, (∫ s in Icc 0 t, g ω s) ∂P := integral_add hf0 hI
  rw [integral_congr_ae hpt, e1, e2, hMmean, add_zero, hswap]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  simp only [hgdef, hcl_eq s hs]

end Dynkin

end TerminalFieldCoulomb.Hierarchy
