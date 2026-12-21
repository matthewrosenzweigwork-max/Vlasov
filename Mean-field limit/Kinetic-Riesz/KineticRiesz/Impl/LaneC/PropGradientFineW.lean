module

public import KineticRiesz.Impl.LaneC.PropGradientFineShift
public import KineticRiesz.Impl.LaneC.ShiftsJ

/-!
# prop:gradient G7b (author E, reviewer C): `∫ W ω_u ≤ C h²`

Source l.2606-2617, second line: `∫ (|E| + |∂E|) ω_u² ≤ C ∫_u^t (w-u)(1 + h⁻¹(N-1)⁻¹ Σ_k ∫ g(Z_{w,u} z, z_k(w)) ω_u² dz) dw
≤ C h²`, "transporting to `w` we used eq:J with `H = h`, valid also for prescribed sources". Here `W` is the weight `fineW` of G7a
(`|E| + calm E ≤ C W`), at the target `z_i = Z_{t,u}(y)`; the bound is uniform in the exterior `Z`, the labels and the sources.
The self term `k = i` uses `g(z,z) = H` (`gMaj_self`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal Interval

variable {d : ℕ}

theorem fastMaj_zero (δL : ℝ) : fastMaj δL (0 : Pos d) = 0 := by
  unfold fastMaj stepUp
  rw [norm_zero]
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_) <;>
    nlinarith [sq_nonneg δL]

/-- The majorant at coincident points is `H` (all fast/band factors vanish at zero relative velocity). -/
theorem gMaj_self (N δ H α M r₀ : ℝ) (z : Phase d) : gMaj N δ H α M r₀ z z = H := by
  unfold gMaj
  simp only [sub_self, fastMaj_zero, bandMaj, zero_mul, mul_zero, add_zero, ite_self, tsum_zero]

theorem Jmaj_self (N δ H α M r₀ : ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ) (z : Phase d) :
    Jmaj N δ H α M r₀ Zf t z z = (t - max (t - H) 0) * H := by
  unfold Jmaj
  simp only [gMaj_self, intervalIntegral.integral_const, smul_eq_mul]

/-- Generic step: `∫_u^t ((w-u)/h) A ≤ ∫_{t₀}^t A` for `A ≥ 0` continuous, `t₀ ≤ u ≤ t ≤ u + h`. -/
theorem integral_ramp_le {A : ℝ → ℝ} (hAc : Continuous A) (hA0 : ∀ x, 0 ≤ A x) {t₀ u t h : ℝ}
    (hh : 0 < h) (ht₀u : t₀ ≤ u) (hut : u ≤ t) (htu : t - u ≤ h) :
    ∫ w' in u..t, (w' - u) * h⁻¹ * A w' ≤ ∫ w' in t₀..t, A w' := by
  have h1 : ∫ w' in u..t, (w' - u) * h⁻¹ * A w' ≤ ∫ w' in u..t, A w' := by
    have hc : Continuous fun w' : ℝ => (w' - u) * h⁻¹ * A w' := by fun_prop
    refine intervalIntegral.integral_mono_on hut (hc.intervalIntegrable _ _)
      (hAc.intervalIntegrable _ _) fun w' hw' => ?_
    refine mul_le_of_le_one_left (hA0 w') ?_
    rw [← div_eq_mul_inv, div_le_one hh]
    linarith [hw'.2]
  refine h1.trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hAc.intervalIntegrable t₀ u)
    (hAc.intervalIntegrable u t)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ht₀u fun w' _ => hA0 w')

section Main

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem continuous_gMaj_comp {X : Type*} [TopologicalSpace X] {N δ H α M r₀ : ℝ} (hM : 0 < M)
    {a b : X → Phase d} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => gMaj N δ H α M r₀ (a x) (b x) :=
  ((continuous_gMaj₂ (d := d) (N := N) (δ := δ) (H := H) (α := α) (r₀ := r₀) hM).comp
    (ha.prodMk hb)).congr fun _ => rfl

theorem continuous_Jmaj_left {N δ H α M r₀ : ℝ} (hM : 0 < M)
    (hfc : Continuous (fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)) (t : ℝ)
    {g : Phase d → Phase d} (hg : Continuous g) (z' : Phase d) :
    Continuous fun y => Jmaj N δ H α M r₀ Zf t (g y) z' := by
  unfold Jmaj
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y w' => gMaj N δ H α M r₀ (flowAt Zf w' t (g y)) (flowAt Zf w' t z')) ?_ _ _
  exact continuous_gMaj_comp hM
    (hfc.comp (continuous_snd.prodMk (continuous_const.prodMk (hg.comp continuous_fst))))
    (hfc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_const)))

theorem continuous_gMaj_flow {N δ H α M r₀ : ℝ} (hM : 0 < M)
    (hfc : Continuous (fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)) (t : ℝ) (z z' : Phase d) :
    Continuous fun w' : ℝ => gMaj N δ H α M r₀ (flowAt Zf w' t z) (flowAt Zf w' t z') := by
  have h1 : Continuous fun w' : ℝ => flowAt Zf w' t z :=
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have h2 : Continuous fun w' : ℝ => flowAt Zf w' t z' :=
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  exact ((continuous_gMaj₂ (d := d) (N := N) (δ := δ) (H := H) (α := α) (r₀ := r₀) hM).comp
    (h1.prodMk h2)).congr fun w' => rfl

/-- Pointwise: `W ≤ (N-1)⁻¹ Σ_{m ∈ src} (J^h(z_i, z_m) + h²)` (using `(w-u)/h ≤ 1` and `[u,t] ⊆ [t₀,t]`). -/
theorem fineW_le_Jmaj {N : ℕ} {δ h α M r₀ t u : ℝ} (hN : (2 : ℝ) ≤ N) (hh : 0 < h) (hM : 0 < M)
    (hfc : Continuous (fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2))
    (hu : u ∈ Icc (max (t - h) 0) t) (src : Finset (Fin N)) (Z : Config d N) (i : Fin N) :
    fineW δ h α M r₀ Zf t u src Z i ≤
      ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src, (Jmaj (N : ℝ) δ h α M r₀ Zf t (Z i) (Z m) + h ^ 2) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hNi : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have htt : t - max (t - h) 0 ≤ h := by have := le_max_left (t - h) 0; linarith
  have htu : t - u ≤ h := by linarith [hu.1]
  have hgc : ∀ m, Continuous fun w' : ℝ =>
      gMaj (N : ℝ) δ h α M r₀ (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z m)) := fun m =>
    continuous_gMaj_flow hM hfc t _ _
  have key := integral_ramp_le (A := fun w' => ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
      (gMaj (N : ℝ) δ h α M r₀ (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z m)) + h))
    (continuous_const.mul (continuous_finsetSum _ fun m _ => (hgc m).add continuous_const))
    (fun w' => mul_nonneg hNi (Finset.sum_nonneg fun m _ =>
      add_nonneg (gMaj_nonneg hN0 hh.le hM _ _) hh.le)) hh hu.1 hu.2 htu
  beta_reduce at key
  unfold fineW
  refine key.trans ?_
  have hgi : ∀ m ∈ src, IntervalIntegrable (fun w' : ℝ =>
      gMaj (N : ℝ) δ h α M r₀ (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z m)) + h) volume
      (max (t - h) 0) t := fun m _ => ((hgc m).add continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hgi]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) hNi
  rw [intervalIntegral.integral_add ((hgc m).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right htt hh.le


/-- **G7b** (source l.2606-2617, `∫ (|E| + |∂E|) ω_u² ≤ C h²`, in the weight `W = fineW` of G7a). For the target
`z_i = Z_{t,u}(y)` (state `y` at time `u`), uniformly in the exterior `Z`, the labels and the sources:
`y ↦ W(y)` is continuous and `∫ W(y) ω_u(y) dy ≤ C h²`. -/
theorem fine_W_lintegral_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (e r₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ (Z : Config d N) (i : Fin N),
      ∀ u ∈ Icc (max (t - h) 0) t,
      Continuous (fun y => fineW δ h (alpha d e) M r₀ Zf t u src
        (Function.update Z i (flowAt Zf t u y)) i) ∧
      ∫⁻ y, ENNReal.ofReal (fineW δ h (alpha d e) M r₀ Zf t u src
          (Function.update Z i (flowAt Zf t u y)) i) * ENNReal.ofReal (shearWeight w u y) ≤
        ENNReal.ofReal (C * h ^ 2) := by
  obtain ⟨Cj, hCj, hJ⟩ := Jmaj_L1_clauses hd hK2 hs hKb hr hw hsol hZ e
  obtain ⟨Cw, hCw, hcw⟩ := shearWeight_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Kc, hKc, hkc⟩ := lintegral_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hMw : ∫⁻ z, ENNReal.ofReal (w z) ≠ ∞ := by
    refine (lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
      hw.2.2.2.lintegral_lt_top).ne
    have := (hw.1 z).le
    nlinarith [sq_nonneg ‖z.2‖]
  set Mw := ∫⁻ z, ENNReal.ofReal (w z) with hMwdef
  set C0 : ℝ := Cw * Kc.toReal * Cj + 2 * Mw.toReal with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨2 * C0 + 1, by positivity, fun κ K₀ δ h M N hκ hR t ht src Z i u hu => ?_⟩
  obtain ⟨hN2, hM, hh, -, -, -, -, -⟩ := regime_basic hκ hR
  set α := alpha d e with hα
  have hN0 : (0 : ℝ) < N := by linarith
  have hNi : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hut : u ≤ t := hu.2
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  have htm : max (t - h) 0 ≤ t := max_le (by linarith) ht.1
  have htt : t - max (t - h) 0 ≤ h := by have := le_max_left (t - h) 0; linarith
  have hΦc : Continuous (flowAt Zf t u) :=
    hfc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hJ0 : ∀ z z', 0 ≤ Jmaj (N : ℝ) δ h α M r₀ Zf t z z' := fun z z' =>
    intervalIntegral.integral_nonneg htm fun w' _ => gMaj_nonneg hN0 hh.le hM _ _
  have hω0 : ∀ a z, 0 ≤ shearWeight w a z := fun a z => (hw.1 _).le
  -- continuity of `W`
  have hWc : Continuous (fun y => fineW δ h α M r₀ Zf t u src
      (Function.update Z i (flowAt Zf t u y)) i) := by
    unfold fineW
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y w' => (w' - u) * h⁻¹ * (((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
        (gMaj (N : ℝ) δ h α M r₀ (flowAt Zf w' t (Function.update Z i (flowAt Zf t u y) i))
          (flowAt Zf w' t (Function.update Z i (flowAt Zf t u y) m)) + h))) ?_ _ _
    have hup : ∀ m, Continuous fun p : Phase d × ℝ =>
        flowAt Zf p.2 t (Function.update Z i (flowAt Zf t u p.1) m) := fun m =>
      hfc.comp (continuous_snd.prodMk (continuous_const.prodMk
        ((continuous_apply m).comp ((continuous_const.update i hΦc).comp continuous_fst))))
    exact (((continuous_snd.sub continuous_const).mul continuous_const).mul
      (continuous_const.mul (continuous_finsetSum _ fun m _ =>
        (continuous_gMaj_comp hM (hup i) (hup m)).add continuous_const)))
  refine ⟨hWc, ?_⟩
  -- pointwise bound
  have hpt : ∀ y, ENNReal.ofReal (fineW δ h α M r₀ Zf t u src
      (Function.update Z i (flowAt Zf t u y)) i) * ENNReal.ofReal (shearWeight w u y) ≤
      ENNReal.ofReal (((N : ℝ) - 1)⁻¹) * ∑ m ∈ src,
        (ENNReal.ofReal (Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m)) *
            ENNReal.ofReal (shearWeight w u y) +
          ENNReal.ofReal (2 * h ^ 2) * ENNReal.ofReal (shearWeight w u y)) := by
    intro y
    have h1 := fineW_le_Jmaj (δ := δ) (α := α) (r₀ := r₀) hN2 hh hM hfc hu src
      (Function.update Z i (flowAt Zf t u y)) i
    rw [Function.update_self] at h1
    have h2 : ∀ m ∈ src, Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y)
        (Function.update Z i (flowAt Zf t u y) m) + h ^ 2 ≤
        Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m) + 2 * h ^ 2 := by
      intro m _
      by_cases hm : m = i
      · subst hm
        rw [Function.update_self, Jmaj_self]
        have : (t - max (t - h) 0) * h ≤ h ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right htt hh.le
        linarith [hJ0 (flowAt Zf t u y) (Z m)]
      · rw [Function.update_of_ne hm]
        linarith [sq_nonneg h]
    have h3 : fineW δ h α M r₀ Zf t u src (Function.update Z i (flowAt Zf t u y)) i ≤
        ((N : ℝ) - 1)⁻¹ * ∑ m ∈ src,
          (Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m) + 2 * h ^ 2) :=
      h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) hNi)
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h3) le_rfl).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hNi, ENNReal.ofReal_sum_of_nonneg fun m _ =>
      add_nonneg (hJ0 _ _) (by positivity), mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.ofReal_add (hJ0 _ _) (by positivity), add_mul]
  -- the transported term
  have hterm : ∀ m, ∫⁻ y, ENNReal.ofReal (Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m)) *
      ENNReal.ofReal (shearWeight w u y) ≤ ENNReal.ofReal Cw * (Kc * ENNReal.ofReal (Cj * h ^ 2)) := by
    intro m
    set G : Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (Jmaj (N : ℝ) δ h α M r₀ Zf t z (Z m)) *
      ENNReal.ofReal (shearWeight w t z) with hG
    have hGm : Measurable G := by
      have hωc : Continuous fun z : Phase d => shearWeight w t z := by
        unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
      exact (ENNReal.measurable_ofReal.comp (continuous_Jmaj_left hM hfc t continuous_id _).measurable).mul
        (ENNReal.measurable_ofReal.comp hωc.measurable)
    obtain ⟨-, hI2, -, hB2⟩ := hJ κ K₀ r₀ δ N h M hR t ht
    have hGi : ∫⁻ z, G z ≤ ENNReal.ofReal (Cj * h ^ 2) := by
      have : ∫⁻ z, G z = ENNReal.ofReal (∫ z, Jmaj (N : ℝ) δ h α M r₀ Zf t z (Z m) * shearWeight w t z) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hI2 (Z m))
          (Eventually.of_forall fun z => mul_nonneg (hJ0 _ _) (hω0 _ _))]
        exact lintegral_congr fun z => (ENNReal.ofReal_mul (hJ0 _ _)).symm
      rw [this]
      exact ENNReal.ofReal_le_ofReal (hB2 (Z m))
    calc ∫⁻ y, ENNReal.ofReal (Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m)) *
          ENNReal.ofReal (shearWeight w u y)
        ≤ ∫⁻ y, ENNReal.ofReal Cw * G (flowAt Zf t u y) := lintegral_mono fun y => by
          rw [hG, mul_left_comm, ← ENNReal.ofReal_mul hCw.le]
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hcw t ht u huT y))
      _ = ENNReal.ofReal Cw * ∫⁻ y, G (flowAt Zf t u y) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Cw * (Kc * ENNReal.ofReal (Cj * h ^ 2)) :=
          mul_le_mul' le_rfl ((hkc t ht u huT G hGm).trans (mul_le_mul' le_rfl hGi))
  have hωint : ∫⁻ y, ENNReal.ofReal (shearWeight w u y) = Mw := lintegral_shearWeight_eq hw u
  have hωuc : Continuous fun z : Phase d => shearWeight w u z := by
    unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  have hJm : ∀ m, Measurable fun y => ENNReal.ofReal
      (Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m)) * ENNReal.ofReal (shearWeight w u y) := by
    intro m
    have hωc := hωuc
    exact (ENNReal.measurable_ofReal.comp (continuous_Jmaj_left hM hfc t hΦc _).measurable).mul
      (ENNReal.measurable_ofReal.comp hωc.measurable)
  set X : ℝ≥0∞ := ENNReal.ofReal Cw * (Kc * ENNReal.ofReal (Cj * h ^ 2)) +
    ENNReal.ofReal (2 * h ^ 2) * Mw with hX
  have hXeq : X = ENNReal.ofReal (C0 * h ^ 2) := by
    rw [hX, ← ENNReal.ofReal_toReal hKc, ← ENNReal.ofReal_toReal hMw,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hCw.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), hC0]
    congr 1
    ring
  have hcard : (src.card : ℝ) ≤ N := by exact_mod_cast (card_finset_fin_le src)
  calc ∫⁻ y, ENNReal.ofReal (fineW δ h α M r₀ Zf t u src
          (Function.update Z i (flowAt Zf t u y)) i) * ENNReal.ofReal (shearWeight w u y)
      ≤ ∫⁻ y, ENNReal.ofReal (((N : ℝ) - 1)⁻¹) * ∑ m ∈ src,
        (ENNReal.ofReal (Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m)) *
            ENNReal.ofReal (shearWeight w u y) +
          ENNReal.ofReal (2 * h ^ 2) * ENNReal.ofReal (shearWeight w u y)) := lintegral_mono hpt
    _ = ENNReal.ofReal (((N : ℝ) - 1)⁻¹) * ∑ m ∈ src,
        ((∫⁻ y, ENNReal.ofReal (Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m)) *
            ENNReal.ofReal (shearWeight w u y)) + ENNReal.ofReal (2 * h ^ 2) * Mw) := by
        have hmeas : ∀ m ∈ src, AEMeasurable (fun y =>
            ENNReal.ofReal (Jmaj (N : ℝ) δ h α M r₀ Zf t (flowAt Zf t u y) (Z m)) *
              ENNReal.ofReal (shearWeight w u y) +
            ENNReal.ofReal (2 * h ^ 2) * ENNReal.ofReal (shearWeight w u y)) volume := fun m _ =>
          ((hJm m).add ((ENNReal.measurable_ofReal.comp hωuc.measurable).const_mul _)).aemeasurable
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ hmeas]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [lintegral_add_left (hJm m), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hωint]
    _ ≤ ENNReal.ofReal (((N : ℝ) - 1)⁻¹) * ∑ m ∈ src, X :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun m _ => add_le_add (hterm m) le_rfl)
    _ = ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * src.card * (C0 * h ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hXeq, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hNi, mul_assoc]
    _ ≤ ENNReal.ofReal ((2 * C0 + 1) * h ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hk : ((N : ℝ) - 1)⁻¹ * src.card ≤ 2 := by
          rw [inv_mul_le_iff₀ (by linarith)]; linarith
        nlinarith [sq_nonneg h, mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ C0 * h ^ 2)]

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
