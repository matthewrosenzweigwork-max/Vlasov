module

public import KineticRiesz.Impl.LaneA.ThClassPairMoment
public import KineticRiesz.Impl.LaneA.ThClassMoment
public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Impl.LaneF.GridConv
public import KineticRiesz.Frozen.LaneF.CenteredKernel
public import KineticRiesz.Frozen.LaneF.AngAvgForce

/-!
# th:class TC-14 (l.4540-4549), author A: the conditional `r`-th moment of `n⁻¹ ∑_{j≠i} k_ij`

For `1 ≤ r ≤ 2` and `a r < p = d - q`, with `a = p/2 + e`:
`E[|n⁻¹ ∑_{j ≠ i} k_ij(z, Z_j)|^r] ≲ n^{1-r}`, uniformly in `n`, the grids, the flows and the time.

Source route (coordinator ruling, half 2 on the source route): eq:gridJ (F's staged `gridJ_bound`) gives
`|J(x,x')| ≲ D^{-a} ≤ 1 + D^{-a}` where `D > 0`, on a compact set with all radii `≥ δ`. Then:
- `D = 0` is a `μ_j`-null set (small-ball volume bound), so it is handled a.e.; no `0^{-a} = 0` branch is used;
- `∫ D^{-ar} dμ_j < ∞` (`lintegral_kernel_rpow_le`, staged R84);
- the centering term `‖∫ J dμ_j‖ ≤ ∫ ‖J‖ dμ_j` is the `r = 1` case of the same bound;
- eq:singlemoment (vector form `lintegral_moment_sum_le`, staged) gives the `n^{-r} ∑_j` step.

Provenance (reused unchanged): F's `gridJ_bound`, `gridDist_nonneg` (GridJ.lean), `measurable_rieszForce`
(GridConv.lean), `lintegral_norm_densMeas_le`, `exists_radius_bound` (DyadicMeans.lean); A's staged
`lintegral_kernel_rpow_le`, `continuous_gridDist_left` (ThClassPairMoment) and `lintegral_moment_sum_le`
(ThClassMoment, over B's `cond_singlemoment`).

Hypotheses on the density family (support in a compact `K` with radii `≥ δ`, `f ≤ M`, velocity support, unit
mass) are internal helper hypotheses. On the th:class chain they are discharged for `f j = compDens f₀ Ψ j t` by
TC-2 (l.3970-4044): `IsCompFlow.regular` gives the phase ball; `BumpForm` gives a compact initial support inside
`{angMom ≠ 0}`, hence radii `≥ 2δ` along `Φ` (conserved `ℓ_j`, bounded speeds, l.3971-3973), and `|Ψ - Φ| ≲ ε_n²`
(l.4035-4040) keeps radii `≥ δ` for large `n`. They are not hypotheses of the frozen `th_class`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory Set Filter Topology
open scoped ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

/-! ### 1. The diagonal `D = 0` is null -/

theorem densMeas_gridDist_le {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) {Rr R M ρ : ℝ}
    (hRr : 0 ≤ Rr) (hxR : ∀ j, planeRadius q hq j x ≤ Rr) (hM : 0 ≤ M) {f : Phase d → ℝ}
    (hf : Measurable f) (hfM : ∀ z, f z ≤ M) (hfR : ∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    densMeas f {z | gridDist q hq x z.1 ≤ ρ} ≤
      ENNReal.ofReal (M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
        (volume (Metric.closedBall (0 : Pos d) R)).toReal * ρ ^ (d - q)) := by
  have hDc := continuous_gridDist_left q hq x
  have hS : MeasurableSet {z : Phase d | gridDist q hq x z.1 ≤ ρ} :=
    measurableSet_le hDc.measurable measurable_const
  have h := lintegral_norm_densMeas_le (E := ℝ) q hq x hRr hxR hρ hρ1 zero_le_one hM hf hfM hfR
    (fun z => if gridDist q hq x z.1 ≤ ρ then 1 else 0) (fun z _ => by split_ifs <;> simp)
  calc densMeas f {z | gridDist q hq x z.1 ≤ ρ}
      = ∫⁻ z, ENNReal.ofReal ‖(if gridDist q hq x z.1 ≤ ρ then (1 : ℝ) else 0)‖ ∂(densMeas f) := by
        rw [← lintegral_indicator_one hS]
        refine lintegral_congr fun z => ?_
        by_cases hz : gridDist q hq x z.1 ≤ ρ
        · simp [hz]
        · simp [hz]
    _ ≤ _ := h
    _ = _ := by congr 1; ring

theorem densMeas_gridDist_eq_zero {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (x : Pos d)
    {Rr R M : ℝ} (hRr : 0 ≤ Rr) (hxR : ∀ j, planeRadius q hq j x ≤ Rr) (hM : 0 ≤ M)
    {f : Phase d → ℝ} (hf : Measurable f) (hfM : ∀ z, f z ≤ M) (hfR : ∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) :
    densMeas f {z | gridDist q hq x z.1 = 0} = 0 := by
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
      (volume (Metric.closedBall (0 : Pos d) R)).toReal := ⟨_, rfl⟩
  have hb : ∀ k : ℕ, densMeas f {z | gridDist q hq x z.1 = 0} ≤
      ENNReal.ofReal (K0 * ((1 / 2 : ℝ) ^ k) ^ (d - q)) := by
    intro k
    have h := densMeas_gridDist_le q hq x hRr hxR hM hf hfM hfR (ρ := (1 / 2 : ℝ) ^ k)
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    rw [← hK0] at h
    refine le_trans (measure_mono ?_) h
    intro z hz
    have hz' : gridDist q hq x z.1 = 0 := hz
    show gridDist q hq x z.1 ≤ (1 / 2 : ℝ) ^ k
    rw [hz']; positivity
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (K0 * ((1 / 2 : ℝ) ^ k) ^ (d - q))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).pow (d - q)
    rw [zero_pow (by omega)] at h1
    simpa using h1.const_mul K0
  exact le_antisymm (ge_of_tendsto' ht hb) bot_le

/-- `lintegral_kernel_rpow_le` with the kernel bound required only where `D > 0`. -/
theorem lintegral_kernel_rpow_le_of_pos {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (x : Pos d) {Rr R M C a r : ℝ} (hRr : 0 ≤ Rr) (hxR : ∀ j, planeRadius q hq j x ≤ Rr)
    (hM : 0 ≤ M) {f : Phase d → ℝ} (hf : Measurable f) (hfM : ∀ z, f z ≤ M)
    (hfR : ∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : 1 ≤ r)
    (har : a * r < ((d - q : ℕ) : ℝ)) {E : Type*} [NormedAddCommGroup E] (J : Pos d → E)
    (hJ : ∀ z, f z ≠ 0 → 0 < gridDist q hq x z.1 →
      ‖J z.1‖ ≤ C * (1 + gridDist q hq x z.1 ^ (-a))) :
    ∫⁻ z, ENNReal.ofReal (‖J z.1‖ ^ r) ∂(densMeas f) ≤
      ENNReal.ofReal C ^ r * 2 ^ (r - 1) * (densMeas f univ + (densMeas f univ + ENNReal.ofReal
        (M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
            (volume (Metric.closedBall (0 : Pos d) R)).toReal * 2 ^ (a * r) /
          (1 - (2 : ℝ) ^ (a * r - ((d - q : ℕ) : ℝ)))))) := by
  classical
  have hnull := densMeas_gridDist_eq_zero q hq hp x hRr hxR hM hf hfM hfR
  have hae : ∀ᵐ z ∂(densMeas f), ENNReal.ofReal (‖J z.1‖ ^ r) =
      ENNReal.ofReal (‖(fun y => if 0 < gridDist q hq x y then J y else 0) z.1‖ ^ r) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
    have hz' : gridDist q hq x z.1 ≠ 0 := hz
    have hD : 0 < gridDist q hq x z.1 := lt_of_le_of_ne (gridDist_nonneg q hq _ _) (Ne.symm hz')
    simp [hD]
  rw [lintegral_congr_ae hae]
  refine lintegral_kernel_rpow_le q hq x hRr hxR hM hf hfM hfR hC ha hr har
    (fun y => if 0 < gridDist q hq x y then J y else 0) fun z hz => ?_
  by_cases hD : 0 < gridDist q hq x z.1
  · simp only [hD, ↓reduceIte]; exact hJ z hz hD
  · simp only [hD, ↓reduceIte, norm_zero]
    exact mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg (gridDist_nonneg q hq _ _) _))

/-! ### 2. The `r`-th moment of `J(x, ·)` with constants uniform in `x`, `f` -/

/-- The explicit constant of `lintegral_kernel_rpow_le`, with total mass `m`. -/
noncomputable def kmBound (d q : ℕ) (C Rr R M a r : ℝ) (m : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal C ^ r * 2 ^ (r - 1) * (m + (m + ENNReal.ofReal
    (M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
        (volume (Metric.closedBall (0 : Pos d) R)).toReal * 2 ^ (a * r) /
      (1 - (2 : ℝ) ^ (a * r - ((d - q : ℕ) : ℝ))))))

theorem kmBound_ne_top (d q : ℕ) (C Rr R M a : ℝ) {r : ℝ} (hr : 1 ≤ r) {m : ℝ≥0∞} (hm : m ≠ ⊤) :
    kmBound d q C Rr R M a r m ≠ ⊤ := by
  unfold kmBound
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  · exact ENNReal.add_ne_top.2 ⟨hm, ENNReal.add_ne_top.2 ⟨hm, ENNReal.ofReal_ne_top⟩⟩

/-- **hJ hookup.** eq:gridJ on a compact `K` with radii `≥ δ` gives, with constants depending only on
`(d, q, s, K, δ)`, the bound `∫ ‖J(x,·)‖^r dμ_f ≤ kmBound … ` for every density `f` supported in `K` with radii
`≥ δ`, every `x ∈ K` with radii `≥ δ`, and every `1 ≤ r` with `a r < d - q`. -/
theorem exists_angAvgForce_moment (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d)
    (hp : 2 ≤ d - q) (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C Rr : ℝ, 0 ≤ C ∧ 0 ≤ Rr ∧ ∀ x ∈ K, (∀ j, δ ≤ planeRadius q hq j x) →
      ∀ (R M r : ℝ) (f : Phase d → ℝ), 0 ≤ M → Measurable f → (∀ z, f z ≤ M) →
      (∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) → (∀ z, f z ≠ 0 → z.1 ∈ K ∧ ∀ j, δ ≤ planeRadius q hq j z.1) →
      1 ≤ r → (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * r < ((d - q : ℕ) : ℝ) →
      ∫⁻ z, ENNReal.ofReal (‖angAvgForce s q hq x z.1‖ ^ r) ∂(densMeas f) ≤
        kmBound d q C Rr R M (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) r (densMeas f univ) := by
  obtain ⟨C0, hC0⟩ := gridJ_bound d q s hs0 hq hp K hK δ hδ
  obtain ⟨Rr, hRr0, hRr⟩ := exists_radius_bound q hq hK
  refine ⟨max C0 0, Rr, le_max_right _ _, hRr0, ?_⟩
  intro x hx hxδ R M r f hM hf hfM hfR hfK hr har
  have he : 0 ≤ orbitExcess d q s := by unfold orbitExcess; exact le_max_right _ _
  refine lintegral_kernel_rpow_le_of_pos q hq hp x hRr0 (hRr x hx) hM hf hfM hfR (le_max_right _ _)
    (by positivity) hr har _ fun z hz hD => ?_
  obtain ⟨hzK, hzδ⟩ := hfK z hz
  have h := (hC0 x hx z.1 hzK hxδ hzδ hD).2.2.1
  have ht := Real.rpow_nonneg (gridDist_nonneg q hq x z.1)
    (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))
  refine h.trans ?_
  exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) ht (le_max_right _ _)

/-! ### 3. Centering and measurability -/

theorem lintegral_centered_rpow_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : X → E) (w : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ y, ‖w • (g y - ∫ y', g y' ∂μ)‖ₑ ^ r ∂μ ≤
      ‖w‖ₑ ^ r * 2 ^ (r - 1) * (∫⁻ y, ‖g y‖ₑ ^ r ∂μ + μ univ * (∫⁻ y, ‖g y‖ₑ ∂μ) ^ r) := by
  have hr0 : 0 ≤ r := by linarith
  have hc : ‖∫ y', g y' ∂μ‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ ∂μ := enorm_integral_le_lintegral_enorm g
  have hpt : ∀ y, ‖w • (g y - ∫ y', g y' ∂μ)‖ₑ ^ r ≤
      ‖w‖ₑ ^ r * 2 ^ (r - 1) * (‖g y‖ₑ ^ r + (∫⁻ y, ‖g y‖ₑ ∂μ) ^ r) := by
    intro y
    calc ‖w • (g y - ∫ y', g y' ∂μ)‖ₑ ^ r = ‖w‖ₑ ^ r * ‖g y - ∫ y', g y' ∂μ‖ₑ ^ r := by
          rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hr0]
      _ ≤ ‖w‖ₑ ^ r * (‖g y‖ₑ + ∫⁻ y, ‖g y‖ₑ ∂μ) ^ r := by
          refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ hr0)
          exact enorm_sub_le.trans (add_le_add le_rfl hc)
      _ ≤ ‖w‖ₑ ^ r * (2 ^ (r - 1) * (‖g y‖ₑ ^ r + (∫⁻ y, ‖g y‖ₑ ∂μ) ^ r)) :=
          mul_le_mul' le_rfl (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr)
      _ = _ := by ring
  have hfin : ‖w‖ₑ ^ r * (2 : ℝ≥0∞) ^ (r - 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0 enorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  calc ∫⁻ y, ‖w • (g y - ∫ y', g y' ∂μ)‖ₑ ^ r ∂μ
      ≤ ∫⁻ y, ‖w‖ₑ ^ r * 2 ^ (r - 1) * (‖g y‖ₑ ^ r + (∫⁻ y, ‖g y‖ₑ ∂μ) ^ r) ∂μ := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_const_mul' _ _ hfin, lintegral_add_right _ measurable_const, lintegral_const,
          mul_comm (μ univ)]

theorem continuous_planeRotation_joint {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) :
    Continuous (fun p : (Fin q → ℝ) × Pos d => planeRotation q hq p.1 p.2) := by
  unfold planeRotation
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hc : ∀ c : Fin d, Continuous fun p : (Fin q → ℝ) × Pos d => p.2.ofLp c :=
    fun c => (continuous_apply c).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have ha : ∀ k : Fin q, Continuous fun p : (Fin q → ℝ) × Pos d => p.1 k :=
    fun k => (continuous_apply k).comp continuous_fst
  split_ifs
  · exact ((Real.continuous_cos.comp (ha _)).mul (hc _)).sub ((Real.continuous_sin.comp (ha _)).mul (hc _))
  · exact ((Real.continuous_sin.comp (ha _)).mul (hc _)).add ((Real.continuous_cos.comp (ha _)).mul (hc _))
  · exact hc _

theorem measurable_angAvgForce_right {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) :
    Measurable (fun x' : Pos d => angAvgForce s q hq x x') := by
  unfold angAvgForce
  have hf : StronglyMeasurable (Function.uncurry fun (x' : Pos d) (α : Fin q → ℝ) =>
      rieszForce s (x - planeRotation q hq α x')) := by
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable (rieszForce (d := d) s) := measurable_rieszForce s
    have h2 : Measurable (fun p : Pos d × (Fin q → ℝ) => x - planeRotation q hq p.2 p.1) :=
      (continuous_const.sub ((continuous_planeRotation_joint q hq).comp continuous_swap)).measurable
    exact h1.comp h2
  exact (hf.integral_prod_right (ν := volume.restrict
    (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))))).measurable.const_smul ((2 * Real.pi) ^ q)⁻¹

/-! ### 4. TC-14: the conditional moment bound -/

theorem ofReal_rpow_norm {E : Type*} [NormedAddCommGroup E] (v : E) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (‖v‖ ^ r) = ‖v‖ₑ ^ r := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr, ofReal_norm]

/-- **TC-14 (l.4540-4549), density-family form.** Uniformly in `n`, the weights `|w_j| ≤ W` and the densities
(supported in `K` with radii `≥ δ`, `f ≤ M`, velocity support in `B_R`, unit mass): for `z` with `z.1 ∈ K` and radii
`≥ δ`, `E‖n⁻¹ ∑_{j ∈ A} w_j (J(z.1, Z_j.1) - ∫ J(z.1, ·) dμ_j)‖^r ≤ C n^{1-r}` under `⊗_j μ_j`. -/
theorem cond_moment_le (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (R M W r : ℝ) (hM : 0 ≤ M)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (har : (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * r < ((d - q : ℕ) : ℝ)) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (n : ℕ) (f : Fin n → Phase d → ℝ) (w : Fin n → ℝ) (A : Finset (Fin n))
      (z : Phase d), (∀ j, Measurable (f j)) → (∀ j, IsProbabilityMeasure (densMeas (f j))) →
      (∀ j y, f j y ≤ M) → (∀ j y, f j y ≠ 0 → ‖y.2‖ ≤ R) →
      (∀ j y, f j y ≠ 0 → y.1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l y.1) → (∀ j, ‖w j‖ ≤ W) →
      z.1 ∈ K → (∀ l, δ ≤ planeRadius q hq l z.1) →
      ∫⁻ Z, ‖(n : ℝ)⁻¹ • ∑ j ∈ A, w j • (angAvgForce s q hq z.1 (Z j).1 -
          ∫ y, angAvgForce s q hq z.1 y.1 ∂(densMeas (f j)))‖ₑ ^ r
          ∂(Measure.pi fun j => densMeas (f j)) ≤
        (n : ℝ≥0∞) ^ (1 - r) * ENNReal.ofReal Cst := by
  classical
  obtain ⟨C, Rr, hC, hRr, hmom⟩ := exists_angAvgForce_moment d q s hs0 hq hp K hK δ hδ
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s with ha_def
  have he : 0 ≤ orbitExcess d q s := by unfold orbitExcess; exact le_max_right _ _
  have ha : 0 ≤ a := by positivity
  have hr0 : 0 ≤ r := by linarith
  have har1 : a * 1 < ((d - q : ℕ) : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr1 ha) har
  set Br := kmBound d q C Rr R M a r 1
  set B1 := kmBound d q C Rr R M a 1 1
  set Kj : ℝ≥0∞ := ENNReal.ofReal W ^ r * 2 ^ (r - 1) * (Br + 1 * B1 ^ r)
  set Kc : ℝ≥0∞ := (d : ℝ≥0∞) ^ r * 2 ^ r * Kj
  have hBr : Br ≠ ⊤ := kmBound_ne_top d q C Rr R M a hr1 ENNReal.one_ne_top
  have hB1 : B1 ≠ ⊤ := kmBound_ne_top d q C Rr R M a le_rfl ENNReal.one_ne_top
  have hKc : Kc ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ?_ ?_) (ENNReal.add_ne_top.2 ⟨hBr, ?_⟩))
    · exact ENNReal.rpow_ne_top_of_nonneg hr0 (ENNReal.natCast_ne_top d)
    · exact ENNReal.rpow_ne_top_of_nonneg hr0 ENNReal.ofNat_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg hr0 ENNReal.ofReal_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
    · exact ENNReal.mul_ne_top ENNReal.one_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0 hB1)
  refine ⟨Kc.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n f w A z hfm hprob hfM hfR hfK hW hzK hzδ
  have : ∀ j, IsProbabilityMeasure (densMeas (f j)) := hprob
  rw [ENNReal.ofReal_toReal hKc]
  -- the summands
  set g : Phase d → Pos d := fun y => angAvgForce s q hq z.1 y.1 with hg_def
  have hgm : Measurable g := (measurable_angAvgForce_right s q hq z.1).comp measurable_fst
  -- moment bounds for one density
  have hmomj : ∀ j (r' : ℝ), 1 ≤ r' → a * r' < ((d - q : ℕ) : ℝ) →
      ∫⁻ y, ‖g y‖ₑ ^ r' ∂(densMeas (f j)) ≤ kmBound d q C Rr R M a r' 1 := by
    intro j r' hr' har'
    have h := hmom z.1 hzK hzδ R M r' (f j) hM (hfm j) (hfM j) (hfR j) (hfK j) hr' har'
    rw [measure_univ] at h
    refine le_of_eq_of_le (lintegral_congr fun y => ?_) h
    exact (ofReal_rpow_norm _ (by linarith)).symm
  have hint : ∀ j, Integrable g (densMeas (f j)) := by
    intro j
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    show ∫⁻ y, ‖g y‖ₑ ∂(densMeas (f j)) < ⊤
    have h := hmomj j 1 le_rfl har1
    simp only [ENNReal.rpow_one] at h
    exact h.trans_lt hB1.lt_top
  set Kf : Fin n → Phase d → Pos d := fun j y => w j • (g y - ∫ y', g y' ∂(densMeas (f j)))
    with hKf_def
  have hKm : ∀ j, Measurable (Kf j) := fun j => (hgm.sub measurable_const).const_smul (w j)
  have hKi : ∀ j ∈ A, Integrable (Kf j) (densMeas (f j)) := fun j _ =>
    ((hint j).sub (integrable_const _)).smul (w j)
  have hKcent : ∀ j ∈ A, ∫ y, Kf j y ∂(densMeas (f j)) = 0 := by
    intro j _
    simp only [hKf_def]
    rw [integral_smul, integral_sub (hint j) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, smul_zero]
  have hKj : ∀ j, ∫⁻ y, ‖Kf j y‖ₑ ^ r ∂(densMeas (f j)) ≤ Kj := by
    intro j
    refine (lintegral_centered_rpow_le (densMeas (f j)) g (w j) hr1).trans ?_
    rw [measure_univ]
    have hw : ‖w j‖ₑ ≤ ENNReal.ofReal W := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hW j)
    have h1 : ∫⁻ y, ‖g y‖ₑ ∂(densMeas (f j)) ≤ B1 := by
      have h := hmomj j 1 le_rfl har1
      simp only [ENNReal.rpow_one] at h; exact h
    refine mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow hw hr0) le_rfl)
      (add_le_add (hmomj j r hr1 har) (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h1 hr0)))
  -- the singlemoment step
  have hsum := lintegral_moment_sum_le (fun j => densMeas (f j)) A Kf hKm hKi hKcent r hr1 hr2
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    simp only [Finset.sum_empty, smul_zero, enorm_zero]
    rw [ENNReal.zero_rpow_of_pos (by linarith), lintegral_zero]
    exact bot_le
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hninv : ‖((n : ℝ))⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
      ENNReal.ofReal_natCast]
  have hcoef : ((n : ℝ≥0∞)⁻¹) ^ r * (n : ℝ≥0∞) = (n : ℝ≥0∞) ^ (1 - r) := by
    rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, sub_eq_neg_add, ENNReal.rpow_add _ _ hn0 hnt,
      ENNReal.rpow_one]
  have hcard : (A.card : ℝ≥0∞) ≤ n := by
    have := Finset.card_le_univ A
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  calc ∫⁻ Z, ‖(n : ℝ)⁻¹ • ∑ j ∈ A, Kf j (Z j)‖ₑ ^ r ∂(Measure.pi fun j => densMeas (f j))
      = ((n : ℝ≥0∞)⁻¹) ^ r * ∫⁻ Z, ‖∑ j ∈ A, Kf j (Z j)‖ₑ ^ r
          ∂(Measure.pi fun j => densMeas (f j)) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0 (ENNReal.inv_ne_top.2 hn0))]
        refine lintegral_congr fun Z => ?_
        rw [enorm_smul, hninv, ENNReal.mul_rpow_of_nonneg _ _ hr0]
    _ ≤ ((n : ℝ≥0∞)⁻¹) ^ r * ((d : ℝ≥0∞) ^ r * 2 ^ r *
          ∑ j ∈ A, ∫⁻ y, ‖Kf j y‖ₑ ^ r ∂(densMeas (f j))) := mul_le_mul' le_rfl hsum
    _ ≤ ((n : ℝ≥0∞)⁻¹) ^ r * ((d : ℝ≥0∞) ^ r * 2 ^ r * ((n : ℝ≥0∞) * Kj)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        calc ∑ j ∈ A, ∫⁻ y, ‖Kf j y‖ₑ ^ r ∂(densMeas (f j)) ≤ ∑ _j ∈ A, Kj :=
              Finset.sum_le_sum fun j _ => hKj j
          _ = (A.card : ℝ≥0∞) * Kj := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ≥0∞) * Kj := mul_le_mul' hcard le_rfl
    _ = (n : ℝ≥0∞) ^ (1 - r) * Kc := by
        rw [← hcoef]; ring

/-- **TC-14 at the frozen carrier.** The same bound for `n⁻¹ ∑_{j ≠ i} k_ij(z, Z_j)` with the frozen
`centeredKernel … (angAvgForce s q hq)` (the full centered force `k_ij`, l.4083) and `μ_j = compDens f₀ Ψ j t`,
given `n ω_j ≤ W`. -/
theorem cond_moment_centeredKernel_le (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d)
    (hp : 2 ≤ d - q) (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (R M W r : ℝ)
    (hM : 0 ≤ M) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (har : (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * r < ((d - q : ℕ) : ℝ)) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (n N : ℕ) (side : Fin n → Fin q → ℕ) (f₀ : Phase d → ℝ)
      (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ) (i : Fin n) (z : Phase d),
      (∀ j, Measurable (compDens f₀ Ψ j t)) → (∀ j, IsProbabilityMeasure (densMeas (compDens f₀ Ψ j t))) →
      (∀ j y, compDens f₀ Ψ j t y ≤ M) → (∀ j y, compDens f₀ Ψ j t y ≠ 0 → ‖y.2‖ ≤ R) →
      (∀ j y, compDens f₀ Ψ j t y ≠ 0 → y.1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l y.1) →
      (∀ j, (n : ℝ) * gridWeight N side j ≤ W) →
      z.1 ∈ K → (∀ l, δ ≤ planeRadius q hq l z.1) →
      ∫⁻ Z, ‖(n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
          centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t z (Z j)‖ₑ ^ r
          ∂(Measure.pi fun j => densMeas (compDens f₀ Ψ j t)) ≤
        (n : ℝ≥0∞) ^ (1 - r) * ENNReal.ofReal Cst := by
  obtain ⟨Cst, hC0, hC⟩ := cond_moment_le d q s hs0 hq hp K hK δ hδ R M W r hM hr1 hr2 har
  refine ⟨Cst, hC0, fun n N side f₀ Ψ t i z hfm hprob hfM hfR hfK hW hzK hzδ => ?_⟩
  have hW' : ∀ j, ‖(n : ℝ) * gridWeight N side j‖ ≤ W := by
    intro j
    have h0 : 0 ≤ (n : ℝ) * gridWeight N side j := by
      unfold gridWeight; positivity
    rw [Real.norm_of_nonneg h0]; exact hW j
  exact hC n (fun j => compDens f₀ Ψ j t) (fun j => (n : ℝ) * gridWeight N side j)
    (Finset.univ.erase i) z hfm hprob hfM hfR hfK hW' hzK hzδ

end KineticRiesz.Impl.LaneA.ThClass
