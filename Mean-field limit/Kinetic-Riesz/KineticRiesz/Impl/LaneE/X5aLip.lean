module

public import KineticRiesz.Impl.LaneE.X5aU
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# th:main approximation chain, X5a.6 (source l.9196-9208)

"If `α > d-1`, `g` itself satisfies the Lipschitz part of eq:slabs, so `h_j = g` for `j` beyond its
Lipschitz constant, and the Lipschitz seminorms of `u_j` on the slabs are bounded by those of `g` on
neighbouring slabs plus `C/j` times the slab suprema."

* A finite slab-Lipschitz sum makes `g` globally Lipschitz with constant the sum (segment subdivision,
  `IntFlow.abs_sub_le_segment`), so `infConv g j = g` once `j` exceeds the sum.
* On a slab `D_ν`, increments of `g` between points whose velocities lie within `2` of `ν` are bounded
  by twice a neighbour sum `nbrLip g ν` of slab-Lipschitz seminorms, and `∑_ν nbrLip g ν` is at most a
  finite box count times `∑_ν slabLip g ν`.
* The cutoffs `χ_j`, `j ≥ 1`, have a common Lipschitz constant.

Result: `∃ Lu < ⊤, ∀ᶠ n, ∑_ν slabLip (u_n) ν ≤ Lu` with `u_n = uApprox g (n+1)` (only large `n` are
used downstream).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5a

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Global Lipschitz bound from the slab-Lipschitz sum -/

theorem slabLip_ne_top {g : Phase d → ℝ} (hΛ : (∑' ν, IntFlow.slabLip g ν) ≠ ⊤)
    (ν : Fin d → ℤ) : IntFlow.slabLip g ν ≠ ⊤ :=
  ne_top_of_le_ne_top hΛ (ENNReal.le_tsum ν)

/-- A finite slab-Lipschitz sum makes `g` globally Lipschitz, with constant the sum. -/
theorem lipschitzWith_of_slabLip {g : Phase d → ℝ} (hΛ : (∑' ν, IntFlow.slabLip g ν) ≠ ⊤) :
    LipschitzWith (∑' ν, IntFlow.slabLip g ν).toNNReal g := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have h := IntFlow.abs_sub_le_segment (slabLip_ne_top hΛ) hΛ (Z := z') (Z' := z) (v := z'.2)
    (R := 0) (E := ‖z - z'‖) le_rfl (by simp)
  have hle : (∑' ν, (IntFlow.velBox (0 + ‖z - z'‖ + 1) ν).indicator
      (fun _ => IntFlow.slabLip g ν) z'.2).toReal ≤ (∑' ν, IntFlow.slabLip g ν).toReal :=
    ENNReal.toReal_mono hΛ (ENNReal.tsum_le_tsum fun ν =>
      Set.indicator_le_self' (fun _ _ => zero_le) _)
  rw [Real.dist_eq, dist_eq_norm, ENNReal.coe_toNNReal_eq_toReal]
  calc |g z - g z'| ≤ ‖z - z'‖ * _ := h
    _ ≤ ‖z - z'‖ * (∑' ν, IntFlow.slabLip g ν).toReal :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = _ := mul_comm _ _

/-! ### Box counting -/

/-- The integer point `ν` as a velocity. -/
noncomputable def intVel (ν : Fin d → ℤ) : Pos d := WithLp.toLp 2 (fun i => (ν i : ℝ))

/-- Number of integer points `δ` with `|δ_i| ≤ ρ` for all `i`. -/
noncomputable def boxCount (d : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  ∑' δ : Fin d → ℤ, {δ : Fin d → ℤ | ∀ i, |(δ i : ℝ)| ≤ ρ}.indicator (fun _ => (1 : ℝ≥0∞)) δ

theorem boxCount_ne_top (ρ : ℝ) : boxCount d ρ ≠ ⊤ := by
  rw [boxCount, tsum_eq_sum (s := Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈ρ⌉) ⌈ρ⌉)]
  · refine ENNReal.sum_ne_top.2 fun δ _ => ?_
    by_cases h : δ ∈ {δ : Fin d → ℤ | ∀ i, |(δ i : ℝ)| ≤ ρ}
    · rw [indicator_of_mem h]; exact ENNReal.one_ne_top
    · rw [indicator_of_notMem h]; exact ENNReal.zero_ne_top
  · intro δ hδ
    refine indicator_of_notMem (fun h => hδ ?_) _
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := abs_le.1 (h i)
    have h2 := Int.le_ceil ρ
    rw [Finset.mem_Icc]
    constructor
    · have : (-(⌈ρ⌉ : ℝ)) ≤ (δ i : ℝ) := by linarith
      exact_mod_cast this
    · have : (δ i : ℝ) ≤ ⌈ρ⌉ := by linarith
      exact_mod_cast this

/-- Summing the velocity-box indicator sums over all integer centres costs a box count. -/
theorem tsum_tsum_velBox_le (ρ : ℝ) (c : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' ν, ∑' μ, (IntFlow.velBox ρ μ).indicator (fun _ => c μ) (intVel ν) ≤
      boxCount d (Real.sqrt (∑ _i : Fin d, ρ ^ 2)) * ∑' μ, c μ := by
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun μ => ?_
  rw [boxCount, ← ENNReal.tsum_mul_right]
  refine le_of_le_of_eq ?_ ((Equiv.subRight μ).tsum_eq (fun δ =>
    {δ : Fin d → ℤ | ∀ i, |(δ i : ℝ)| ≤ Real.sqrt (∑ _i : Fin d, ρ ^ 2)}.indicator
      (fun _ => (1 : ℝ≥0∞)) δ * c μ))
  refine ENNReal.tsum_le_tsum fun ν => ?_
  simp only [Equiv.subRight_apply]
  by_cases h : intVel ν ∈ IntFlow.velBox ρ μ
  · have h2 : ν - μ ∈ {δ : Fin d → ℤ | ∀ i, |(δ i : ℝ)| ≤ Real.sqrt (∑ _i : Fin d, ρ ^ 2)} :=
      fun i => by
        have h3 := IntFlow.velBox_subset ρ μ h
        rw [Metric.mem_closedBall, dist_eq_norm] at h3
        have h4 := (IntFlow.abs_coord_sub_le (intVel ν) (WithLp.toLp 2 (fun i => (μ i : ℝ))) i).trans h3
        simp only [Pi.sub_apply, Int.cast_sub]
        simpa [intVel] using h4
    rw [indicator_of_mem h, indicator_of_mem h2, one_mul]
  · rw [indicator_of_notMem h]; exact zero_le

/-! ### Neighbour sums -/

/-- `R₀ = √(∑_i 2²)` bounds `‖v - ν‖` when `|v_i - ν_i| ≤ 2` for all `i`. -/
noncomputable def R0 (d : ℕ) : ℝ := Real.sqrt (∑ _i : Fin d, (2 : ℝ) ^ 2)

/-- Neighbour sum of slab-Lipschitz seminorms around the slab `ν`. -/
noncomputable def nbrLip (g : Phase d → ℝ) (ν : Fin d → ℤ) : ℝ≥0∞ :=
  ∑' μ, (IntFlow.velBox (R0 d + 2 * R0 d + 1) μ).indicator (fun _ => IntFlow.slabLip g μ) (intVel ν)

theorem nbrLip_ne_top {g : Phase d → ℝ} (hΛ : (∑' ν, IntFlow.slabLip g ν) ≠ ⊤) (ν : Fin d → ℤ) :
    nbrLip g ν ≠ ⊤ :=
  ne_top_of_le_ne_top hΛ (ENNReal.tsum_le_tsum fun _ =>
    Set.indicator_le_self' (fun _ _ => zero_le) _)

theorem tsum_nbrLip_le (g : Phase d → ℝ) :
    ∑' ν, nbrLip g ν ≤
      boxCount d (Real.sqrt (∑ _i : Fin d, (R0 d + 2 * R0 d + 1) ^ 2)) *
        ∑' μ, IntFlow.slabLip g μ :=
  tsum_tsum_velBox_le _ _

theorem norm_sub_intVel_le {v : Pos d} {ν : Fin d → ℤ} {c : ℝ}
    (h : ∀ i, |v.ofLp i - (ν i : ℝ)| ≤ c) : ‖v - intVel ν‖ ≤ Real.sqrt (∑ _i : Fin d, c ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h' : ‖(v - intVel ν) i‖ ≤ c := by simpa [intVel, Real.norm_eq_abs] using h i
  exact pow_le_pow_left₀ (norm_nonneg _) h' 2

/-- Increments of `g` between points whose velocities lie within `2` of `ν` (coordinatewise). -/
theorem abs_sub_le_nbrLip {g : Phase d → ℝ} (hΛ : (∑' ν, IntFlow.slabLip g ν) ≠ ⊤)
    {ν : Fin d → ℤ} {Z Z' : Phase d} (hZ : ∀ i, |Z.2.ofLp i - (ν i : ℝ)| ≤ 2)
    (hZ' : ∀ i, |Z'.2.ofLp i - (ν i : ℝ)| ≤ 2) :
    |g Z' - g Z| ≤ 2 * (nbrLip g ν).toReal * ‖Z' - Z‖ := by
  have hL := slabLip_ne_top hΛ
  have hK := nbrLip_ne_top hΛ ν
  have hR : ‖Z.2 - intVel ν‖ ≤ R0 d := norm_sub_intVel_le hZ
  have hR' : ‖Z'.2 - intVel ν‖ ≤ R0 d := norm_sub_intVel_le hZ'
  have hR0 : 0 ≤ R0 d := Real.sqrt_nonneg _
  -- leg 1: from `Z` to `(Z'.1, Z.2)` inside the slab of `Z`
  have h1 : |g ((Z'.1, Z.2) : Phase d) - g Z| ≤ (nbrLip g ν).toReal * ‖Z' - Z‖ := by
    have hz : Z ∈ velocitySlab (IntFlow.roundIdx Z) := IntFlow.mem_slab_round Z
    have hw : ((Z'.1, Z.2) : Phase d) ∈ velocitySlab (IntFlow.roundIdx Z) := fun i => hz i
    have hd := IntFlow.dist_le_slabLip (hL _) hw hz
    rw [Real.dist_eq, dist_eq_norm] at hd
    have hWZ : ‖((Z'.1, Z.2) : Phase d) - Z‖ ≤ ‖Z' - Z‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
      exact max_le_max le_rfl (norm_nonneg _)
    have hmem : intVel ν ∈ IntFlow.velBox (R0 d + 2 * R0 d + 1) (IntFlow.roundIdx Z) :=
      IntFlow.mem_velBox_round (by linarith)
    have hLK : (IntFlow.slabLip g (IntFlow.roundIdx Z)).toReal ≤ (nbrLip g ν).toReal := by
      refine ENNReal.toReal_mono hK ?_
      calc IntFlow.slabLip g (IntFlow.roundIdx Z)
          = (IntFlow.velBox (R0 d + 2 * R0 d + 1) (IntFlow.roundIdx Z)).indicator
              (fun _ => IntFlow.slabLip g (IntFlow.roundIdx Z)) (intVel ν) :=
            (indicator_of_mem hmem (fun _ => IntFlow.slabLip g (IntFlow.roundIdx Z))).symm
        _ ≤ nbrLip g ν := ENNReal.le_tsum (f := fun μ =>
              (IntFlow.velBox (R0 d + 2 * R0 d + 1) μ).indicator
                (fun _ => IntFlow.slabLip g μ) (intVel ν)) _
    exact hd.trans (mul_le_mul hLK hWZ (norm_nonneg _) ENNReal.toReal_nonneg)
  -- leg 2: from `(Z'.1, Z.2)` to `Z'` (velocity change only)
  have h2 : |g Z' - g ((Z'.1, Z.2) : Phase d)| ≤ (nbrLip g ν).toReal * ‖Z' - Z‖ := by
    have hv : ‖Z'.2 - Z.2‖ ≤ 2 * R0 d := by
      calc ‖Z'.2 - Z.2‖ = ‖(Z'.2 - intVel ν) - (Z.2 - intVel ν)‖ := by
            rw [sub_sub_sub_cancel_right]
        _ ≤ ‖Z'.2 - intVel ν‖ + ‖Z.2 - intVel ν‖ := norm_sub_le _ _
        _ ≤ 2 * R0 d := by linarith
    have hnorm : ‖Z' - ((Z'.1, Z.2) : Phase d)‖ ≤ ‖Z'.2 - Z.2‖ := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
      exact max_le (norm_nonneg _) le_rfl
    have hseg := IntFlow.abs_sub_le_segment hL hΛ (Z := ((Z'.1, Z.2) : Phase d)) (Z' := Z')
      (v := intVel ν) (R := R0 d) (E := 2 * R0 d) (hnorm.trans hv) hR
    have h2' : ‖Z'.2 - Z.2‖ ≤ ‖Z' - Z‖ := by
      simpa only [Prod.snd_sub] using norm_snd_le (Z' - Z)
    calc |g Z' - g ((Z'.1, Z.2) : Phase d)|
        ≤ ‖Z' - ((Z'.1, Z.2) : Phase d)‖ * (nbrLip g ν).toReal := hseg
      _ ≤ ‖Z' - Z‖ * (nbrLip g ν).toReal :=
          mul_le_mul_of_nonneg_right (hnorm.trans h2') ENNReal.toReal_nonneg
      _ = (nbrLip g ν).toReal * ‖Z' - Z‖ := mul_comm _ _
  have h3 := abs_sub_le (g Z') (g ((Z'.1, Z.2) : Phase d)) (g Z)
  linarith

/-! ### Mollifier increments -/

theorem moll_eq_integral (r : ℝ) (h : Phase d → ℝ) (z : Phase d) :
    moll r h z = ∫ t, ker r t * h (z - t) := by
  simp only [moll, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem abs_moll_sub_le {r : ℝ} (hr : 0 < r) {h : Phase d → ℝ} (hh : Continuous h)
    {z z' : Phase d} {K : ℝ} (hK : ∀ t ∈ ball (0 : Phase d) r, |h (z - t) - h (z' - t)| ≤ K) :
    |moll r h z - moll r h z'| ≤ K := by
  have hint : ∀ w : Phase d, Integrable fun t => ker r t * h (w - t) := fun w =>
    ((contDiff_ker r).continuous.mul (hh.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f' := fun t => h (w - t)) (hasCompactSupport_ker hr))
  have hkint : Integrable (ker (d := d) r) :=
    (contDiff_ker r).continuous.integrable_of_hasCompactSupport (hasCompactSupport_ker hr)
  rw [moll_eq_integral, moll_eq_integral, ← integral_sub (hint z) (hint z')]
  calc |∫ t, (ker r t * h (z - t) - ker r t * h (z' - t))|
      ≤ ∫ t, ker r t * K := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hkint.mul_const K) (Eventually.of_forall fun t => ?_)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (ker_nonneg r t), Real.norm_eq_abs]
        by_cases ht : t ∈ ball (0 : Phase d) r
        · exact mul_le_mul_of_nonneg_left (hK t ht) (ker_nonneg r t)
        · have : ker r t = 0 := Function.notMem_support.1 fun hs => ht (support_ker_subset hr hs)
          simp [this]
    _ = K := by rw [integral_mul_const, integral_ker hr, one_mul]

/-! ### Uniform Lipschitz constant of the cutoffs -/

theorem cutJ_eq_smul (j : ℝ) (z : Phase d) : cutJ j z = cutJ 1 (j⁻¹ • z) := by
  simp only [cutJ, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, Real.norm_eq_abs, mul_pow,
    inv_pow, sq_abs, one_pow, div_one]
  congr 2 <;> rw [div_eq_inv_mul]

theorem exists_lipschitzWith_cutJ :
    ∃ L : ℝ≥0, ∀ j : ℝ, 1 ≤ j → LipschitzWith L (cutJ (d := d) j) := by
  have hcs : HasCompactSupport (cutJ (d := d) 1) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) 2) fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact cutJ_of_gt one_pos (by rw [mul_one]; exact hz)
  obtain ⟨L, hL⟩ := (contDiff_cutJ (d := d) 1).lipschitzWith_of_hasCompactSupport hcs (by simp)
  refine ⟨L, fun j hj => ?_⟩
  have hfun : cutJ (d := d) j = cutJ 1 ∘ fun z => j⁻¹ • z :=
    funext fun z => cutJ_eq_smul j z
  rw [hfun]
  refine (hL.comp (lipschitzWith_smul j⁻¹)).weaken ?_
  have : ‖j⁻¹‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_inv, Real.norm_of_nonneg (by linarith),
      NNReal.coe_one]
    exact inv_le_one_of_one_le₀ hj
  calc L * ‖j⁻¹‖₊ ≤ L * 1 := mul_le_mul_of_nonneg_left this zero_le
    _ = L := mul_one L

/-! ### X5a.6 -/

theorem slabLip_le_ofReal {f : Phase d → ℝ} {ν : Fin d → ℤ} {C : ℝ}
    (h : ∀ z ∈ velocitySlab ν, ∀ z' ∈ velocitySlab ν, dist (f z) (f z') ≤ C * dist z z') :
    IntFlow.slabLip f ν ≤ ENNReal.ofReal C := by
  unfold IntFlow.slabLip
  refine iSup₂_le fun z hz => iSup₂_le fun z' hz' => iSup_le fun _ => ENNReal.div_le_of_le_mul ?_
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul' dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (h z hz z' hz')

theorem le_toReal_iSup_slab {g : Phase d → ℝ} {ν : Fin d → ℤ}
    (hS : (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) ≠ ⊤) {z : Phase d}
    (hz : z ∈ velocitySlab ν) : g z ≤ (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hS).1
    (le_iSup₂ (f := fun z (_ : z ∈ velocitySlab ν) => ENNReal.ofReal (g z)) z hz)

/-- Slab-wise bound (l.9203-9208): for `j ≥ 1` beyond the slab-Lipschitz sum of `g`,
`slabLip u_j ν ≤ 2 nbrLip g ν + L_χ · sup_{D_ν} g`. -/
theorem slabLip_uApprox_le {g : Phase d → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) ≠ ⊤)
    (hΛ : (∑' ν, IntFlow.slabLip g ν) ≠ ⊤) {Lc : ℝ≥0}
    (hLc : ∀ j : ℝ, 1 ≤ j → LipschitzWith Lc (cutJ (d := d) j)) {j : ℝ} (hj1 : 1 ≤ j)
    (hjL : (∑' ν, IntFlow.slabLip g ν).toReal ≤ j) (ν : Fin d → ℤ) :
    IntFlow.slabLip (uApprox g j) ν ≤
      2 * nbrLip g ν + Lc * ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z) := by
  have hj : 0 < j := by linarith
  have hSν : (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) ≠ ⊤ :=
    ne_top_of_le_ne_top hS
      (ENNReal.le_tsum (f := fun ν => ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) ν)
  have hK := nbrLip_ne_top hΛ ν
  have hinf : infConv g j = g := funext (infConv_eq_of_lipschitz hg (lipschitzWith_of_slabLip hΛ)
    (by rwa [ENNReal.coe_toNNReal_eq_toReal]))
  have hr : 0 < 1 / j ^ 2 := by positivity
  have hr1 : 1 / j ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hgc : Continuous g := (lipschitzWith_of_slabLip hΛ).continuous
  refine (slabLip_le_ofReal (C := 2 * (nbrLip g ν).toReal +
    Lc * (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)).toReal) fun z hz z' hz' => ?_).trans ?_
  · have hm : |mSm g j z - mSm g j z'| ≤ 2 * (nbrLip g ν).toReal * dist z z' := by
      simp only [mSm, hinf, sub_sub_sub_cancel_right]
      refine abs_moll_sub_le hr hgc fun t ht => ?_
      have ht2 : ∀ i, |t.2.ofLp i| ≤ 1 := fun i => (IntFlow.abs_coord_le t.2 i).trans
        ((norm_snd_le t).trans ((mem_ball_zero_iff.1 ht).le.trans hr1))
      have hb : ∀ w ∈ velocitySlab ν, ∀ i, |(w - t).2.ofLp i - (ν i : ℝ)| ≤ 2 := fun w hw i => by
        have h0 : |w.2.ofLp i - (ν i : ℝ)| ≤ 1 := hw i
        simp only [Prod.snd_sub, WithLp.ofLp_sub, Pi.sub_apply]
        calc |w.2.ofLp i - t.2.ofLp i - (ν i : ℝ)| = |(w.2.ofLp i - ν i) - t.2.ofLp i| := by
              ring_nf
          _ ≤ |w.2.ofLp i - ν i| + |t.2.ofLp i| := abs_sub _ _
          _ ≤ 2 := by linarith [ht2 i]
      have := abs_sub_le_nbrLip (g := g) hΛ (hb z hz) (hb z' hz')
      rwa [abs_sub_comm, sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm] at this
    have hz'S := le_toReal_iSup_slab hSν hz'
    have hζ : zetaF j (mSm g j z') ≤ (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)).toReal :=
      (zetaF_le hj.le _).trans (max_le ((mSm_le hg hj z').trans (by rw [hinf]; exact hz'S))
        ENNReal.toReal_nonneg)
    have hζ0 := zetaF_nonneg hj.le (mSm g j z')
    have hc := (hLc j hj1).dist_le_mul z z'
    have hζL := (lipschitzWith_zetaF j).dist_le_mul (mSm g j z) (mSm g j z')
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hζL
    rw [Real.dist_eq] at hc
    rw [Real.dist_eq, uApprox, uApprox]
    have e : cutJ j z * zetaF j (mSm g j z) - cutJ j z' * zetaF j (mSm g j z') =
        cutJ j z * (zetaF j (mSm g j z) - zetaF j (mSm g j z')) +
          (cutJ j z - cutJ j z') * zetaF j (mSm g j z') := by ring
    rw [e]
    have hcz0 := cutJ_nonneg j z
    have hcz1 := cutJ_le_one j z
    calc |cutJ j z * (zetaF j (mSm g j z) - zetaF j (mSm g j z')) +
          (cutJ j z - cutJ j z') * zetaF j (mSm g j z')|
        ≤ |cutJ j z * (zetaF j (mSm g j z) - zetaF j (mSm g j z'))| +
          |(cutJ j z - cutJ j z') * zetaF j (mSm g j z')| := abs_add_le _ _
      _ = cutJ j z * |zetaF j (mSm g j z) - zetaF j (mSm g j z')| +
          |cutJ j z - cutJ j z'| * zetaF j (mSm g j z') := by
          rw [abs_mul, abs_mul, abs_of_nonneg hcz0, abs_of_nonneg hζ0]
      _ ≤ 1 * (2 * (nbrLip g ν).toReal * dist z z') +
          (Lc * dist z z') * (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)).toReal :=
          add_le_add (mul_le_mul hcz1 (hζL.trans hm) (abs_nonneg _) zero_le_one)
            (mul_le_mul hc hζ hζ0 (by positivity))
      _ = (2 * (nbrLip g ν).toReal +
          Lc * (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)).toReal) * dist z z' := by ring
  · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal hK, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_toReal hSν, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]

/-- X5a.6. If `g ≥ 0` has finite slab-supremum and slab-Lipschitz sums (eq:slabs), the
approximations `u_n = uApprox g (n+1)` have uniformly bounded slab-Lipschitz sums for all large `n`. -/
theorem exists_slabLip_uApprox_le {g : Phase d → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hΛ : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
        ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤) :
    ∃ Lu : ℝ≥0∞, Lu < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
        edist (uApprox g ((n : ℝ) + 1) z) (uApprox g ((n : ℝ) + 1) z') / edist z z') ≤ Lu := by
  have hΛ' : (∑' ν, IntFlow.slabLip g ν) ≠ ⊤ := hΛ.ne
  obtain ⟨Lc, hLc⟩ := exists_lipschitzWith_cutJ (d := d)
  refine ⟨2 * (boxCount d (Real.sqrt (∑ _i : Fin d, (R0 d + 2 * R0 d + 1) ^ 2)) *
      ∑' μ, IntFlow.slabLip g μ) + Lc * ∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z),
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num)
      (ENNReal.mul_lt_top (boxCount_ne_top _).lt_top hΛ), ENNReal.mul_lt_top ENNReal.coe_lt_top hS⟩,
    ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (∑' ν, IntFlow.slabLip g ν).toReal
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  change (∑' ν, IntFlow.slabLip (uApprox g ((n : ℝ) + 1)) ν) ≤ _
  calc (∑' ν, IntFlow.slabLip (uApprox g ((n : ℝ) + 1)) ν)
      ≤ ∑' ν, (2 * nbrLip g ν + Lc * ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) :=
        ENNReal.tsum_le_tsum fun ν =>
          slabLip_uApprox_le hg hS.ne hΛ' hLc (by linarith) (by linarith) ν
    _ = 2 * ∑' ν, nbrLip g ν +
        Lc * ∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (tsum_nbrLip_le g) zero_le) le_rfl

end KineticRiesz.Impl.LaneE.X5a
