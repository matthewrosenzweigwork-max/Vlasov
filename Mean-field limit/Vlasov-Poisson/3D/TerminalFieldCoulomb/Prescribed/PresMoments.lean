import Mathlib
import TerminalFieldCoulomb.Prescribed.Brownian3
import TerminalFieldCoulomb.Prescribed.PresFlowVolume

/-!
# Moments of the noise increments (for `pres_backward_equation`, the corresponding source passage)

For a three-dimensional Brownian motion `B` and `0 ≤ a ≤ b`, the noise increment
`N = √(2ν) (B_b - B_a)` (`ν ≥ 0`) satisfies (`E ΔW = 0`, `E ΔW ΔWᵀ = h I` in the source):

* `integral_nInc_coord`: `E N_i = 0`;
* `integral_nInc_mul`: `E N_i N_j = 2ν (b - a) δ_ij`;
* `integral_quad_nInc`: `E Q((0, N), (0, N)) = 2ν (b - a) Σ_i Q(e_i, e_i)` for every bilinear `Q`
  on phase space (`e_i = (0, eᵢ)`);
* `integral_norm_sq_nInc`: `E ‖N‖² = 6ν (b - a)`;
* `nInc_four`: `E ‖N‖⁴ ≤ 108 ν² (b - a)²`;
* `pathInt_four`: for a measurable continuous modification `g` of the noise path,
  `I = ∫ₐᵇ ‖g τ - g a‖ dτ` is measurable and `E I⁴ ≤ 108 ν² (b - a)⁶`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

/-! ### Velocity basis -/

/-- The velocity basis vectors `(0, eᵢ)` of phase space. -/
noncomputable def velE (i : Fin 3) : Phase := phase 0 (EuclideanSpace.single i 1)

theorem phase_zero_eq_sum (x : Space) : phase 0 x = ∑ i, x i • velE i := by
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  calc phase 0 x = velIn x := rfl
    _ = velIn (∑ i, x i • EuclideanSpace.single i (1 : ℝ)) := by rw [← hx]
    _ = ∑ i, x i • velE i := by rw [map_sum]; simp only [map_smul]; rfl

theorem quad_phase_zero (Q : Phase →L[ℝ] Phase →L[ℝ] ℝ) (x : Space) :
    Q (phase 0 x) (phase 0 x) = ∑ i, ∑ j, x i * x j * Q (velE j) (velE i) := by
  rw [phase_zero_eq_sum]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Real-valued helpers -/

theorem integrable_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (h0 : ∀ ω, 0 ≤ f ω) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal C) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ C := by
  refine ⟨⟨hf, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral]
    have e : ∀ ω, ‖f ω‖ₑ = ENNReal.ofReal (f ω) := fun ω => Real.enorm_of_nonneg (h0 ω)
    simp_rw [e]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hC).le

/-- `(∫ₐᵇ f)² ≤ (b - a) ∫ₐᵇ f²` for continuous `f`. -/
theorem sq_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    (∫ τ in a..b, f τ) ^ 2 ≤ (b - a) * ∫ τ in a..b, f τ ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hk : 0 < b - a := sub_pos.2 hlt
  set c := (∫ τ in a..b, f τ) / (b - a)
  have h0 : 0 ≤ ∫ τ in a..b, (f τ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun τ _ => sq_nonneg _
  have e : ∫ τ in a..b, (f τ - c) ^ 2 =
      (∫ τ in a..b, f τ ^ 2) - 2 * c * (∫ τ in a..b, f τ) + c ^ 2 * (b - a) := by
    have h1 : ∀ τ, (f τ - c) ^ 2 = (f τ ^ 2 - (2 * c) * f τ) + c ^ 2 := fun τ => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h0
  have hc : c * (b - a) = ∫ τ in a..b, f τ := div_mul_cancel₀ _ hk.ne'
  have : (∫ τ in a..b, f τ) ^ 2 = c ^ 2 * (b - a) * (b - a) := by rw [← hc]; ring
  nlinarith

/-- `(∫ₐᵇ f)⁴ ≤ (b - a)³ ∫ₐᵇ f⁴` for continuous `f`. -/
theorem four_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    (∫ τ in a..b, f τ) ^ 4 ≤ (b - a) ^ 3 * ∫ τ in a..b, f τ ^ 4 := by
  have hk : 0 ≤ b - a := sub_nonneg.2 hab
  have h1 := sq_intervalIntegral_le hf hab
  have h2 : (∫ τ in a..b, f τ ^ 2) ^ 2 ≤ (b - a) * ∫ τ in a..b, f τ ^ 4 := by
    have := sq_intervalIntegral_le (f := fun τ => f τ ^ 2) (hf.pow 2) hab
    have e : (∫ τ in a..b, (fun τ => f τ ^ 2) τ ^ 2) = ∫ τ in a..b, f τ ^ 4 := by
      congr 1; funext τ; ring
    rw [e] at this; exact this
  have h3 : 0 ≤ ∫ τ in a..b, f τ ^ 2 := intervalIntegral.integral_nonneg hab fun τ _ => sq_nonneg _
  calc (∫ τ in a..b, f τ) ^ 4 = ((∫ τ in a..b, f τ) ^ 2) ^ 2 := by ring
    _ ≤ ((b - a) * ∫ τ in a..b, f τ ^ 2) ^ 2 := by
        gcongr
    _ = (b - a) ^ 2 * (∫ τ in a..b, f τ ^ 2) ^ 2 := by ring
    _ ≤ (b - a) ^ 2 * ((b - a) * ∫ τ in a..b, f τ ^ 4) := by gcongr
    _ = (b - a) ^ 3 * ∫ τ in a..b, f τ ^ 4 := by ring

/-! ### Gaussian coordinates -/

section Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space}

theorem IsBrownian3.measurable_coord (hB : IsBrownian3 P Bm) (t : ℝ≥0) (k : Fin 3) :
    Measurable fun ω => Bm t ω k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp (hB.1 t)

theorem IsBrownian3.memLp_coord_incr (hB : IsBrownian3 P Bm) (s t : ℝ≥0) (k : Fin 3) :
    MemLp (fun ω => Bm t ω k - Bm s ω k) 2 P :=
  (hB.2.1 k).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_sub.memLp_two

theorem IsBrownian3.integral_coord_incr (hB : IsBrownian3 P Bm) (s t : ℝ≥0) (k : Fin 3) :
    ∫ ω, (Bm t ω k - Bm s ω k) ∂P = 0 := by
  have h := (hB.2.1 k).toIsPreBrownianReal.hasLaw_sub t s
  have := h.integral_eq
  simp only [Pi.sub_apply] at this
  rw [this, integral_id_gaussianReal]

theorem IsBrownian3.integral_coord_incr_sq (hB : IsBrownian3 P Bm) (s t : ℝ≥0) (k : Fin 3) :
    ∫ ω, (Bm t ω k - Bm s ω k) ^ 2 ∂P = (nndist (t : ℝ) (s : ℝ) : ℝ) := by
  have h := (hB.2.1 k).toIsPreBrownianReal.hasLaw_sub t s
  have := h.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
  simp only [comp_def, Pi.sub_apply] at this
  rw [this, HRS.integral_sq_gaussianReal_zero]
  rfl

theorem IsBrownian3.integral_coord_incr_mul (hB : IsBrownian3 P Bm) (s t : ℝ≥0) {k l : Fin 3}
    (hkl : k ≠ l) : ∫ ω, (Bm t ω k - Bm s ω k) * (Bm t ω l - Bm s ω l) ∂P = 0 := by
  have hφ : Measurable fun x : ℝ≥0 → ℝ => x t - x s := by fun_prop
  have hind := (hB.2.2.indepFun hkl).comp hφ hφ
  have := hind.integral_mul_eq_mul_integral
    ((hB.measurable_coord t k).sub (hB.measurable_coord s k)).aestronglyMeasurable
    ((hB.measurable_coord t l).sub (hB.measurable_coord s l)).aestronglyMeasurable
  simp only [Pi.mul_apply, comp_apply] at this
  rw [this, hB.integral_coord_incr, zero_mul]

theorem nndist_toNNReal_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (nndist ((b.toNNReal : ℝ≥0) : ℝ) ((a.toNNReal : ℝ≥0) : ℝ) : ℝ) = b - a := by
  rw [coe_nndist, Real.dist_eq, Real.coe_toNNReal _ (ha.trans hab), Real.coe_toNNReal _ ha,
    abs_of_nonneg (sub_nonneg.2 hab)]

/-! ### The noise increment -/

/-- The noise increment `√(2ν)(B_b - B_a)` (as an increment of `noisePath`). -/
noncomputable def nInc (Bm : ℝ≥0 → Ω → Space) (ν a b : ℝ) (ω : Ω) : Space :=
  noisePath Bm ν ω b - noisePath Bm ν ω a

theorem nInc_coord (ν a b : ℝ) (ω : Ω) (i : Fin 3) :
    nInc Bm ν a b ω i = Real.sqrt (2 * ν) * (Bm b.toNNReal ω i - Bm a.toNNReal ω i) := by
  simp [nInc, noisePath, mul_sub]

theorem IsBrownian3.measurable_nInc (hB : IsBrownian3 P Bm) (ν a b : ℝ) :
    Measurable (nInc Bm ν a b) :=
  (measurable_noisePath hB.1 ν b).sub (measurable_noisePath hB.1 ν a)

theorem IsBrownian3.memLp_nInc_coord (hB : IsBrownian3 P Bm) (ν a b : ℝ) (i : Fin 3) :
    MemLp (fun ω => nInc Bm ν a b ω i) 2 P := by
  simp_rw [nInc_coord]
  exact (hB.memLp_coord_incr _ _ i).const_mul _

theorem IsBrownian3.integral_nInc_coord (hB : IsBrownian3 P Bm) (ν a b : ℝ) (i : Fin 3) :
    ∫ ω, nInc Bm ν a b ω i ∂P = 0 := by
  simp_rw [nInc_coord]
  rw [integral_const_mul, hB.integral_coord_incr, mul_zero]

theorem IsBrownian3.integrable_nInc_mul (hB : IsBrownian3 P Bm) (ν a b : ℝ) (i j : Fin 3) :
    Integrable (fun ω => nInc Bm ν a b ω i * nInc Bm ν a b ω j) P :=
  (hB.memLp_nInc_coord ν a b i).integrable_mul (hB.memLp_nInc_coord ν a b j)

theorem IsBrownian3.integral_nInc_mul (hB : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (i j : Fin 3) :
    ∫ ω, nInc Bm ν a b ω i * nInc Bm ν a b ω j ∂P = if i = j then 2 * ν * (b - a) else 0 := by
  have e : ∀ ω, nInc Bm ν a b ω i * nInc Bm ν a b ω j = (2 * ν) *
      ((Bm b.toNNReal ω i - Bm a.toNNReal ω i) * (Bm b.toNNReal ω j - Bm a.toNNReal ω j)) := by
    intro ω
    rw [nInc_coord, nInc_coord]
    have : Real.sqrt (2 * ν) * Real.sqrt (2 * ν) = 2 * ν := Real.mul_self_sqrt (by linarith)
    calc _ = (Real.sqrt (2 * ν) * Real.sqrt (2 * ν)) *
          ((Bm b.toNNReal ω i - Bm a.toNNReal ω i) * (Bm b.toNNReal ω j - Bm a.toNNReal ω j)) := by
          ring
      _ = _ := by rw [this]
  simp_rw [e]
  rw [integral_const_mul]
  split_ifs with h
  · subst h
    simp_rw [← sq]
    rw [hB.integral_coord_incr_sq, nndist_toNNReal_eq ha hab]
  · rw [hB.integral_coord_incr_mul _ _ h, mul_zero]

/-- **The Itô covariance**: `E Q((0, N), (0, N)) = 2ν (b - a) Σᵢ Q(eᵢ, eᵢ)`. -/
theorem IsBrownian3.integral_quad_nInc (hB : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (Q : Phase →L[ℝ] Phase →L[ℝ] ℝ) :
    ∫ ω, Q (phase 0 (nInc Bm ν a b ω)) (phase 0 (nInc Bm ν a b ω)) ∂P =
      2 * ν * (b - a) * ∑ i, Q (velE i) (velE i) := by
  simp_rw [quad_phase_zero]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (hB.integrable_nInc_mul ν a b i j).mul_const _]
  simp_rw [integral_finset_sum _ fun j _ => (hB.integrable_nInc_mul ν a b _ j).mul_const _]
  simp_rw [integral_mul_const, hB.integral_nInc_mul hν ha hab]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), zero_mul])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]

theorem IsBrownian3.integral_norm_sq_nInc (hB : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ ω, ‖nInc Bm ν a b ω‖ ^ 2 ∂P = 6 * ν * (b - a) := by
  simp_rw [norm_sq_space]
  rw [integral_finset_sum _ fun i _ => by simpa [sq] using hB.integrable_nInc_mul ν a b i i]
  have : ∀ i, ∫ ω, nInc Bm ν a b ω i ^ 2 ∂P = 2 * ν * (b - a) := fun i => by
    simp_rw [sq]; rw [hB.integral_nInc_mul hν ha hab, if_pos rfl]
  simp_rw [this]
  simp; ring

theorem IsBrownian3.integrable_norm_sq_nInc (hB : IsBrownian3 P Bm) (ν a b : ℝ) :
    Integrable (fun ω => ‖nInc Bm ν a b ω‖ ^ 2) P := by
  simp_rw [norm_sq_space]
  exact integrable_finset_sum _ fun i _ => by simpa [sq] using hB.integrable_nInc_mul ν a b i i

/-- **Fourth moment of the noise increment**. -/
theorem IsBrownian3.nInc_four (hB : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ ω, ENNReal.ofReal (‖nInc Bm ν a b ω‖ ^ 4) ∂P ≤ ENNReal.ofReal (108 * ν ^ 2 * (b - a) ^ 2) := by
  set X : Ω → Space := fun ω => Bm b.toNNReal ω - Bm a.toNNReal ω with hX
  have hpt : ∀ ω, ‖nInc Bm ν a b ω‖ ^ 4 ≤ 12 * ν ^ 2 * ∑ k, (X ω k) ^ 4 := by
    intro ω
    have h1 : ‖nInc Bm ν a b ω‖ = Real.sqrt (2 * ν) * ‖X ω‖ := norm_noisePath_sub ν ω a b
    have h2 : Real.sqrt (2 * ν) ^ 2 = 2 * ν := Real.sq_sqrt (by linarith)
    have h4 := sum_sq_sq_le (fun k => X ω k)
    rw [← norm_sq_space] at h4
    have e : ‖nInc Bm ν a b ω‖ ^ 4 = (Real.sqrt (2 * ν) ^ 2) ^ 2 * (‖X ω‖ ^ 2) ^ 2 := by
      rw [h1]; ring
    rw [e, h2]
    have : 0 ≤ (2 * ν) ^ 2 := sq_nonneg _
    calc (2 * ν) ^ 2 * (‖X ω‖ ^ 2) ^ 2 ≤ (2 * ν) ^ 2 * (3 * ∑ k, X ω k ^ 4) := by gcongr
      _ = 12 * ν ^ 2 * ∑ k, X ω k ^ 4 := by ring
  have hm : ∀ k : Fin 3, Measurable fun ω => ENNReal.ofReal (X ω k ^ 4) := fun k =>
    ENNReal.measurable_ofReal.comp
      (((hB.measurable_coord _ k).sub (hB.measurable_coord _ k)).pow_const 4)
  calc ∫⁻ ω, ENNReal.ofReal (‖nInc Bm ν a b ω‖ ^ 4) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (12 * ν ^ 2) * ∑ k, ENNReal.ofReal (X ω k ^ 4) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (12 * ν ^ 2) * ∑ k, ∫⁻ ω, ENNReal.ofReal (X ω k ^ 4) ∂P := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hm k),
          lintegral_finsetSum _ fun k _ => hm k]
    _ = ENNReal.ofReal (12 * ν ^ 2) * ∑ _k : Fin 3, ENNReal.ofReal (3 * (b - a) ^ 2) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have := lintegral_incr_four hB k a.toNNReal b.toNNReal
        rw [nndist_toNNReal_eq ha hab] at this
        exact this
    _ = ENNReal.ofReal (108 * ν ^ 2 * (b - a) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

/-- **Fourth moment of the path integral of the noise**: for a measurable continuous
modification `g` of the noise path, `I = ∫ₐᵇ ‖g τ - g a‖ dτ` satisfies `E I⁴ ≤ 108 ν² (b-a)⁶`. -/
theorem IsBrownian3.pathInt_four (hB : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν)
    {g : Ω → C(ℝ, Space)} (hg : Measurable g) (hge : ∀ᵐ ω ∂P, ⇑(g ω) = noisePath Bm ν ω)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Measurable (fun ω => ∫ τ in a..b, ‖g ω τ - g ω a‖) ∧
      ∫⁻ ω, ENNReal.ofReal ((∫ τ in a..b, ‖g ω τ - g ω a‖) ^ 4) ∂P ≤
        ENNReal.ofReal (108 * ν ^ 2 * (b - a) ^ 6) := by
  have hk : 0 ≤ b - a := sub_nonneg.2 hab
  have hev : Continuous fun p : C(ℝ, Space) × ℝ => ‖p.1 p.2 - p.1 a‖ :=
    ((continuous_eval : Continuous fun p : C(ℝ, Space) × ℝ => p.1 p.2).sub
      ((continuous_eval_const a).comp continuous_fst)).norm
  have hIc : Continuous fun x : C(ℝ, Space) => ∫ τ in a..b, ‖x τ - x a‖ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hev a b
  refine ⟨hIc.measurable.comp hg, ?_⟩
  set F : Ω → ℝ → ℝ≥0∞ := fun ω τ => ENNReal.ofReal (‖g ω τ - g ω a‖ ^ 4) with hF
  have hFm : Measurable (uncurry F) := by
    have h1 : Measurable (uncurry fun τ ω => F ω τ) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω => ENNReal.continuous_ofReal.comp
          ((((g ω).continuous.sub continuous_const).norm).pow 4))
        (fun τ => (ENNReal.continuous_ofReal.comp
          ((((continuous_eval_const τ).sub (continuous_eval_const a)).norm).pow 4)).measurable.comp
          hg)
    have e : uncurry F = (uncurry fun τ ω => F ω τ) ∘ Prod.swap := by funext p; rfl
    rw [e]; exact h1.comp measurable_swap
  have hpt : ∀ ω, ENNReal.ofReal ((∫ τ in a..b, ‖g ω τ - g ω a‖) ^ 4) ≤
      ENNReal.ofReal ((b - a) ^ 3) * ∫⁻ τ in Ioc a b, F ω τ := by
    intro ω
    have hc : Continuous fun τ => ‖g ω τ - g ω a‖ := ((g ω).continuous.sub continuous_const).norm
    refine (ENNReal.ofReal_le_ofReal (four_intervalIntegral_le hc hab)).trans ?_
    have hc4 : Continuous fun τ => ‖g ω τ - g ω a‖ ^ 4 := hc.pow 4
    rw [ENNReal.ofReal_mul (pow_nonneg hk 3), intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal (hc4.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun τ => pow_nonneg (norm_nonneg _) 4)]
  have hinner : ∀ τ ∈ Ioc a b, ∫⁻ ω, F ω τ ∂P ≤ ENNReal.ofReal (108 * ν ^ 2 * (b - a) ^ 2) := by
    intro τ hτ
    have e : ∫⁻ ω, F ω τ ∂P = ∫⁻ ω, ENNReal.ofReal (‖nInc Bm ν a τ ω‖ ^ 4) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hge] with ω hω
      simp only [hF, nInc, hω]
    rw [e]
    refine (hB.nInc_four hν ha hτ.1.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (τ - a) ^ 2 ≤ (b - a) ^ 2 := pow_le_pow_left₀ (by linarith [hτ.1]) (by linarith [hτ.2]) 2
    have : 0 ≤ ν ^ 2 := sq_nonneg _
    nlinarith
  calc ∫⁻ ω, ENNReal.ofReal ((∫ τ in a..b, ‖g ω τ - g ω a‖) ^ 4) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((b - a) ^ 3) * (∫⁻ τ in Ioc a b, F ω τ) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal ((b - a) ^ 3) * ∫⁻ τ in Ioc a b, (∫⁻ ω, F ω τ ∂P) := by
        have hmeas : Measurable fun ω => ∫⁻ τ in Ioc a b, F ω τ :=
          Measurable.lintegral_prod_right' (f := uncurry F) hFm
        rw [lintegral_const_mul _ hmeas, lintegral_lintegral_swap hFm.aemeasurable]
    _ ≤ ENNReal.ofReal ((b - a) ^ 3) *
          ∫⁻ τ in Ioc a b, ENNReal.ofReal (108 * ν ^ 2 * (b - a) ^ 2) := by
        exact mul_le_mul_right (setLIntegral_mono measurable_const hinner) _
    _ = ENNReal.ofReal (108 * ν ^ 2 * (b - a) ^ 6) := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end Gaussian

end TerminalFieldCoulomb.Prescribed
