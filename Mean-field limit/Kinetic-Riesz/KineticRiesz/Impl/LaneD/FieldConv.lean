module

public import KineticRiesz.Impl.LaneA.FieldSmooth
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# lem:local, node N3a: convolution with a locally integrable kernel of at most linear growth (lane D)

Source: proof of lem:local, l.9619-9631 (`∂^β F = -(χ g_s) * χ_ε * ∇∂^β ρ - …`,
`‖∂^β F‖_∞ ≤ C B`). The frozen field is `rieszFieldSmooth s f = -∫ g_s(y) ∇ρ(x - y) dy`
with `g_s = rieszPotential s`.

We work with a measurable kernel `g` satisfying `|g y| ≤ c (nearOne β y + (1 + ‖y‖))` with
`β + 1 < d`; by `abs_rieszPotential_le_kernel` this holds for `g_s` on the whole range of
lem:local, `0 < s < d` or `s = 0, d ≥ 2`. For every `G` whose derivatives of all orders decay like
`(1 + ‖x‖)^{-N}`, `N > d + 1`:

* `conv g G x = ∫ y, g y • G (x - y)`;
* `hasFDerivAt_conv`: `D (conv g G) = conv g (D G)`;
* `contDiff_conv`: `conv g G` is `C^∞`;
* `iteratedFDeriv_conv`: `D^k (conv g G) = conv g (D^k G)`;
* `norm_conv_le`: for a kernel bounded off the unit ball, `|g| ≤ c (nearOne β + 1)`,
  `‖conv g G x‖ ≤ c (A · nearConst d β + I)` when `‖G‖ ≤ A` and `∫ ‖G‖ ≤ I`;
* `rieszFieldSmooth_eq_neg_conv`: `rieszFieldSmooth s f = -conv g_s (∇ρ_f)` (definitional).

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneD.FieldConv

open KineticRiesz.LaneA

variable {d : ℕ}

/-! ### Weights -/

/-- The decay weight `(1 + ‖x₀ - y‖)^{-N}` is integrable in `y` for `N > d`. -/
theorem integrable_weight {N : ℝ} (hN : (d : ℝ) < N) (x₀ : Pos d) :
    Integrable (fun y : Pos d => (1 + ‖x₀ - y‖) ^ (-N)) := by
  have h := integrable_one_add_norm (E := Pos d) (μ := volume) (r := N)
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hN)
  refine (h.comp_sub_right x₀).congr (ae_of_all _ fun y => ?_)
  simp only [norm_sub_rev y x₀]

theorem weight_le_one {N : ℝ} (hN : 0 ≤ N) (z : Pos d) : (1 + ‖z‖) ^ (-N) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith)

theorem weight_nonneg (N : ℝ) (z : Pos d) : 0 ≤ (1 + ‖z‖) ^ (-N) :=
  Real.rpow_nonneg (by linarith [norm_nonneg z]) _

/-- Shift of the weight within a unit ball: `(1+‖x-y‖)^{-N} ≤ 2^N (1+‖x₀-y‖)^{-N}`. -/
theorem weight_shift_le {N : ℝ} (hN : 0 ≤ N) {x x₀ y : Pos d} (hx : x ∈ ball x₀ 1) :
    (1 + ‖x - y‖) ^ (-N) ≤ 2 ^ N * (1 + ‖x₀ - y‖) ^ (-N) := by
  have hxx : ‖x - x₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hx
  have htri : ‖x₀ - y‖ ≤ ‖x - x₀‖ + ‖x - y‖ := by
    calc ‖x₀ - y‖ = ‖-(x - x₀) + (x - y)‖ := by congr 1; abel
      _ ≤ ‖-(x - x₀)‖ + ‖x - y‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + ‖x - y‖ := by rw [norm_neg]
  have hpos : 0 < (1 + ‖x₀ - y‖) / 2 := by positivity
  have hle : (1 + ‖x₀ - y‖) / 2 ≤ 1 + ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  calc (1 + ‖x - y‖) ^ (-N) ≤ ((1 + ‖x₀ - y‖) / 2) ^ (-N) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
    _ = 2 ^ N * (1 + ‖x₀ - y‖) ^ (-N) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]

/-- Peetre-type bound: `1 + ‖y‖ ≤ (1 + ‖x₀‖)(1 + ‖x₀ - y‖)`. -/
theorem one_add_norm_le_mul (x₀ y : Pos d) : 1 + ‖y‖ ≤ (1 + ‖x₀‖) * (1 + ‖x₀ - y‖) := by
  have h : ‖y‖ ≤ ‖x₀‖ + ‖x₀ - y‖ := by
    calc ‖y‖ = ‖x₀ - (x₀ - y)‖ := by congr 1; abel
      _ ≤ ‖x₀‖ + ‖x₀ - y‖ := norm_sub_le _ _
  nlinarith [mul_nonneg (norm_nonneg x₀) (norm_nonneg (x₀ - y))]

/-- Linear growth against the weight: `(1+‖y‖)(1+‖x₀-y‖)^{-N} ≤ (1+‖x₀‖)(1+‖x₀-y‖)^{-(N-1)}`. -/
theorem linear_mul_weight_le (N : ℝ) (x₀ y : Pos d) :
    (1 + ‖y‖) * (1 + ‖x₀ - y‖) ^ (-N) ≤ (1 + ‖x₀‖) * (1 + ‖x₀ - y‖) ^ (-(N - 1)) := by
  have hb : 0 < 1 + ‖x₀ - y‖ := by positivity
  have he : (1 + ‖x₀ - y‖) ^ (-(N - 1)) = (1 + ‖x₀ - y‖) * (1 + ‖x₀ - y‖) ^ (-N) := by
    rw [show -(N - 1) = 1 + -N by ring, Real.rpow_add hb, Real.rpow_one]
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_norm_le_mul x₀ y) (weight_nonneg N _)

/-- Lebesgue measure on `Pos d` is invariant under `x ↦ -x`. -/
instance volume_isNegInvariant : (volume : Measure (Pos d)).IsNegInvariant :=
  ⟨by rw [Measure.neg]; exact (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving.map_eq⟩

/-! ### Kernel bounds -/

/-- The Riesz potential on the range of lem:local satisfies the kernel bound. -/
theorem abs_rieszPotential_le_kernel {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ β c : ℝ, β + 1 < d ∧ 0 ≤ c ∧
      ∀ y : Pos d, |rieszPotential s y| ≤ c * (nearOne β y + (1 + ‖y‖)) := by
  rcases hs with ⟨hs0, hsd⟩ | ⟨rfl, hd⟩
  · refine ⟨s - 1, 1 / s, by linarith, by positivity, fun y => ?_⟩
    have hne : s ≠ 0 := hs0.ne'
    simp only [rieszPotential, hne, ↓reduceIte]
    rw [abs_div, abs_of_pos hs0, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    unfold nearOne
    split_ifs with h
    · have : -((s - 1) + 1) = -s := by ring
      rw [this, div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y]) (by positivity)
    · push Not at h
      have h1 : ‖y‖ ^ (-s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith)
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y]) (by positivity)
  · refine ⟨-1 / 2, 2, ?_, by norm_num, fun y => ?_⟩
    · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    simp only [rieszPotential, ↓reduceIte, abs_neg]
    unfold nearOne
    have hn := norm_nonneg y
    split_ifs with h
    · rw [show -(-1 / 2 + 1 : ℝ) = -(1 / 2) by ring]
      rcases hn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.log_zero, abs_zero]; positivity
      · have hlog : Real.log ‖y‖ ≤ 0 := Real.log_nonpos hn h
        rw [abs_of_nonpos hlog]
        have hr : 0 < ‖y‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hpos _
        have h1 := Real.log_le_sub_one_of_pos hr
        rw [Real.log_rpow hpos] at h1
        nlinarith
    · push Not at h
      have hlog : 0 ≤ Real.log ‖y‖ := Real.log_nonneg h.le
      rw [abs_of_nonneg hlog]
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖y‖)
      linarith

theorem measurable_rieszPotential (s : ℝ) : Measurable (rieszPotential (d := d) s) := by
  unfold rieszPotential
  split_ifs
  · exact (measurable_norm.log).neg
  · exact (measurable_norm.pow_const _).div_const _

/-- `|g| · weight` is integrable for a kernel of at most linear growth and `N > d + 1`. -/
theorem integrable_abs_kernel_mul_weight (hd : 1 ≤ d) {g : Pos d → ℝ} (hgm : Measurable g)
    {β c N : ℝ} (hβ : β + 1 < d) (hc : 0 ≤ c)
    (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N) (x₀ : Pos d) :
    Integrable (fun y : Pos d => |g y| * (1 + ‖x₀ - y‖) ^ (-N)) := by
  have hN0 : 0 ≤ N := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hn : Integrable (nearOne (d := d) β) := integrable_nearOne hd hβ
  have hw := integrable_weight (d := d) (N := N - 1) (by linarith) x₀
  refine Integrable.mono' ((hn.add (hw.const_mul (1 + ‖x₀‖))).const_mul c) ?_
    (ae_of_all _ fun y => ?_)
  · exact ((continuous_abs.measurable.comp hgm).mul
      ((measurable_const.add (measurable_const.sub measurable_id).norm).pow_const _)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (weight_nonneg N _))]
    have hw1 := weight_le_one (d := d) hN0 (x₀ - y)
    have hw0 := weight_nonneg (d := d) N (x₀ - y)
    have hn0 := nearOne_nonneg (d := d) β y
    have hlin := linear_mul_weight_le N x₀ y
    calc |g y| * (1 + ‖x₀ - y‖) ^ (-N)
        ≤ c * (nearOne β y + (1 + ‖y‖)) * (1 + ‖x₀ - y‖) ^ (-N) :=
          mul_le_mul_of_nonneg_right (hg y) hw0
      _ = c * (nearOne β y * (1 + ‖x₀ - y‖) ^ (-N) + (1 + ‖y‖) * (1 + ‖x₀ - y‖) ^ (-N)) := by
          ring
      _ ≤ c * (nearOne β y * 1 + (1 + ‖x₀‖) * (1 + ‖x₀ - y‖) ^ (-(N - 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw1 hn0) hlin) hc
      _ = c * (nearOne β y + (1 + ‖x₀‖) * (1 + ‖x₀ - y‖) ^ (-(N - 1))) := by ring

/-! ### Decaying functions -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Decay of all derivatives: `G` is `C^∞` and `‖D^k G x‖ ≤ C_k (1 + ‖x‖)^{-N}`. -/
@[expose] def DecayAll (N : ℝ) (G : Pos d → F) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ C * (1 + ‖x‖) ^ (-N)

theorem DecayAll.fderiv {N : ℝ} {G : Pos d → F} (hG : DecayAll N G) :
    DecayAll N (fderiv ℝ G) := by
  refine ⟨hG.1.fderiv_right (by simp), fun k => ?_⟩
  obtain ⟨C, hC⟩ := hG.2 (k + 1)
  exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩

theorem DecayAll.bound {N : ℝ} {G : Pos d → F} (hG : DecayAll N G) :
    ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ (-N) := by
  obtain ⟨C, hC⟩ := hG.2 0
  exact ⟨C, fun x => by simpa only [norm_iteratedFDeriv_zero] using hC x⟩

theorem DecayAll.continuous {N : ℝ} {G : Pos d → F} (hG : DecayAll N G) : Continuous G :=
  hG.1.continuous

theorem DecayAll.integrable {N : ℝ} (hN : (d : ℝ) < N) {G : Pos d → F} (hG : DecayAll N G) :
    Integrable G := by
  obtain ⟨C, hC⟩ := hG.bound
  have h := (integrable_weight (d := d) hN 0).const_mul C
  refine h.mono' hG.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa [zero_sub, norm_neg] using hC x

/-! ### The convolution -/

/-- Convolution with the kernel `g`. -/
@[expose] noncomputable def conv (g : Pos d → ℝ) (G : Pos d → F) (x : Pos d) : F :=
  ∫ y, g y • G (x - y)

/-- The frozen field is minus the convolution of `g_s` with `∇ρ` (definitional). -/
theorem rieszFieldSmooth_eq_neg_conv (s : ℝ) (f : Phase d → ℝ) (x : Pos d) :
    rieszFieldSmooth s f x = -conv (rieszPotential s) (gradient (spatialDensity f)) x := rfl

section Kernel

variable {g : Pos d → ℝ} {β c N : ℝ}

theorem integrable_conv_integrand (hd : 1 ≤ d) (hgm : Measurable g) (hβ : β + 1 < d) (hc : 0 ≤ c)
    (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N)
    {G : Pos d → F} (hGc : Continuous G) {C : ℝ}
    (hC : ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ (-N)) (x : Pos d) :
    Integrable (fun y => g y • G (x - y)) := by
  refine Integrable.mono'
    ((integrable_abs_kernel_mul_weight hd hgm hβ hc hg hN x).const_mul C) ?_
    (ae_of_all _ fun y => ?_)
  · exact (hgm.aestronglyMeasurable.smul
      (hGc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · rw [norm_smul, Real.norm_eq_abs]
    calc |g y| * ‖G (x - y)‖ ≤ |g y| * (C * (1 + ‖x - y‖) ^ (-N)) :=
          mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
      _ = C * (|g y| * (1 + ‖x - y‖) ^ (-N)) := by ring

theorem hasFDerivAt_conv [CompleteSpace F] (hd : 1 ≤ d) (hgm : Measurable g) (hβ : β + 1 < d)
    (hc : 0 ≤ c) (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N)
    {G : Pos d → F} (hG : DecayAll N G) (x₀ : Pos d) :
    HasFDerivAt (conv g G) (conv g (fderiv ℝ G) x₀) x₀ := by
  have hN0 : 0 ≤ N := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hdiff : Differentiable ℝ G := hG.1.differentiable (by simp)
  have hGc : Continuous G := hdiff.continuous
  have hG'c : Continuous (fderiv ℝ G) := hG.1.continuous_fderiv (by simp)
  obtain ⟨C0, hC0⟩ := hG.bound
  obtain ⟨C1, hC1⟩ := hG.fderiv.bound
  have hC1' : 0 ≤ C1 := by
    have := (norm_nonneg _).trans (hC1 0)
    simpa using this
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x y =>
      g y • fderiv ℝ G (x - y)) (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x =>
      (integrable_conv_integrand hd hgm hβ hc hg hN hGc hC0 x).1)
    (integrable_conv_integrand hd hgm hβ hc hg hN hGc hC0 x₀)
    (integrable_conv_integrand hd hgm hβ hc hg hN hG'c hC1 x₀).1
    (bound := fun y => C1 * 2 ^ N * (|g y| * (1 + ‖x₀ - y‖) ^ (-N)))
    (ae_of_all _ fun y x hx => ?_)
    ((integrable_abs_kernel_mul_weight hd hgm hβ hc hg hN x₀).const_mul _)
    (ae_of_all _ fun y x _ => ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    calc |g y| * ‖fderiv ℝ G (x - y)‖
        ≤ |g y| * (C1 * (1 + ‖x - y‖) ^ (-N)) :=
          mul_le_mul_of_nonneg_left (hC1 _) (abs_nonneg _)
      _ ≤ |g y| * (C1 * (2 ^ N * (1 + ‖x₀ - y‖) ^ (-N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weight_shift_le hN0 hx) hC1')
            (abs_nonneg _)
      _ = C1 * 2 ^ N * (|g y| * (1 + ‖x₀ - y‖) ^ (-N)) := by ring
  · have h1 : HasFDerivAt (fun x => G (x - y)) (fderiv ℝ G (x - y)) x := by
      have h2 := (hdiff (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    exact h1.const_smul (g y)

theorem fderiv_conv [CompleteSpace F] (hd : 1 ≤ d) (hgm : Measurable g) (hβ : β + 1 < d)
    (hc : 0 ≤ c) (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N)
    {G : Pos d → F} (hG : DecayAll N G) :
    fderiv ℝ (conv g G) = conv g (fderiv ℝ G) :=
  funext fun x => (hasFDerivAt_conv hd hgm hβ hc hg hN hG x).fderiv

theorem contDiff_conv_nat (hd : 1 ≤ d) (hgm : Measurable g) (hβ : β + 1 < d) (hc : 0 ≤ c)
    (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N)
    (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {G : Pos d → F}, DecayAll N G → ContDiff ℝ n (conv g G) := by
  induction n with
  | zero =>
    intro F _ _ _ G hG
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_conv hd hgm hβ hc hg hN hG x).continuousAt
  | succ n ih =>
    intro F _ _ _ G hG
    exact (contDiff_succ_iff_hasFDerivAt (n := n)).2
      ⟨_, ih hG.fderiv, fun x => hasFDerivAt_conv hd hgm hβ hc hg hN hG x⟩

theorem contDiff_conv [CompleteSpace F] (hd : 1 ≤ d) (hgm : Measurable g) (hβ : β + 1 < d)
    (hc : 0 ≤ c) (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N)
    {G : Pos d → F} (hG : DecayAll N G) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (conv g G) :=
  contDiff_infty.2 fun n => contDiff_conv_nat hd hgm hβ hc hg hN n hG

/-- A continuous linear equivalence commutes with the convolution. -/
theorem map_conv {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : F ≃L[ℝ] E')
    (H : Pos d → F) (x : Pos d) : L (conv g H x) = conv g (fun z => L (H z)) x := by
  unfold conv
  rw [← L.integral_comp_comm]
  simp only [map_smul]

/-- `D^k (conv g G) = conv g (D^k G)`. -/
theorem iteratedFDeriv_conv (hd : 1 ≤ d) (hgm : Measurable g) (hβ : β + 1 < d) (hc : 0 ≤ c)
    (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖))) (hN : (d : ℝ) + 1 < N)
    (k : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {G : Pos d → F}, DecayAll N G →
      iteratedFDeriv ℝ k (conv g G) = conv g (iteratedFDeriv ℝ k G) := by
  induction k with
  | zero =>
    intro F _ _ _ G hG
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    funext x
    exact map_conv (continuousMultilinearCurryFin0 ℝ (Pos d) F).symm.toContinuousLinearEquiv G x
  | succ k ih =>
    intro F _ _ _ G hG
    have hfd : (fun y => fderiv ℝ (conv g G) y) = conv g (fderiv ℝ G) :=
      fderiv_conv hd hgm hβ hc hg hN hG
    have hG1 : iteratedFDeriv ℝ (k + 1) G =
        (continuousMultilinearCurryRightEquiv' ℝ k (Pos d) F).symm ∘
          iteratedFDeriv ℝ k (fun y => fderiv ℝ G y) :=
      funext fun _ => iteratedFDeriv_succ_eq_comp_right
    funext x
    rw [iteratedFDeriv_succ_eq_comp_right, hfd, ih hG.fderiv, hG1]
    exact map_conv (F := ContinuousMultilinearMap ℝ (fun _ : Fin k => Pos d) (Pos d →L[ℝ] F))
      (E' := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Pos d) F)
      (continuousMultilinearCurryRightEquiv' ℝ k (Pos d) F).symm.toContinuousLinearEquiv _ x

/-- Sup bound for a kernel bounded off the unit ball. -/
theorem norm_conv_le (hd : 1 ≤ d) (hβ : β + 1 < d) (hc : 0 ≤ c)
    (hg : ∀ y, |g y| ≤ c * (nearOne β y + 1)) {G : Pos d → F}
    (hGi : Integrable G) {A I : ℝ} (hA : ∀ x, ‖G x‖ ≤ A) (hI : ∫ x, ‖G x‖ ≤ I) (x : Pos d) :
    ‖conv g G x‖ ≤ c * (A * nearConst d β + I) := by
  have hn : Integrable (nearOne (d := d) β) := integrable_nearOne hd hβ
  have hGx : Integrable (fun y => ‖G (x - y)‖) := (hGi.comp_sub_left x).norm
  have hdom : Integrable (fun y => c * (A * nearOne β y + ‖G (x - y)‖)) :=
    ((hn.const_mul A).add hGx).const_mul c
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hint : ∫ y, nearOne (d := d) β y = nearConst d β := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nearOne_nonneg β))
      (measurable_nearOne β).aestronglyMeasurable, lintegral_nearOne hd hβ,
      ENNReal.toReal_ofReal (nearConst_nonneg hβ)]
  calc ‖conv g G x‖ ≤ ∫ y, c * (A * nearOne β y + ‖G (x - y)‖) := by
        refine norm_integral_le_of_norm_le hdom (ae_of_all _ fun y => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have hGy := hA (x - y)
        have hn0 := nearOne_nonneg (d := d) β y
        calc |g y| * ‖G (x - y)‖ ≤ c * (nearOne β y + 1) * ‖G (x - y)‖ :=
              mul_le_mul_of_nonneg_right (hg y) (norm_nonneg _)
          _ = c * (nearOne β y * ‖G (x - y)‖ + ‖G (x - y)‖) := by ring
          _ ≤ c * (A * nearOne β y + ‖G (x - y)‖) := by
              refine mul_le_mul_of_nonneg_left ?_ hc
              nlinarith [norm_nonneg (G (x - y))]
    _ = c * (A * nearConst d β + ∫ y, ‖G y‖) := by
        rw [integral_const_mul, integral_add (hn.const_mul A) hGx, integral_const_mul, hint,
          integral_sub_left_eq_self (fun y => ‖G y‖)]
    _ ≤ c * (A * nearConst d β + I) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hc

end Kernel

/-- For `s > 0` the Riesz potential is bounded off the unit ball. -/
theorem abs_rieszPotential_le_bdd {s : ℝ} (hs : 0 < s) (y : Pos d) :
    |rieszPotential s y| ≤ (1 / s) * (nearOne (s - 1) y + 1) := by
  have hne : s ≠ 0 := hs.ne'
  simp only [rieszPotential, hne, ↓reduceIte]
  rw [abs_div, abs_of_pos hs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  unfold nearOne
  split_ifs with h
  · have : -((s - 1) + 1) = -s := by ring
    rw [this, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · push Not at h
    have h1 : ‖y‖ ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith)
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end KineticRiesz.Impl.LaneD.FieldConv
