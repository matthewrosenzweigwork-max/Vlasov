module

public import KineticRiesz.Impl.LaneD.SpatialDecay
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# lem:local, node N3b: the field of a smooth rapidly decreasing density (lane D)

Source: proof of lem:local, l.9619-9631 (the force `F = -g_s * ∇ρ` is smooth with all
derivatives bounded, `‖∂^β F‖_∞ ≤ C B`). For a time slice `φ = f_t` of an `IsSmoothRieszSol`
(smooth, with the frozen `decay` field) and `s` in the range of lem:local:

* `contDiff_rieszFieldSmooth`: `rieszFieldSmooth s φ` is `C^∞`;
* `bdd_iteratedFDeriv_rieszFieldSmooth`: every derivative of `rieszFieldSmooth s φ` is bounded.

For `s > 0` the kernel is bounded off the unit ball (`FieldConv.norm_conv_le`). For `s = 0`
(`d ≥ 2`) the logarithmic growth is removed with `∫ ∇ρ = 0`:
`conv g_0 G x = ∫ (g_0 y + log (1 + ‖x‖)) G (x - y) dy` and
`|-log ‖y‖ + log (1 + ‖x‖)| ≤ 2 nearOne (-1/2) y + 1 + ‖x - y‖` (`abs_log_shift_le`).
No integration by parts against the singular kernel is needed.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneD.FieldPackage

open KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

/-! ### Integrals of derivatives vanish -/

theorem integral_fderiv_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℝ} (hN : (d : ℝ) < N) {Ψ : Pos d → E} (hΨ : DecayAll N Ψ) :
    ∫ x, fderiv ℝ Ψ x = 0 := by
  have hdiff : Differentiable ℝ Ψ := hΨ.1.differentiable (by simp)
  have hi1 : Integrable (fderiv ℝ Ψ) := hΨ.fderiv.integrable hN
  have hi0 : Integrable Ψ := hΨ.integrable hN
  have hc1 : ∀ x : Pos d, fderiv ℝ (fun _ : Pos d => (1 : ℝ)) x = 0 := fun x => fderiv_const_apply _
  ext1 v
  rw [ContinuousLinearMap.integral_apply hi1 v, zero_apply]
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ : Pos d => (1 : ℝ)) (g := Ψ) (v := v)
    (by simp only [hc1, zero_apply, zero_smul]
        exact integrable_zero _ _ _)
    (by simpa only [one_smul] using hi1.apply_continuousLinearMap v)
    (by simpa only [one_smul] using hi0)
    (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  simpa only [one_smul, hc1, zero_apply, zero_smul,
    integral_zero, neg_zero] using h

theorem integral_gradient_eq_zero {N : ℝ} (hN : (d : ℝ) < N) {ρ : Pos d → ℝ}
    (hρ : DecayAll N ρ) : ∫ x, gradient ρ x = 0 := by
  have he : ∀ x, gradient ρ x = (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ ρ x) :=
    fun _ => rfl
  simp_rw [he]
  rw [← LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.integral_comp_comm, integral_fderiv_eq_zero hN hρ, map_zero]

/-! ### The logarithmic kernel with the mean removed -/

theorem log_one_add_le (r : ℝ) (hr : 0 ≤ r) : Real.log (1 + r) ≤ r := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)
  linarith

/-- `|-log ‖y‖ + log (1 + ‖x‖)| ≤ 2 nearOne (-1/2) y + (1 + ‖x - y‖)`. -/
theorem abs_log_shift_le (x y : Pos d) :
    |-Real.log ‖y‖ + Real.log (1 + ‖x‖)| ≤ 2 * nearOne (-1 / 2) y + (1 + ‖x - y‖) := by
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hxy := norm_nonneg (x - y)
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
  have htri' : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    calc ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
  have hL0 : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith)
  have hn0 := nearOne_nonneg (d := d) (-1 / 2) y
  unfold nearOne
  split_ifs with h
  · rw [show -(-1 / 2 + 1 : ℝ) = -(1 / 2) by ring]
    have hL : Real.log (1 + ‖x‖) ≤ 1 + ‖x - y‖ := by
      linarith [log_one_add_le ‖x‖ hx]
    rcases hy.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero, neg_zero, zero_add, abs_of_nonneg hL0]
      have : (0 : ℝ) ≤ 0 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg le_rfl _
      linarith
    · have hlog : Real.log ‖y‖ ≤ 0 := Real.log_nonpos hy h
      have hr : 0 < ‖y‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hpos _
      have h1 := Real.log_le_sub_one_of_pos hr
      rw [Real.log_rpow hpos] at h1
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  · push Not at h
    rw [mul_zero, zero_add]
    have hr : 0 < ‖y‖ := by linarith
    have hb : 0 < 1 + ‖x‖ := by linarith
    rw [abs_le]
    constructor
    · -- `log ‖y‖ - log (1 + ‖x‖) ≤ ‖x - y‖`
      have hq : ‖y‖ / (1 + ‖x‖) ≤ 1 + ‖x - y‖ := by
        rw [div_le_iff₀ hb]; nlinarith
      have h1 := Real.log_le_sub_one_of_pos (div_pos hr hb)
      rw [Real.log_div hr.ne' hb.ne'] at h1
      linarith
    · -- `log (1 + ‖x‖) - log ‖y‖ ≤ 1 + ‖x - y‖`
      have hq : (1 + ‖x‖) / ‖y‖ ≤ 2 + ‖x - y‖ := by
        rw [div_le_iff₀ hr]; nlinarith
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb hr)
      rw [Real.log_div hb.ne' hr.ne'] at h1
      linarith

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform bound for the logarithmic convolution of a decaying function with zero mean. -/
theorem norm_conv_log_le (hd : 2 ≤ d) {N : ℝ} (hN : (d : ℝ) + 1 < N) {G : Pos d → F}
    (hGc : Continuous G) (hGi : Integrable G) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ (-N))
    (h0 : ∫ y, G y = 0) (x : Pos d) :
    ‖conv (rieszPotential 0) G x‖ ≤
      2 * C * nearConst d (-1 / 2) + C * ∫ w : Pos d, (1 + ‖w‖) ^ (-(N - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : (-1 / 2 : ℝ) + 1 < d := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    have hp : (0 : ℝ) < (1 + ‖(0 : Pos d)‖) ^ (-N) := by positivity
    exact nonneg_of_mul_nonneg_left this hp
  have hCA : ∀ z, ‖G z‖ ≤ C := fun z =>
    (hC z).trans (by simpa using mul_le_mul_of_nonneg_left (weight_le_one (d := d) hN0 z) hC0)
  have hn : Integrable (nearOne (d := d) (-1 / 2)) := integrable_nearOne hd1 hβ
  have hint : ∫ y, nearOne (d := d) (-1 / 2) y = nearConst d (-1 / 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nearOne_nonneg _))
      (measurable_nearOne _).aestronglyMeasurable, lintegral_nearOne hd1 hβ,
      ENNReal.toReal_ofReal (nearConst_nonneg hβ)]
  have hw : Integrable (fun w : Pos d => (1 + ‖w‖) ^ (-(N - 1))) := by
    simpa [zero_sub, norm_neg] using integrable_weight (d := d) (N := N - 1) (by linarith) 0
  set ℓ := Real.log (1 + ‖x‖)
  obtain ⟨β0, c0, hβ0, hc0, hg0⟩ :=
    abs_rieszPotential_le_kernel (d := d) (s := 0) (Or.inr ⟨rfl, hd⟩)
  have hgi := integrable_conv_integrand (F := F) hd1 (measurable_rieszPotential 0) hβ0 hc0 hg0 hN
    hGc hC x
  have hsh : Integrable (fun y => G (x - y)) := hGi.comp_sub_left x
  have heq : conv (rieszPotential 0) G x =
      ∫ y, (rieszPotential (d := d) 0 y + ℓ) • G (x - y) := by
    simp_rw [add_smul]
    have hsh' : Integrable (fun y => ℓ • G (x - y)) := hsh.smul ℓ
    rw [integral_add hgi hsh', integral_smul, integral_sub_left_eq_self (fun y => G y),
      h0, smul_zero, add_zero]
    rfl
  have hdom : Integrable (fun y => 2 * C * nearOne (-1 / 2) y + C * (1 + ‖x - y‖) ^ (-(N - 1))) :=
    (hn.const_mul (2 * C)).add ((hw.comp_sub_left x).const_mul C)
  rw [heq]
  calc ‖∫ y, (rieszPotential (d := d) 0 y + ℓ) • G (x - y)‖
      ≤ ∫ y, (2 * C * nearOne (-1 / 2) y + C * (1 + ‖x - y‖) ^ (-(N - 1))) := by
        refine norm_integral_le_of_norm_le hdom (ae_of_all _ fun y => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have hk : rieszPotential (d := d) 0 y = -Real.log ‖y‖ := by simp [rieszPotential]
        rw [hk]
        have hab := abs_log_shift_le x y
        have hGy := hCA (x - y)
        have hGw := hC (x - y)
        have hn0 := nearOne_nonneg (d := d) (-1 / 2) y
        have hlin : (1 + ‖x - y‖) * (1 + ‖x - y‖) ^ (-N) = (1 + ‖x - y‖) ^ (-(N - 1)) := by
          rw [show -(N - 1) = 1 + -N by ring, Real.rpow_add (by positivity), Real.rpow_one]
        have hb0 : 0 ≤ 1 + ‖x - y‖ := by positivity
        calc |-Real.log ‖y‖ + ℓ| * ‖G (x - y)‖
            ≤ (2 * nearOne (-1 / 2) y + (1 + ‖x - y‖)) * ‖G (x - y)‖ :=
              mul_le_mul_of_nonneg_right hab (norm_nonneg _)
          _ = 2 * nearOne (-1 / 2) y * ‖G (x - y)‖ + (1 + ‖x - y‖) * ‖G (x - y)‖ := by ring
          _ ≤ 2 * nearOne (-1 / 2) y * C + (1 + ‖x - y‖) * (C * (1 + ‖x - y‖) ^ (-N)) :=
              add_le_add (mul_le_mul_of_nonneg_left hGy (by positivity))
                (mul_le_mul_of_nonneg_left hGw hb0)
          _ = 2 * C * nearOne (-1 / 2) y + C * ((1 + ‖x - y‖) * (1 + ‖x - y‖) ^ (-N)) := by ring
          _ = 2 * C * nearOne (-1 / 2) y + C * (1 + ‖x - y‖) ^ (-(N - 1)) := by rw [hlin]
    _ = 2 * C * nearConst d (-1 / 2) + C * ∫ w : Pos d, (1 + ‖w‖) ^ (-(N - 1)) := by
        rw [integral_add (hn.const_mul _) ((hw.comp_sub_left x).const_mul C), integral_const_mul,
          integral_const_mul, hint,
          integral_sub_left_eq_self (fun w : Pos d => (1 + ‖w‖) ^ (-(N - 1)))]

/-! ### Derivatives of all orders -/

variable {ι : Type}

theorem _root_.KineticRiesz.Impl.LaneD.SpatialDecay.DecayAllU.fderiv {N : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ι → Pos d → E} (h : DecayAllU N G) : DecayAllU N (fun i => fderiv ℝ (G i)) := by
  refine ⟨fun i => (h.1 i).fderiv_right (by simp), fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (k + 1)
  exact ⟨C, fun i x => by beta_reduce; rw [norm_iteratedFDeriv_fderiv]; exact hC i x⟩

/-- A uniform weighted bound gives a uniform sup bound `|C|` and a uniform `L¹` bound. -/
theorem _root_.KineticRiesz.Impl.LaneD.SpatialDecay.DecayAllU.sup_L1 {N : ℝ} (hN : (d : ℝ) < N) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ι → Pos d → E} (h : DecayAllU N G) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ i x, ‖G i x‖ ≤ C * (1 + ‖x‖) ^ (-N)) ∧ (∀ i x, ‖G i x‖ ≤ C) ∧
      ∀ i, ∫ x, ‖G i x‖ ≤ C * ∫ x : Pos d, (1 + ‖x‖) ^ (-N) := by
  have hN0 : 0 ≤ N := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨C, hC⟩ := h.2 0
  have hC' : ∀ i x, ‖G i x‖ ≤ |C| * (1 + ‖x‖) ^ (-N) := fun i x => by
    have := hC i x
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (weight_nonneg N x))
  have hw : Integrable (fun x : Pos d => (1 + ‖x‖) ^ (-N)) := by
    simpa [zero_sub, norm_neg] using integrable_weight (d := d) hN 0
  refine ⟨|C|, abs_nonneg C, hC', fun i x => ?_, fun i => ?_⟩
  · exact (hC' i x).trans (by simpa using
      mul_le_mul_of_nonneg_left (weight_le_one (d := d) hN0 x) (abs_nonneg C))
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hw.const_mul _)
      (ae_of_all _ fun x => hC' i x)

/-- Bounds propagate from the convolution to all its derivatives, provided they hold for every
uniformly decaying family of mean zero (derivatives of decaying functions have mean zero). -/
theorem bdd_iteratedFDeriv_conv {g : Pos d → ℝ} {β c N : ℝ} (hd : 1 ≤ d) (hgm : Measurable g)
    (hβ : β + 1 < d) (hc : 0 ≤ c) (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖)))
    (hN : (d : ℝ) + 1 < N)
    (base : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
      {G : ι → Pos d → F'}, DecayAllU N G → (∀ i, ∫ y, G i y = 0) →
        ∃ B : ℝ, ∀ i x, ‖conv g (G i) x‖ ≤ B)
    (k : ℕ) : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
      {G : ι → Pos d → F'}, DecayAllU N G → (∀ i, ∫ y, G i y = 0) →
      ∃ B : ℝ, ∀ i x, ‖iteratedFDeriv ℝ k (conv g (G i)) x‖ ≤ B := by
  induction k with
  | zero =>
    intro F' _ _ _ G hG h0
    obtain ⟨B, hB⟩ := base hG h0
    exact ⟨B, fun i x => by rw [norm_iteratedFDeriv_zero]; exact hB i x⟩
  | succ k ih =>
    intro F' _ _ _ G hG _
    obtain ⟨B, hB⟩ := ih hG.fderiv
      (fun i => integral_fderiv_eq_zero (by linarith) (hG.single i))
    refine ⟨B, fun i x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_conv hd hgm hβ hc hg hN (hG.single i)]
    exact hB i x

/-! ### The field of a smooth rapidly decreasing density -/

theorem one_le_d {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) : 1 ≤ d := by
  rcases hs with ⟨h0, h1⟩ | ⟨_, h2⟩
  · by_contra h
    have : d = 0 := by omega
    subst this
    simp at h1
    linarith
  · omega

theorem rieszFieldSmooth_eq (s : ℝ) (φ : Phase d → ℝ) :
    rieszFieldSmooth s φ =
      (LinearIsometryEquiv.neg ℝ (E := Pos d)) ∘ conv (rieszPotential s) (gradient (spatialDensity φ)) :=
  rfl

/-- The field of a smooth rapidly decreasing density is `C^∞`. -/
theorem contDiff_rieszFieldSmooth {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {φ : ι → Phase d → ℝ} (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C) (i : ι) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rieszFieldSmooth s (φ i)) := by
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  rw [rieszFieldSmooth_eq]
  exact (LinearIsometryEquiv.neg ℝ (E := Pos d)).contDiff.comp
    (contDiff_conv (one_le_d hs) (measurable_rieszPotential s) hβ hc hg
      (N := ((d + 2 : ℕ) : ℝ)) (by push_cast; linarith)
      ((decayAll_gradient_spatialDensity hφ hdec (d + 2)).single i))

/-- Every derivative of the field of a family of smooth rapidly decreasing densities with
uniform decay constants is bounded, uniformly in the family. -/
theorem bdd_iteratedFDeriv_rieszFieldSmooth {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {φ : ι → Phase d → ℝ} (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C) (k : ℕ) :
    ∃ B : ℝ, ∀ i x, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s (φ i)) x‖ ≤ B := by
  have hd := one_le_d hs
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  set N : ℝ := ((d + 2 : ℕ) : ℝ)
  have hN : (d : ℝ) + 1 < N := by simp only [N]; push_cast; linarith
  have hG := decayAll_gradient_spatialDensity hφ hdec (d + 2)
  have h0 : ∀ i, ∫ y, gradient (spatialDensity (φ i)) y = 0 := fun i =>
    integral_gradient_eq_zero (N := N) (by linarith)
      ((decayAll_spatialDensity hφ hdec (d + 2)).single i)
  have base : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
      {G : ι → Pos d → F'}, DecayAllU N G → (∀ i, ∫ y, G i y = 0) →
      ∃ B : ℝ, ∀ i x, ‖conv (rieszPotential s) (G i) x‖ ≤ B := by
    intro F' _ _ _ G hG' h0'
    obtain ⟨C, hC0, hCw, hCA, hCI⟩ := hG'.sup_L1 (by linarith)
    rcases hs with ⟨hs0, hsd⟩ | ⟨rfl, hd2⟩
    · exact ⟨_, fun i x => norm_conv_le hd (by linarith) (by positivity)
        (abs_rieszPotential_le_bdd hs0) ((hG'.single i).integrable (by linarith)) (hCA i)
        (hCI i) x⟩
    · exact ⟨_, fun i x => norm_conv_log_le hd2 hN (hG'.1 i).continuous
        ((hG'.single i).integrable (by linarith)) (hCw i) (h0' i) x⟩
  obtain ⟨B, hB⟩ := bdd_iteratedFDeriv_conv hd (measurable_rieszPotential s) hβ hc hg hN base k hG h0
  refine ⟨B, fun i x => ?_⟩
  rw [rieszFieldSmooth_eq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact hB i x

end KineticRiesz.Impl.LaneD.FieldPackage
