module

public import KineticRiesz.Impl.LaneD.LocalLimitClassOps
public import KineticRiesz.Impl.LaneD.TimeCont
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# lem:local, node L5 (ε → 0), part F: the field map in the time classes (lane F)

Source: proof of lem:local, l.9787-9804 (the field of the limit, and the bootstrap for joint
smoothness: time derivatives of the field are fields of time derivatives).

* `continuous_iteratedFDeriv_rieszFieldSmooth_family`: for a family over a first-countable index
  with uniform decay and jointly continuous state derivatives, every `(i, x) ↦ D^j F[φ_i] x` is
  jointly continuous (lane D's `continuous_iteratedFDeriv_rieszFieldSmooth`, with the index general);
* `rieszFieldSmooth_smul_sub`: linearity of the field map on rapidly decreasing data;
* `decay_of_gr`, `gr_of_decay`: the frozen weighted bounds versus `Gr univ`;
* `Dt.field`: `∂_t F[φ_t] = F[∂_t φ_t]` within `[a, b]`;
* `TD.field`: the field map sends `TD a b univ n` to `TD a b {0} n`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology MeasureTheory
open KineticRiesz.LaneA KineticRiesz.LaneA.LocalFlow KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneD.FieldPackage
  KineticRiesz.Impl.LaneD.TimeCont
open scoped ContDiff

variable {d : ℕ}

/-- Joint continuity of all field derivatives along a family over a first-countable index. -/
theorem continuous_iteratedFDeriv_rieszFieldSmooth_family {ι : Type} [TopologicalSpace ι]
    [FirstCountableTopology ι] {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {φ : ι → Phase d → ℝ} (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C)
    (hφc : ∀ m : ℕ, Continuous (fun p : ι × Phase d => iteratedFDeriv ℝ m (φ p.1) p.2))
    (j : ℕ) :
    Continuous (fun p : ι × Pos d => iteratedFDeriv ℝ j (rieszFieldSmooth s (φ p.1)) p.2) := by
  have hd := one_le_d hs
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  set N : ℝ := ((d + 2 : ℕ) : ℝ)
  have hN : (d : ℝ) + 1 < N := by simp only [N]; push_cast; linarith
  have hρd := decayAll_spatialDensity hφ hdec' (d + 2)
  have hρc : ∀ m : ℕ, Continuous (fun p : ι × Pos d =>
      iteratedFDeriv ℝ m (spatialDensity (φ p.1)) p.2) := fun m => by
    simpa only [spatialDensity_eq_vint] using
      continuous_iteratedFDeriv_vint (Nat.cast_nonneg _) m (phaseDecay_of_decay hφ hdec' (d + 2))
        hφc
  let e : (Pos d →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Pos d := (InnerProductSpace.toDual ℝ (Pos d)).symm
  let L : (Pos d →L[ℝ] ℝ) →L[ℝ] Pos d := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad : ∀ i, gradient (spatialDensity (φ i)) =
      fun y => L (fderiv ℝ (spatialDensity (φ i)) y) := fun _ => rfl
  have hGc : Continuous (fun p : ι × Pos d =>
      iteratedFDeriv ℝ j (gradient (spatialDensity (φ p.1))) p.2) := by
    simp only [hgrad]
    exact continuous_iteratedFDeriv_clm_fderiv hρd.1 hρc L j
  have hG := decayAll_gradient_spatialDensity hφ hdec' (d + 2)
  obtain ⟨C, hC⟩ := hG.2 j
  have hcv := continuous_conv hd (measurable_rieszPotential s) hβ hc hg hN hC hGc
  refine hcv.neg.congr fun p => ?_
  have hfun : rieszFieldSmooth s (φ p.1) =
      -(conv (rieszPotential s) (gradient (spatialDensity (φ p.1)))) := rfl
  simp only
  rw [hfun, iteratedFDeriv_neg_apply,
    iteratedFDeriv_conv hd (measurable_rieszPotential s) hβ hc hg hN j (hG.single p.1)]
  rfl

/-- Joint continuity of the field itself along such a family. -/
theorem continuous_rieszFieldSmooth_family {ι : Type} [TopologicalSpace ι]
    [FirstCountableTopology ι] {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {φ : ι → Phase d → ℝ} (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C)
    (hφc : ∀ m : ℕ, Continuous (fun p : ι × Phase d => iteratedFDeriv ℝ m (φ p.1) p.2)) :
    Continuous (fun p : ι × Pos d => rieszFieldSmooth s (φ p.1) p.2) := by
  have h := continuous_iteratedFDeriv_rieszFieldSmooth_family hs hφ hdec' hφc 0
  have e : (fun p : ι × Pos d => rieszFieldSmooth s (φ p.1) p.2) = fun p =>
      (continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d))
        (iteratedFDeriv ℝ 0 (rieszFieldSmooth s (φ p.1)) p.2) := by
    funext p; simp
  rw [e]
  exact (LinearIsometryEquiv.continuous _).comp h

/-- Linearity of the field map on smooth rapidly decreasing data. -/
theorem rieszFieldSmooth_smul_sub {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {φ₁ φ₂ : Phase d → ℝ} (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ₁)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ₂)
    (hd₁ : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ₁ z‖ ≤ C)
    (hd₂ : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ₂ z‖ ≤ C) (c : ℝ)
    (x : Pos d) :
    rieszFieldSmooth s (fun z => c * (φ₁ z - φ₂ z)) x =
      c • (rieszFieldSmooth s φ₁ x - rieszFieldSmooth s φ₂ x) := by
  have hd := one_le_d hs
  obtain ⟨β, c', hβ, hc', hg⟩ := abs_rieszPotential_le_kernel hs
  set N : ℝ := ((d + 2 : ℕ) : ℝ)
  have hN : (d : ℝ) + 1 < N := by simp only [N]; push_cast; linarith
  have hU : ∀ φ : Phase d → ℝ, (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) →
      ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C :=
    fun φ h k L => by obtain ⟨C, hC⟩ := h k L; exact ⟨C, fun _ => hC⟩
  have hP₁ := phaseDecay_of_decay (ι := Unit) (fun _ => h₁) (hU φ₁ hd₁) (d + 2)
  have hP₂ := phaseDecay_of_decay (ι := Unit) (fun _ => h₂) (hU φ₂ hd₂) (d + 2)
  have hρ₁ := decayAll_spatialDensity (ι := Unit) (fun _ => h₁) (hU φ₁ hd₁) (d + 2)
  have hρ₂ := decayAll_spatialDensity (ι := Unit) (fun _ => h₂) (hU φ₂ hd₂) (d + 2)
  have hG₁ := decayAll_gradient_spatialDensity (ι := Unit) (fun _ => h₁) (hU φ₁ hd₁) (d + 2)
  have hG₂ := decayAll_gradient_spatialDensity (ι := Unit) (fun _ => h₂) (hU φ₂ hd₂) (d + 2)
  have hρ : spatialDensity (fun z => c * (φ₁ z - φ₂ z)) =
      fun x => c * (spatialDensity φ₁ x - spatialDensity φ₂ x) := by
    funext x
    simp only [spatialDensity_eq_vint, vint]
    rw [integral_const_mul, integral_sub (integrable_section hP₁ () x)
      (integrable_section hP₂ () x)]
  have hgr : gradient (spatialDensity (fun z => c * (φ₁ z - φ₂ z))) =
      fun y => c • (gradient (spatialDensity φ₁) y - gradient (spatialDensity φ₂) y) := by
    rw [hρ]
    funext y
    have hd1 : DifferentiableAt ℝ (spatialDensity φ₁) y :=
      ((hρ₁.1 ()).differentiable (by simp)) y
    have hd2 : DifferentiableAt ℝ (spatialDensity φ₂) y :=
      ((hρ₂.1 ()).differentiable (by simp)) y
    show (InnerProductSpace.toDual ℝ (Pos d)).symm
        (fderiv ℝ (fun x => c * (spatialDensity φ₁ x - spatialDensity φ₂ x)) y) =
      c • ((InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (spatialDensity φ₁) y) -
        (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (spatialDensity φ₂) y))
    have hsub : HasFDerivAt (fun x => spatialDensity φ₁ x - spatialDensity φ₂ x)
        (fderiv ℝ (spatialDensity φ₁) y - fderiv ℝ (spatialDensity φ₂) y) y :=
      hd1.hasFDerivAt.sub hd2.hasFDerivAt
    rw [fderiv_const_mul (a := fun x => spatialDensity φ₁ x - spatialDensity φ₂ x) (hd1.sub hd2) c,
      hsub.fderiv, map_smul, map_sub]
  obtain ⟨C₁, hC₁⟩ := hG₁.2 0
  obtain ⟨C₂, hC₂⟩ := hG₂.2 0
  have hb₁ : ∀ w, ‖gradient (spatialDensity φ₁) w‖ ≤ C₁ * (1 + ‖w‖) ^ (-N) := fun w => by
    simpa only [norm_iteratedFDeriv_zero] using hC₁ () w
  have hb₂ : ∀ w, ‖gradient (spatialDensity φ₂) w‖ ≤ C₂ * (1 + ‖w‖) ^ (-N) := fun w => by
    simpa only [norm_iteratedFDeriv_zero] using hC₂ () w
  have hi₁ := integrable_conv_integrand hd (measurable_rieszPotential s) hβ hc' hg hN
    (hG₁.1 ()).continuous hb₁ x
  have hi₂ := integrable_conv_integrand hd (measurable_rieszPotential s) hβ hc' hg hN
    (hG₂.1 ()).continuous hb₂ x
  rw [rieszFieldSmooth_eq_neg_conv, rieszFieldSmooth_eq_neg_conv, rieszFieldSmooth_eq_neg_conv,
    hgr]
  unfold conv
  have hint : ∫ y, rieszPotential s y • (c • (gradient (spatialDensity φ₁) (x - y) -
      gradient (spatialDensity φ₂) (x - y))) =
      c • ((∫ y, rieszPotential s y • gradient (spatialDensity φ₁) (x - y)) -
        ∫ y, rieszPotential s y • gradient (spatialDensity φ₂) (x - y)) := by
    rw [← integral_sub hi₁ hi₂, ← integral_smul]
    congr 1
    funext y
    rw [smul_comm, smul_sub]
  rw [hint, smul_sub, smul_sub, smul_neg, smul_neg]
  abel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The frozen weighted bounds from `Gr univ`. -/
theorem decay_of_gr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ → X → F}
    (h : Gr (univ : Set ℝ) φ) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ t z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ t) z‖ ≤ C := by
  intro k L
  obtain ⟨C, hC⟩ := h (-(L : ℝ)) (mem_univ _) k
  have hC0 := nonneg_of_bound hC
  refine ⟨C, fun t z => ?_⟩
  have hw := weight_pos z
  calc ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ t) z‖
      ≤ (1 + ‖z‖) ^ L * (C * (1 + ‖z‖) ^ (-(L : ℝ))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) L) (hC t z) (norm_nonneg _)
          (by positivity)
    _ = C := by
        rw [Real.rpow_neg hw.le, Real.rpow_natCast]
        field_simp

/-- `Gr univ` from the frozen weighted bounds. -/
theorem gr_of_decay {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ → X → F}
    (h : ∀ k L : ℕ, ∃ C : ℝ, ∀ t z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ t) z‖ ≤ C) :
    Gr (univ : Set ℝ) φ := by
  intro m _ k
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈-m⌉₊ := ⟨_, rfl⟩
  have hLm : -(L : ℝ) ≤ m := by
    have := Nat.le_ceil (-m); rw [← hL] at this; linarith
  obtain ⟨C₀, hC₀⟩ := h k 0
  obtain ⟨C₁, hC₁⟩ := h k L
  refine ⟨2 ^ L * (C₀ + C₁), fun t z => ?_⟩
  have hw := weight_pos z
  have hwL : 0 < (1 + ‖z‖) ^ L := pow_pos hw L
  have h0 : ‖iteratedFDeriv ℝ k (φ t) z‖ ≤ C₀ := by simpa using hC₀ t z
  have h1 := hC₁ t z
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans h0
  have hmain : (1 + ‖z‖) ^ L * ‖iteratedFDeriv ℝ k (φ t) z‖ ≤ 2 ^ L * (C₀ + C₁) := by
    calc (1 + ‖z‖) ^ L * ‖iteratedFDeriv ℝ k (φ t) z‖
        ≤ 2 ^ L * (1 + ‖z‖ ^ L) * ‖iteratedFDeriv ℝ k (φ t) z‖ :=
          mul_le_mul_of_nonneg_right (one_add_pow_le L (norm_nonneg z)) (norm_nonneg _)
      _ = 2 ^ L * (‖iteratedFDeriv ℝ k (φ t) z‖ + ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ t) z‖) := by
          ring
      _ ≤ 2 ^ L * (C₀ + C₁) := by gcongr
  have hK : 0 ≤ 2 ^ L * (C₀ + C₁) :=
    (mul_nonneg (pow_nonneg hw.le L) (norm_nonneg _)).trans hmain
  calc ‖iteratedFDeriv ℝ k (φ t) z‖ ≤ 2 ^ L * (C₀ + C₁) * (1 + ‖z‖) ^ (-(L : ℝ)) := by
        rw [Real.rpow_neg hw.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hwL, mul_comm]
        exact hmain
    _ ≤ 2 ^ L * (C₀ + C₁) * (1 + ‖z‖) ^ m :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_weight z) hLm) hK

omit [NormedSpace ℝ X] in
/-- Averages of a time derivative over a segment are difference quotients. -/
theorem integral_avg_eq_slope {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a b : ℝ} {φ ψ : ℝ → X → F} (hD : Dt a b φ ψ)
    (hψ : Continuous (fun p : ℝ × X => ψ p.1 p.2)) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc a b)
    (h₁ : t₁ ∈ Icc a b) (hne : t₁ ≠ t₀) (z : X) :
    ∫ θ in (0 : ℝ)..1, ψ (t₀ + θ * (t₁ - t₀)) z = (t₁ - t₀)⁻¹ • (φ t₁ z - φ t₀ z) := by
  have hh : t₁ - t₀ ≠ 0 := sub_ne_zero.2 hne
  have hc : Continuous (fun u => ψ u z) := hψ.comp (continuous_id.prodMk continuous_const)
  have e : (fun θ : ℝ => ψ (t₀ + θ * (t₁ - t₀)) z) =
      fun θ => (fun u => ψ u z) ((t₁ - t₀) * θ + t₀) := by
    funext θ; congr 1; ring
  rw [e, intervalIntegral.integral_comp_mul_add (fun u => ψ u z) hh t₀]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  rw [eq_add_integral_of_Dt hD hψ h₁ z, eq_add_integral_of_Dt hD hψ h₀ z]
  rw [show φ a z + (∫ u in a..t₁, ψ u z) - (φ a z + ∫ u in a..t₀, ψ u z) =
      (∫ u in a..t₁, ψ u z) - ∫ u in a..t₀, ψ u z by abel,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]

section Avg

variable [ProperSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Averages of `ψ` over `[t₀, projIcc u]`: difference quotients of `φ`, and `ψ t₀` at `u = t₀`. -/
@[expose] noncomputable def avgQ (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (ψ : ℝ → X → F) (u : ℝ)
    (z : X) : F :=
  ∫ θ in (0 : ℝ)..1, ψ (t₀ + θ * ((projIcc a b hab u : ℝ) - t₀)) z

variable {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ)

theorem avgQ_iteratedFDeriv {ψ : ℝ → X → F} (hψ : IsJC ψ) (u : ℝ) (m : ℕ) :
    iteratedFDeriv ℝ m (avgQ a b hab t₀ ψ u) = fun z =>
      ∫ θ in (0 : ℝ)..1, iteratedFDeriv ℝ m (ψ (t₀ + θ * ((projIcc a b hab u : ℝ) - t₀))) z := by
  have hcm : Continuous (fun q : ℝ × X => (t₀ + q.1 * ((projIcc a b hab u : ℝ) - t₀), q.2)) :=
    (continuous_const.add (continuous_fst.mul continuous_const)).prodMk continuous_snd
  exact KineticRiesz.Impl.LaneD.ParamInt.iteratedFDeriv_integral_param 0 1 m
    (G := fun θ z => ψ (t₀ + θ * ((projIcc a b hab u : ℝ) - t₀)) z) (fun θ => hψ.1 _)
    (fun j => (hψ.2 j).comp hcm)

omit [ProperSpace X] in
theorem avgQ_of_eq {ψ : ℝ → X → F} {u : ℝ} (hu : (projIcc a b hab u : ℝ) = t₀) :
    avgQ a b hab t₀ ψ u = ψ t₀ := by
  funext z
  simp only [avgQ, hu, sub_self, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
    one_smul]

omit [ProperSpace X] in
theorem avgQ_of_ne {φ ψ : ℝ → X → F} (hD : Dt a b φ ψ)
    (hψ : Continuous (fun p : ℝ × X => ψ p.1 p.2)) (ht₀ : t₀ ∈ Icc a b) {u : ℝ}
    (hu : (projIcc a b hab u : ℝ) ≠ t₀) :
    avgQ a b hab t₀ ψ u = fun z => ((projIcc a b hab u : ℝ) - t₀)⁻¹ •
      (φ (projIcc a b hab u) z - φ t₀ z) := by
  funext z
  exact integral_avg_eq_slope hD hψ ht₀ (projIcc a b hab u).2 hu z

theorem avgQ_decay {ψ : ℝ → X → F} (hψ : IsJC ψ)
    (hψd : ∀ k L : ℕ, ∃ C : ℝ, ∀ t z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (ψ t) z‖ ≤ C) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ u z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (avgQ a b hab t₀ ψ u) z‖ ≤ C := by
  intro k L
  obtain ⟨C, hC⟩ := hψd k L
  refine ⟨C, fun u z => ?_⟩
  rw [avgQ_iteratedFDeriv hab t₀ hψ u k]
  have hn : ‖z‖ ^ L * ‖∫ θ in (0 : ℝ)..1,
      iteratedFDeriv ℝ k (ψ (t₀ + θ * ((projIcc a b hab u : ℝ) - t₀))) z‖ =
      ‖∫ θ in (0 : ℝ)..1, (‖z‖ ^ L) •
        iteratedFDeriv ℝ k (ψ (t₀ + θ * ((projIcc a b hab u : ℝ) - t₀))) z‖ := by
    rw [intervalIntegral.integral_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hn]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
    (f := fun θ => (‖z‖ ^ L) • iteratedFDeriv ℝ k (ψ (t₀ + θ * ((projIcc a b hab u : ℝ) - t₀))) z)
    (fun θ _ => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact hC _ z)
  simpa using h

theorem avgQ_cont {ψ : ℝ → X → F} (hψ : IsJC ψ) (m : ℕ) :
    Continuous (fun q : ℝ × X => iteratedFDeriv ℝ m (avgQ a b hab t₀ ψ q.1) q.2) := by
  simp only [avgQ_iteratedFDeriv hab t₀ hψ]
  have hp : Continuous (fun u : ℝ => (projIcc a b hab u : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hf : Continuous (fun r : (ℝ × X) × ℝ =>
      iteratedFDeriv ℝ m (ψ (t₀ + r.2 * ((projIcc a b hab r.1.1 : ℝ) - t₀))) r.1.2) :=
    (hψ.2 m).comp ((continuous_const.add (continuous_snd.mul
      ((hp.comp (continuous_fst.comp continuous_fst)).sub continuous_const))).prodMk
      (continuous_snd.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : ℝ × X) (θ : ℝ) =>
      iteratedFDeriv ℝ m (ψ (t₀ + θ * ((projIcc a b hab q.1 : ℝ) - t₀))) q.2) hf 0 1

end Avg

/-- `∂_t F[φ_t] = F[∂_t φ_t]` within `[a, b]`. -/
theorem Dt.field {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {a b : ℝ} (hab : a ≤ b)
    {φ ψ : ℝ → Phase d → ℝ} (hD : Dt a b φ ψ) (hφ : IsJC φ) (hψ : IsJC ψ)
    (hφg : Gr (univ : Set ℝ) φ) (hψg : Gr (univ : Set ℝ) ψ) :
    Dt a b (fun t => rieszFieldSmooth s (φ t)) (fun t => rieszFieldSmooth s (ψ t)) := by
  intro t₀ ht₀ x
  have hφd := decay_of_gr hφg
  have hpt₀ : (projIcc a b hab t₀ : ℝ) = t₀ := by simp only [projIcc_of_mem hab ht₀]
  have hQs : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (avgQ a b hab t₀ ψ u) := by
    intro u
    by_cases hu : (projIcc a b hab u : ℝ) = t₀
    · rw [avgQ_of_eq hab t₀ hu]; exact hψ.1 t₀
    · rw [avgQ_of_ne hab t₀ hD hψ.continuous ht₀ hu]
      exact ((hφ.1 _).sub (hφ.1 _)).const_smul _
  have hcF := continuous_rieszFieldSmooth_family (ι := ℝ) (φ := avgQ a b hab t₀ ψ) hs hQs
    (avgQ_decay (X := Phase d) (F := ℝ) hab t₀ hψ (decay_of_gr hψg))
    (avgQ_cont (X := Phase d) (F := ℝ) hab t₀ hψ)
  have hcu : Continuous (fun u => rieszFieldSmooth s (avgQ a b hab t₀ ψ u) x) :=
    Continuous.comp (g := fun q : ℝ × Pos d => rieszFieldSmooth s (avgQ a b hab t₀ ψ q.1) q.2)
      (f := fun u : ℝ => (u, x)) hcF (continuous_id.prodMk continuous_const)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim : Tendsto (fun u => rieszFieldSmooth s (avgQ a b hab t₀ ψ u) x)
      (𝓝[Icc a b \ {t₀}] t₀) (𝓝 (rieszFieldSmooth s (ψ t₀) x)) := by
    rw [← avgQ_of_eq hab t₀ (ψ := ψ) hpt₀]
    exact (hcu.tendsto t₀).mono_left nhdsWithin_le_nhds
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun u hu => ?_)
  have hpu : (projIcc a b hab u : ℝ) = u := by simp only [projIcc_of_mem hab hu.1]
  have hne : (projIcc a b hab u : ℝ) ≠ t₀ := by rw [hpu]; exact hu.2
  have hdu : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ u) z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hφd k L; exact ⟨C, hC u⟩
  have hd₀ : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ t₀) z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hφd k L; exact ⟨C, hC t₀⟩
  have hQu : avgQ a b hab t₀ ψ u = fun z => (u - t₀)⁻¹ * (φ u z - φ t₀ z) := by
    rw [avgQ_of_ne hab t₀ hD hψ.continuous ht₀ hne]
    funext z
    rw [hpu, smul_eq_mul]
  rw [hQu, slope_def_module, rieszFieldSmooth_smul_sub hs (hφ.1 u) (hφ.1 t₀) hdu hd₀]

/-- The field map sends `TD a b univ n` to `TD a b {0} n`. -/
theorem TD.field {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) : ∀ {φ : ℝ → Phase d → ℝ}, TD a b (univ : Set ℝ) n φ →
      TD a b ({0} : Set ℝ) n (fun t => rieszFieldSmooth s (φ t)) := by
  have base : ∀ {φ : ℝ → Phase d → ℝ}, IsJC φ → Gr (univ : Set ℝ) φ →
      IsJC (fun t => rieszFieldSmooth s (φ t)) ∧
        Gr ({0} : Set ℝ) (fun t => rieszFieldSmooth s (φ t)) := by
    intro φ hJ hG
    refine ⟨⟨fun t => contDiff_rieszFieldSmooth hs hJ.1 (decay_of_gr hG) t,
      fun j => continuous_iteratedFDeriv_rieszFieldSmooth_family hs hJ.1 (decay_of_gr hG)
        hJ.2 j⟩, ?_⟩
    intro m hm k
    rw [mem_singleton_iff] at hm
    obtain ⟨B, hB⟩ := bdd_iteratedFDeriv_rieszFieldSmooth hs hJ.1 (decay_of_gr hG) k
    exact ⟨B, fun t x => by rw [hm, Real.rpow_zero, mul_one]; exact hB t x⟩
  induction n with
  | zero => intro φ h; exact base h.1 h.2
  | succ n ih =>
    intro φ h
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    obtain ⟨b1, b2⟩ := base h1 h2
    exact ⟨b1, b2, fun t => rieszFieldSmooth s (ψ t),
      Dt.field hs hab hψ h1 hT.isJC h2 hT.gr, ih hT⟩

end KineticRiesz.Impl.LaneD.LocalLimit
