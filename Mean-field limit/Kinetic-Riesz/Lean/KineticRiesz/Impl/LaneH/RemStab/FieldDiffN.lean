module

public import KineticRiesz.Impl.LaneH.RemStab.FieldDiffSup

/-! # Lane H checked helper: rem:stability node RS5, fork step F5e (field difference from unweighted gradient smallness)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9859-9868; route PRD-H-R14b.
Why: the uniform bounds of RS4 (`stab_bounds`) give `‖∇(ρ_g - ρ_f)(y)‖ ≤ K ⟨y⟩^{-(d+2)}`, and interpolation gives unweighted
smallness `‖∇(ρ_g - ρ_f)‖ ≤ ε`. These do NOT give smallness at the weight `⟨y⟩^{-(d+2)}` of `field_diff_bound` (no margin). Lane
D's `FieldQuant.norm_iteratedFDeriv_conv_rieszPotential_le` works at every exponent `N > d + 1`; here `N = d + 3/2`.
* `decayAll_anti`: `DecayAll N → DecayAll N'` for `N' ≤ N`;
* `field_le_N`: `‖F[φ] x‖ ≤ K B` if `‖∇ρ_φ(y)‖ ≤ B ⟨y⟩^{-(d+3/2)}` (D's `FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le`, order 0,
  with `N = d + 3/2`);
* `le_rpow_interp_w`: `a ≤ ε` and `a ≤ K ⟨y⟩^{-(d+2)}` give `a ≤ ε^θ K^{1-θ} ⟨y⟩^{-(d+3/2)}`, `θ = 1/(2(d+2))`;
* `field_diff_small`: `‖F[g] x - F[f] x‖ ≤ KF ε^θ K^{1-θ}` under the two gradient bounds.
Pure analysis on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalUniq
open KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneD.FieldPackage

variable {d : ℕ}

/-- Decay of all derivatives is monotone in the exponent. -/
theorem decayAll_anti {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N N' : ℝ} (hNN : N' ≤ N)
    {G : Pos d → F} (h : DecayAll N G) : DecayAll N' G := by
  refine ⟨h.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.2 k
  refine ⟨max C 0, fun x => (hC x).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hw : (1 + ‖x‖) ^ (-N) ≤ (1 + ‖x‖) ^ (-N') := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  calc C * (1 + ‖x‖) ^ (-N) ≤ max C 0 * (1 + ‖x‖) ^ (-N) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (1 + ‖x‖) ^ (-N') := mul_le_mul_of_nonneg_left hw (le_max_right _ _)

/-- The field bound at the exponent `d + 3/2`. -/
theorem field_le_N {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) →
      ∀ B : ℝ, (∀ y, ‖fderiv ℝ (spatialDensity φ) y‖ ≤ B * (1 + ‖y‖) ^ (-((d : ℝ) + 3 / 2))) →
        ∀ x, ‖rieszFieldSmooth s φ x‖ ≤ K * B := by
  have hN : (d : ℝ) + 1 < (d : ℝ) + 3 / 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := KineticRiesz.Impl.LaneD.FieldQuant.norm_iteratedFDeriv_conv_rieszPotential_le hs hN
  refine ⟨K, hK0, fun φ hφ hdec B hB x => ?_⟩
  have hNat : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
  have hρ : DecayAll ((d : ℝ) + 2) (spatialDensity φ) := by
    have := (decayAll_spatialDensity (ι := Unit) (fun _ => hφ)
      (fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ z => hC z⟩) (d + 2)).single ()
    rwa [hNat] at this
  have hρ' : DecayAll ((d : ℝ) + 3 / 2) (spatialDensity φ) := decayAll_anti (by linarith) hρ
  have hG : DecayAll ((d : ℝ) + 3 / 2) (gradient (spatialDensity φ)) :=
    (decayAll_gradient (ι := Unit) (ρ := fun _ => spatialDensity φ)
      ⟨fun _ => hρ'.1, fun k => by obtain ⟨C, hC⟩ := hρ'.2 k; exact ⟨C, fun _ x => hC x⟩⟩).single ()
  have h0 := integral_gradient_eq_zero (by linarith) hρ'
  have he : gradient (spatialDensity φ) =
      (InnerProductSpace.toDual ℝ (Pos d)).symm ∘ fderiv ℝ (spatialDensity φ) := rfl
  have hGB : ∀ y, ‖iteratedFDeriv ℝ 0 (gradient (spatialDensity φ)) y‖ ≤
      B * (1 + ‖y‖) ^ (-((d : ℝ) + 3 / 2)) := fun y => by
    rw [norm_iteratedFDeriv_zero, he, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hB y
  have h := hK 0 hG h0 hGB x
  rw [norm_iteratedFDeriv_zero] at h
  rw [rieszFieldSmooth_eq_neg_conv, norm_neg]
  exact h

/-- Interpolation between an unweighted bound and the weight `⟨y⟩^{-(d+2)}`. -/
theorem le_rpow_interp_w {a ε K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (y : Pos d) (h1 : a ≤ ε)
    (h2 : a ≤ K * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) :
    a ≤ ε ^ (1 / (2 * ((d : ℝ) + 2))) * K ^ (1 - 1 / (2 * ((d : ℝ) + 2))) *
      (1 + ‖y‖) ^ (-((d : ℝ) + 3 / 2)) := by
  set θ : ℝ := 1 / (2 * ((d : ℝ) + 2)) with hθdef
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hθ0 : 0 ≤ θ := by rw [hθdef]; positivity
  have hθ1 : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := by
      rw [hθdef, div_le_one (by positivity)]; linarith
    linarith
  have hb : (0 : ℝ) < 1 + ‖y‖ := by positivity
  set W := (1 + ‖y‖) ^ (-((d : ℝ) + 2)) with hWdef
  have hW : 0 ≤ W := by positivity
  have hsplit : a = a ^ θ * a ^ (1 - θ) := by
    rw [← Real.rpow_add' ha (by norm_num), add_sub_cancel, Real.rpow_one]
  have e1 : a ^ θ ≤ ε ^ θ := Real.rpow_le_rpow ha h1 hθ0
  have e2 : a ^ (1 - θ) ≤ (K * W) ^ (1 - θ) := Real.rpow_le_rpow ha h2 hθ1
  have e3 : (K * W) ^ (1 - θ) = K ^ (1 - θ) * (1 + ‖y‖) ^ (-((d : ℝ) + 3 / 2)) := by
    rw [Real.mul_rpow hK hW, hWdef, ← Real.rpow_mul hb.le]
    congr 2
    rw [hθdef]
    field_simp
    ring
  have hε : 0 ≤ ε := ha.trans h1
  calc a = a ^ θ * a ^ (1 - θ) := hsplit
    _ ≤ ε ^ θ * (K * W) ^ (1 - θ) :=
        mul_le_mul e1 e2 (Real.rpow_nonneg ha _) (Real.rpow_nonneg hε _)
    _ = ε ^ θ * K ^ (1 - θ) * (1 + ‖y‖) ^ (-((d : ℝ) + 3 / 2)) := by rw [e3]; ring

/-- F5e. The field difference is small when the gradient of the density difference is small in sup norm and uniformly
decaying. -/
theorem field_diff_small {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ KF : ℝ, 0 ≤ KF ∧ ∀ {g f : Phase d → ℝ},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
      (∀ x, Integrable (fun v => g (x, v))) → (∀ x, Integrable (fun v => f (x, v))) →
      Differentiable ℝ (spatialDensity g) → Differentiable ℝ (spatialDensity f) →
      (∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity g) (p - y))) →
      (∀ p, Integrable (fun y => rieszPotential s y • gradient (spatialDensity f) (p - y))) →
      ∀ ε K : ℝ, 0 ≤ K →
      (∀ y, ‖fderiv ℝ (fun x => spatialDensity g x - spatialDensity f x) y‖ ≤ ε) →
      (∀ y, ‖fderiv ℝ (fun x => spatialDensity g x - spatialDensity f x) y‖ ≤
        K * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) →
      ∀ x, ‖rieszFieldSmooth s g x - rieszFieldSmooth s f x‖ ≤
        KF * (ε ^ (1 / (2 * ((d : ℝ) + 2))) * K ^ (1 - 1 / (2 * ((d : ℝ) + 2)))) := by
  obtain ⟨KF, hKF, h⟩ := field_le_N (d := d) hs
  refine ⟨KF, hKF, fun {g f} hg hf hgd hfd hig' hif' hdg hdf hig hif ε K hK hε hKw x => ?_⟩
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => g z - f z) := hg.sub hf
  have hφd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fun z => g z - f z) z‖ ≤ C :=
    fun k L => by
      obtain ⟨C1, hC1⟩ := hgd k L
      obtain ⟨C2, hC2⟩ := hfd k L
      refine ⟨C1 + C2, fun z => ?_⟩
      have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      rw [show (fun z => g z - f z) = g - f from rfl,
        iteratedFDeriv_sub_apply (hg.contDiffAt.of_le hk) (hf.contDiffAt.of_le hk)]
      calc ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z - iteratedFDeriv ℝ k f z‖
          ≤ ‖z‖ ^ L * (‖iteratedFDeriv ℝ k g z‖ + ‖iteratedFDeriv ℝ k f z‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ C1 + C2 := by rw [mul_add]; exact add_le_add (hC1 z) (hC2 z)
  have h0 := h _ hφ hφd _ (fun y => by
    rw [spatialDensity_sub hig' hif']
    exact le_rpow_interp_w (norm_nonneg _) hK y (hε y) (hKw y)) x
  rw [rieszFieldSmooth_sub hig' hif' hdg hdf hig hif x]
  exact h0

end KineticRiesz.Impl.LaneH.RemStab
