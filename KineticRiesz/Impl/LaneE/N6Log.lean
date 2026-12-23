module

public import KineticRiesz.Impl.LaneE.SingIBP

/-!
# B2 / N6a (route L, PRD-37): the field gradient at `s = d - 2`, split at a fixed radius

For `s = d - 2` (`0 ≤ s`) and `ρ = spatialDensity f ∈ C¹_c` with `|ρ| ≤ B` and `‖Dρ‖ ≤ G`, for every
split radius `0 < ε ≤ 1/2`:
`‖D(rieszFieldSmooth s f)(x)‖ ≤ C (G ε + B (1 + log (1/ε)) + ‖ρ‖₁)`, with `C = C(d, s)`.

`D_e F(x) = ∫ (Dρ(x-y) e) K(y) dy` is split with `ψ_ε` (`SingIBP.cutε`) into a near part
`≤ G |e| ∫_{|y| ≤ 2ε} |y|^{1-d} = O(G ε)` and a far part. After integration by parts, the far part
is a boundary term `O(B)` plus `∫ ρ(x-y) ψ_ε(y) DK(y) e`, which is `≤ C₁ (B ∫_{ε<|y|≤1} |y|^{-d} + ‖ρ‖₁)`
`= C₁ (B d|B₁| log(1/ε) + ‖ρ‖₁)`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.N6Log

open Set MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal Convolution
open KineticRiesz.Impl.LaneE.SingIBP

variable {d : ℕ}

/-! ### Radial integrals -/

theorem radial_integral (hd : 1 ≤ d) (f : ℝ → ℝ) (hf0 : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hfm : Measurable f) (hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0)) :
    Integrable (fun x : Pos d => f ‖x‖) ∧
      ∫ x : Pos d, f ‖x‖ =
        d * volume.real (ball (0 : Pos d) 1) * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y := by
  have h := LaneA.lintegral_radial hd f hf0 hint
  have hm : AEStronglyMeasurable (fun x : Pos d => f ‖x‖) volume :=
    (hfm.comp measurable_norm).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume] fun x : Pos d => f ‖x‖ := ae_of_all _ fun x => hf0 _ (norm_nonneg _)
  have hI0 : 0 ≤ ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y :=
    setIntegral_nonneg measurableSet_Ioi fun y hy =>
      mul_nonneg (pow_nonneg (le_of_lt hy) _) (hf0 y (le_of_lt hy))
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0, h]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hm, h,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hI0)]

theorem near_integral (hd : 1 ≤ d) {b β : ℝ} (hb : 0 < b) (hβ : β < d) :
    Integrable (fun x : Pos d => if ‖x‖ ≤ b then ‖x‖ ^ (-β) else 0) ∧
      ∫ x : Pos d, (if ‖x‖ ≤ b then ‖x‖ ^ (-β) else 0) =
        d * volume.real (ball (0 : Pos d) 1) * (b ^ ((d : ℝ) - β) / ((d : ℝ) - β)) := by
  obtain ⟨hI, hv⟩ := LaneA.radial_near hd hb hβ
  have h := radial_integral hd (fun r => if r ≤ b then r ^ (-β) else 0)
    (fun r hr => by split_ifs <;> [exact Real.rpow_nonneg hr _; exact le_rfl])
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_id.pow_const _) measurable_const) hI
  rw [hv] at h
  exact h

theorem log_integral (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Integrable (fun x : Pos d => if a < ‖x‖ ∧ ‖x‖ ≤ 1 then ‖x‖ ^ (-(d : ℝ)) else 0) ∧
      ∫ x : Pos d, (if a < ‖x‖ ∧ ‖x‖ ≤ 1 then ‖x‖ ^ (-(d : ℝ)) else 0) =
        d * volume.real (ball (0 : Pos d) 1) * Real.log (1 / a) := by
  obtain ⟨hI, hv⟩ := LaneA.radial_log hd ha ha1
  have h := radial_integral hd (fun r => if a < r ∧ r ≤ 1 then r ^ (-(d : ℝ)) else 0)
    (fun r hr => by split_ifs <;> [exact Real.rpow_nonneg hr _; exact le_rfl])
    (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const))
      (measurable_id.pow_const _) measurable_const) hI
  rw [hv] at h
  exact h

/-! ### The derivative of the field as a convolution with `∇ρ` -/

theorem fderiv_rieszFieldSmooth_apply {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {f : Phase d → ℝ} (hρ : ContDiff ℝ 1 (spatialDensity f))
    (hρc : HasCompactSupport (spatialDensity f)) (x e : Pos d) :
    fderiv ℝ (rieszFieldSmooth s f) x e =
      ∫ t, fderiv ℝ (spatialDensity f) (x - t) e • rieszForce s t := by
  have hd : 1 ≤ d := one_le_d_of hs0 hsd
  have hKloc := LaneA.locallyIntegrable_rieszForce hd hs0 hsd
  rw [rieszFieldSmooth_eq_conv hs0 hsd hρ hρc,
    (hρc.hasFDerivAt_convolution_right _ hKloc hρ x).fderiv]
  have hex := (hρc.fderiv ℝ).convolutionExists_right
    (((ContinuousLinearMap.lsmul ℝ ℝ).flip : Pos d →L[ℝ] ℝ →L[ℝ] Pos d).precompR (Pos d))
    hKloc (hρ.continuous_fderiv one_ne_zero) x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex e]
  congr 1

/-! ### Near part -/

theorem norm_near_le {s : ℝ} (hs0 : 0 ≤ s) (hsd : s = d - 2) {ρ : Pos d → ℝ} {G : ℝ}
    (hG : ∀ y, ‖fderiv ℝ ρ y‖ ≤ G) {ε : ℝ} (hε : 0 < ε) (x e : Pos d) :
    ‖∫ t, fderiv ℝ ρ (x - t) e • ((1 - cutε ε t) • rieszForce s t)‖ ≤
      G * ‖e‖ * (d * volume.real (ball (0 : Pos d) 1) * (2 * ε)) := by
  have hsd1 : s + 1 < d := by linarith
  have hd : 1 ≤ d := one_le_d_of hs0 hsd1
  obtain ⟨hni, hnv⟩ := near_integral (d := d) hd (b := 2 * ε) (β := s + 1) (by positivity) hsd1
  have hexp : (d : ℝ) - (s + 1) = 1 := by rw [hsd]; ring
  rw [hexp, Real.rpow_one, div_one] at hnv
  refine (norm_integral_le_of_norm_le (hni.const_mul (G * ‖e‖))
    (ae_of_all _ fun t => ?_)).trans (le_of_eq ?_)
  · show ‖fderiv ℝ ρ (x - t) e • ((1 - cutε ε t) • rieszForce s t)‖ ≤
      G * ‖e‖ * (if ‖t‖ ≤ 2 * ε then ‖t‖ ^ (-(s + 1)) else 0)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs with h
    · have h1 : |fderiv ℝ ρ (x - t) e| ≤ G * ‖e‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ ρ (x - t)).le_opNorm e).trans
          (mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _))
      have h2 : |1 - cutε ε t| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [cutε_nonneg ε t, cutε_le_one ε t]
      have h3 := LaneA.norm_rieszForce_le_rpow s t
      have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
      calc |fderiv ℝ ρ (x - t) e| * (|1 - cutε ε t| * ‖rieszForce s t‖)
          ≤ (G * ‖e‖) * (1 * ‖t‖ ^ (-(s + 1))) := by gcongr
        _ = G * ‖e‖ * ‖t‖ ^ (-(s + 1)) := by ring
    · push Not at h
      rw [cutε_eq_one hε h.le]
      simp
  · rw [integral_const_mul, hnv]

/-! ### Far part -/

theorem norm_far_le {s : ℝ} (hs0 : 0 ≤ s) (hsd : s = d - 2) {ρ : Pos d → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) {B : ℝ} (hB : ∀ y, |ρ y| ≤ B) {C1 : ℝ}
    (hC1 : 0 ≤ C1)
    (hK1 : ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce s) y‖ ≤ C1 * (LaneA.nearOne (s + 1) y + 1))
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (sbump d) z‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    (x e : Pos d) :
    ‖∫ t, fderiv ℝ ρ (x - t) e • (cutε ε t • rieszForce s t)‖ ≤
      B * M * ‖e‖ * 2 ^ d * volume.real (ball (0 : Pos d) 1) +
        ‖e‖ * C1 * (B * (d * volume.real (ball (0 : Pos d) 1) * Real.log (1 / ε)) +
          ∫ t, |ρ t|) := by
  have hsd1 : s + 1 < d := by linarith
  have hd : 1 ≤ d := one_le_d_of hs0 hsd1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hK : ContDiffOn ℝ 1 (rieszForce (d := d) s) {0}ᶜ :=
    (LaneH.contDiffOn_rieszForce (d := d) s).of_le (by exact_mod_cast le_top)
  set kc : Pos d → Pos d := fun t => cutε ε t • rieszForce s t with hkc
  have hkcC : ContDiff ℝ 1 kc := contDiff_cut_smul hK hε
  set φ : Pos d → ℝ := fun y => ρ (x - y) with hφ
  have hφC : ContDiff ℝ 1 φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := LaneH.hasCompactSupport_comp_sub hρc x
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hφd : ∀ y, HasFDerivAt φ (-(fderiv ℝ ρ (x - y))) y := by
    intro y
    have := (hρd (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    simpa [hφ, Function.comp_def] using this
  have hDφc : Continuous fun y => fderiv ℝ φ y e :=
    (hφC.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDφcs : HasCompactSupport fun y => fderiv ℝ φ y e :=
    (hφc.fderiv ℝ).comp_left (g := fun L : Pos d →L[ℝ] ℝ => L e) (by simp)
  have hkcc : Continuous kc := hkcC.continuous
  have hDkcc : Continuous fun y => fderiv ℝ kc y e :=
    (hkcC.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hIBP : ∫ y, φ y • fderiv ℝ kc y e = -∫ y, fderiv ℝ φ y e • kc y :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((hDφc.smul hkcc).integrable_of_hasCompactSupport hDφcs.smul_right)
      ((hφC.continuous.smul hDkcc).integrable_of_hasCompactSupport hφc.smul_right)
      ((hφC.continuous.smul hkcc).integrable_of_hasCompactSupport hφc.smul_right)
      (fun y _ => hφC.differentiable one_ne_zero y)
      (fun y _ => hkcC.differentiable one_ne_zero y)
  have hconv : (fun t => fderiv ℝ ρ (x - t) e • (cutε ε t • rieszForce s t)) =
      fun t => -(fderiv ℝ φ t e • kc t) := by
    funext t; rw [(hφd t).fderiv]; simp [hkc]
  rw [hconv, integral_neg, ← hIBP]
  -- split `φ • D(kc) e` into the boundary and the far piece
  have hne := ae_ne_zero (d := d) hd
  set A : Pos d → Pos d := fun y => φ y • (fderiv ℝ (cutε ε) y e • rieszForce s y) with hA
  set Bf : Pos d → Pos d := fun y => φ y • (cutε ε y • fderiv ℝ (rieszForce s) y e) with hBf
  have hsplit : (fun y => φ y • fderiv ℝ kc y e) =ᵐ[volume] fun y => A y + Bf y := by
    filter_upwards [hne] with y hy
    simp only [hkc, hA, hBf]
    rw [fderiv_cut_smul_apply hK _ hy, smul_add]
  have hKm : AEStronglyMeasurable (rieszForce (d := d) s) volume :=
    (LaneH.measurable_rieszForce s).aestronglyMeasurable
  -- boundary piece
  have hkb : ∀ y : Pos d, y ≠ 0 → ‖y‖ ≤ 1 → ‖rieszForce s y‖ ≤ 1 * ‖y‖ ^ (-(s + 1)) :=
    fun y _ _ => by rw [one_mul]; exact LaneA.norm_rieszForce_le_rpow s y
  have hAb := norm_boundary_le (F := Pos d) (by linarith : (0 : ℝ) ≤ s + 1) zero_le_one hkb
    (fun y => hB (x - y)) hM e hε hε1
  have hindi : Integrable ((closedBall (0 : Pos d) (2 * ε)).indicator
      (fun _ => B * (M * ε⁻¹ * ‖e‖) * (1 * ε ^ (-(s + 1))))) :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hAm : AEStronglyMeasurable A volume :=
    hφC.continuous.aestronglyMeasurable.smul
      ((((contDiff_cutε ε).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable.smul hKm)
  have hAint : Integrable A := hindi.mono' hAm (ae_of_all _ hAb)
  have hAle : ‖∫ y, A y‖ ≤ B * M * ‖e‖ * 2 ^ d * volume.real (ball (0 : Pos d) 1) := by
    refine (norm_integral_le_of_norm_le hindi (ae_of_all _ hAb)).trans (le_of_eq ?_)
    rw [integral_boundary_bound e hε]
    have hexp : (d : ℝ) - (s + 1) - 1 = 0 := by rw [hsd]; ring
    rw [hexp, Real.rpow_zero]
    ring
  -- far piece
  obtain ⟨hli, hlv⟩ := log_integral (d := d) hd hε (by linarith)
  set lf : Pos d → ℝ := fun t => if ε < ‖t‖ ∧ ‖t‖ ≤ 1 then ‖t‖ ^ (-(d : ℝ)) else 0 with hlf
  have hρabs : Integrable fun t => |ρ (x - t)| :=
    hφC.continuous.abs.integrable_of_hasCompactSupport hφc.abs
  set g : Pos d → ℝ := fun t => ‖e‖ * C1 * (B * lf t + |ρ (x - t)|) with hg
  have hgi : Integrable g := ((hli.const_mul B).add hρabs).const_mul (‖e‖ * C1)
  have hBfb : ∀ᵐ t, ‖Bf t‖ ≤ g t := by
    filter_upwards [hne] with t ht
    have hlf0 : 0 ≤ lf t := by
      simp only [hlf]
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
    have hg0 : 0 ≤ g t :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg hB0 hlf0) (abs_nonneg _))
    by_cases htε : ‖t‖ ≤ ε
    · have h0 : ‖Bf t‖ = 0 := by simp [hBf, cutε_eq_zero hε htε]
      rw [h0]; exact hg0
    · push Not at htε
      have hn := LaneA.nearOne_nonneg (d := d) (s + 1) t
      have hnl : LaneA.nearOne (s + 1) t ≤ lf t := by
        simp only [hlf]
        unfold LaneA.nearOne
        split_ifs with h1 h2 h2
        · rw [show s + 1 + 1 = (d : ℝ) by rw [hsd]; ring]
        · exact absurd ⟨htε, h1⟩ h2
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · exact le_rfl
      have h1 := abs_cutε_le_one ε t
      have h2 : ‖fderiv ℝ (rieszForce s) t e‖ ≤ C1 * (LaneA.nearOne (s + 1) t + 1) * ‖e‖ :=
        ((fderiv ℝ (rieszForce s) t).le_opNorm e).trans
          (mul_le_mul_of_nonneg_right (hK1 t ht) (norm_nonneg e))
      simp only [hBf]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |φ t| * (|cutε ε t| * ‖fderiv ℝ (rieszForce s) t e‖)
          ≤ |φ t| * (1 * (C1 * (LaneA.nearOne (s + 1) t + 1) * ‖e‖)) := by gcongr
        _ = ‖e‖ * C1 * (|φ t| * LaneA.nearOne (s + 1) t + |φ t|) := by ring
        _ ≤ g t := by
            simp only [hg]
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul (hB _) hnl hn hB0) le_rfl) (by positivity)
  have hBfm : AEStronglyMeasurable Bf volume :=
    hφC.continuous.aestronglyMeasurable.smul
      ((continuous_cutε ε).aestronglyMeasurable.smul
        (measurable_fderiv_apply_const ℝ (rieszForce (d := d) s) e).aestronglyMeasurable)
  have hBfint : Integrable Bf := hgi.mono' hBfm hBfb
  have hI : ∫ t, |ρ (x - t)| = ∫ t, |ρ t| := integral_sub_left_eq_self (fun t => |ρ t|) volume x
  have hBfle : ‖∫ y, Bf y‖ ≤ ‖e‖ * C1 *
      (B * (d * volume.real (ball (0 : Pos d) 1) * Real.log (1 / ε)) + ∫ t, |ρ t|) := by
    refine (norm_integral_le_of_norm_le hgi hBfb).trans (le_of_eq ?_)
    simp only [hg]
    rw [integral_const_mul, integral_add (hli.const_mul B) hρabs, integral_const_mul, hlv, hI]
  rw [integral_congr_ae hsplit, integral_add hAint hBfint]
  exact (norm_add_le _ _).trans (add_le_add hAle hBfle)

/-! ### N6a -/

/-- **N6a.** `s = d - 2`, `0 ≤ s`: there is `C = C(d, s)` such that for `ρ = spatialDensity f ∈ C¹_c`
with `|ρ| ≤ B`, `‖Dρ‖ ≤ G` and every split radius `0 < ε`, `2 ε ≤ 1`:
`‖D(rieszFieldSmooth s f)(x)‖ ≤ C (G ε + B (1 + log (1/ε)) + ‖ρ‖₁)`. -/
theorem exists_norm_fderiv_rieszFieldSmooth_le_log {s : ℝ} (hs0 : 0 ≤ s) (hsd : s = d - 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Phase d → ℝ, ContDiff ℝ 1 (spatialDensity f) →
      HasCompactSupport (spatialDensity f) → ∀ B G : ℝ, (∀ y, |spatialDensity f y| ≤ B) →
        (∀ y, ‖fderiv ℝ (spatialDensity f) y‖ ≤ G) → ∀ ε : ℝ, 0 < ε → 2 * ε ≤ 1 → ∀ x,
          ‖fderiv ℝ (rieszFieldSmooth s f) x‖ ≤
            C * (G * ε + B * (1 + Real.log (1 / ε)) + ∫ y, |spatialDensity f y|) := by
  have hsd1 : s + 1 < d := by linarith
  obtain ⟨C1, hC1, hK1⟩ := exists_norm_fderiv_rieszForce_le (d := d) hs0
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_sbump d
  set V := volume.real (ball (0 : Pos d) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hdV : 0 ≤ (d : ℝ) * V := mul_nonneg (Nat.cast_nonneg _) hV0
  refine ⟨2 * (d * V) + M * 2 ^ d * V + C1 * (d * V) + C1, by positivity,
    fun f hρ hρc B G hB hG ε hε hε1 x => ?_⟩
  set ρ := spatialDensity f with hρdef
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hL0 : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hI0 : 0 ≤ ∫ y, |ρ y| := integral_nonneg fun _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [fderiv_rieszFieldSmooth_apply hs0 hsd1 hρ hρc x e]
  -- split the kernel as `(1 - ψ_ε) K + ψ_ε K`
  have hd : 1 ≤ d := one_le_d_of hs0 hsd1
  have hKloc := LaneA.locallyIntegrable_rieszForce hd hs0 hsd1
  have hφC : ContDiff ℝ 1 (fun y => ρ (x - y)) := hρ.comp (contDiff_const.sub contDiff_id)
  have hDc : Continuous fun t => fderiv ℝ ρ (x - t) e :=
    ((hρ.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const
  have hDcs : HasCompactSupport fun t => fderiv ℝ ρ (x - t) e :=
    LaneH.hasCompactSupport_comp_sub
      ((hρc.fderiv ℝ).comp_left (g := fun L : Pos d →L[ℝ] ℝ => L e) (by simp)) x
  have hfull : Integrable fun t => fderiv ℝ ρ (x - t) e • rieszForce s t :=
    hKloc.integrable_smul_left_of_hasCompactSupport hDc hDcs
  have hKm : AEStronglyMeasurable (rieszForce (d := d) s) volume :=
    (LaneH.measurable_rieszForce s).aestronglyMeasurable
  have hint1 : Integrable fun t => fderiv ℝ ρ (x - t) e • ((1 - cutε ε t) • rieszForce s t) := by
    refine hfull.norm.mono' (hDc.aestronglyMeasurable.smul
      ((continuous_const.sub (continuous_cutε ε)).aestronglyMeasurable.smul hKm))
      (ae_of_all _ fun t => ?_)
    rw [norm_smul, norm_smul, norm_smul]
    have h2 : ‖1 - cutε ε t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [cutε_nonneg ε t, cutε_le_one ε t]
    calc ‖fderiv ℝ ρ (x - t) e‖ * (‖1 - cutε ε t‖ * ‖rieszForce s t‖)
        ≤ ‖fderiv ℝ ρ (x - t) e‖ * (1 * ‖rieszForce s t‖) := by gcongr
      _ = ‖fderiv ℝ ρ (x - t) e‖ * ‖rieszForce s t‖ := by ring
  have hint2 : Integrable fun t => fderiv ℝ ρ (x - t) e • (cutε ε t • rieszForce s t) := by
    refine hfull.norm.mono' (hDc.aestronglyMeasurable.smul
      ((continuous_cutε ε).aestronglyMeasurable.smul hKm)) (ae_of_all _ fun t => ?_)
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs (cutε ε t)]
    have h2 := abs_cutε_le_one ε t
    calc ‖fderiv ℝ ρ (x - t) e‖ * (|cutε ε t| * ‖rieszForce s t‖)
        ≤ ‖fderiv ℝ ρ (x - t) e‖ * (1 * ‖rieszForce s t‖) := by gcongr
      _ = ‖fderiv ℝ ρ (x - t) e‖ * ‖rieszForce s t‖ := by ring
  have hsplit : (fun t => fderiv ℝ ρ (x - t) e • rieszForce s t) =
      fun t => fderiv ℝ ρ (x - t) e • ((1 - cutε ε t) • rieszForce s t) +
        fderiv ℝ ρ (x - t) e • (cutε ε t • rieszForce s t) := by
    funext t
    rw [← smul_add, ← add_smul, sub_add_cancel, one_smul]
  rw [hsplit, integral_add hint1 hint2]
  have hN := norm_near_le hs0 hsd hG hε x e
  have hF := norm_far_le hs0 hsd hρ hρc hB hC1 hK1 hM hε hε1 x e
  refine (norm_add_le _ _).trans ((add_le_add hN hF).trans ?_)
  have he := norm_nonneg e
  have hc1 : 2 * (d * V) ≤ 2 * (d * V) + M * 2 ^ d * V + C1 * (d * V) + C1 := by
    have : 0 ≤ M * 2 ^ d * V + C1 * (d * V) + C1 := by positivity
    linarith
  have hc2 : M * 2 ^ d * V ≤ 2 * (d * V) + M * 2 ^ d * V + C1 * (d * V) + C1 := by
    have : 0 ≤ 2 * (d * V) + C1 * (d * V) + C1 := by positivity
    linarith
  have hc3 : C1 * (d * V) ≤ 2 * (d * V) + M * 2 ^ d * V + C1 * (d * V) + C1 := by
    have : 0 ≤ 2 * (d * V) + M * 2 ^ d * V + C1 := by positivity
    linarith
  have hc4 : C1 ≤ 2 * (d * V) + M * 2 ^ d * V + C1 * (d * V) + C1 := by
    have : 0 ≤ 2 * (d * V) + M * 2 ^ d * V + C1 * (d * V) := by positivity
    linarith
  set Cc := 2 * (d * V) + M * 2 ^ d * V + C1 * (d * V) + C1 with hCc
  have hGε : 0 ≤ G * ε := mul_nonneg hG0 hε.le
  have hBL : 0 ≤ B * Real.log (1 / ε) := mul_nonneg hB0 hL0
  have key : 2 * (d * V) * (G * ε) + M * 2 ^ d * V * B + C1 * (d * V) * (B * Real.log (1 / ε)) +
      C1 * ∫ y, |ρ y| ≤ Cc * (G * ε + B * (1 + Real.log (1 / ε)) + ∫ y, |ρ y|) := by
    have k1 := mul_le_mul_of_nonneg_right hc1 hGε
    have k2 := mul_le_mul_of_nonneg_right hc2 hB0
    have k3 := mul_le_mul_of_nonneg_right hc3 hBL
    have k4 := mul_le_mul_of_nonneg_right hc4 hI0
    nlinarith
  calc G * ‖e‖ * (d * V * (2 * ε)) +
        (B * M * ‖e‖ * 2 ^ d * V + ‖e‖ * C1 * (B * (d * V * Real.log (1 / ε)) + ∫ t, |ρ t|))
      = ‖e‖ * (2 * (d * V) * (G * ε) + M * 2 ^ d * V * B +
          C1 * (d * V) * (B * Real.log (1 / ε)) + C1 * ∫ y, |ρ y|) := by ring
    _ ≤ ‖e‖ * (Cc * (G * ε + B * (1 + Real.log (1 / ε)) + ∫ y, |ρ y|)) :=
        mul_le_mul_of_nonneg_left key he
    _ = Cc * (G * ε + B * (1 + Real.log (1 / ε)) + ∫ y, |ρ y|) * ‖e‖ := by ring

end KineticRiesz.Impl.LaneE.N6Log
