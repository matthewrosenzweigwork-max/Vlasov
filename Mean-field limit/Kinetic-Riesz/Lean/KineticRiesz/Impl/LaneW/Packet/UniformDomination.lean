module

public import KineticRiesz.Impl.LaneW.Packet.FreeLimitAux
public import KineticRiesz.Impl.LaneH.Packet.MomentId
public import KineticRiesz.Impl.LaneH.G4b.Comp

/-! # Lane W (Claude Sonnet 5.5): lem:packet P29, S-L2 `uniform_domination`
Author: lane W, 2026-12-16.  Reviewer: Q.  Statement text: `notes/SL2_uniform_domination_stmt.lean.txt` (H fit check FIT, SL_FIT_CHECK c4a3f9b4).
From the uniform force bound `‖F_t‖_∞ ≤ CF (1+t)^(-(1+s))` (S-H4, one `CF` for all couplings `κ ∈ (0, κ₀)`) we derive
* `vel_bound_of_force`: along every characteristic `‖V_t‖ ≤ ‖V_0‖ + κ |CF| / s` (comparison with `‖z.2‖ + (κ|CF|/s)(1 - (1+u)^(-s))`),
  so the velocity bound uniform in `κ` is a consequence of the force bound and the ODE (it is not taken from the one-coupling S-H5 (a));
* `uniform_domination`: `|J_κ(t)| ≤ C (1+t)^(-(1+s))` with one `C` for all `κ ∈ (0, κ₀)` and `t > 0`: P25 (b) `moment_slice` pulls the integral back to the finite
  measure `densMeas f₀` (compact support), `|B(v,w)| ≤ 2 ‖v‖ ‖w‖` (`abs_packetB_le`).
Reuse (provenance): `LaneW.Packet.FreeLimitAux.ae_snd_bound` (own), `Packet.MomentId` (`flowPackage`, `moment_slice`, `densMeas_init_finite`; lane H, R401), `Packet.FreeLim.abs_packetB_le`,
`LaneA.CharFlow.charFlow_hasDeriv_snd`, `G4b.exists_smoothCharFlow`.  No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneW.Packet

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.Impl.LaneH.Packet

variable {d : ℕ}

/-- The velocity along a characteristic of a coupling-`κ` solution stays within `κ |CF| / s` of its initial value if the force
satisfies `‖F_t‖_∞ ≤ CF (1+t)^(-(1+s))` on `[0,T]`. -/
theorem vel_bound_of_force {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hs0 : 0 < s) (hT : 0 < T)
    (hκ : 0 ≤ κ) {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) {CF : ℝ}
    (hCF : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ CF * (1 + t) ^ (-(1 + s)))
    (z : Phase d) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) :
    ‖(Φ τ z).2‖ ≤ ‖z.2‖ + κ * |CF| / s := by
  obtain ⟨L, B, hL, hB, hm, h0, hder⟩ := flowPackage hs hT hf hΦ
  have hderS : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => (Φ u z).2)
      (κ • rieszFieldSmooth s (f t) (Φ t z).1) (Icc 0 T) t := fun t ht =>
    KineticRiesz.LaneA.charFlow_hasDeriv_snd (F := fun t x => κ • rieszFieldSmooth s (f t) x) hder z ht
  have hsne : s ≠ 0 := hs0.ne'
  have hA0 : 0 ≤ κ * |CF| / s := by positivity
  have hBd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun u : ℝ => ‖z.2‖ + κ * |CF| / s * (1 - (1 + u) ^ (-s)))
      (κ * |CF| * (1 + x) ^ (-(1 + s))) x := by
    intro x hx
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := h1.rpow_const (p := -s) (Or.inl (by linarith : (0 : ℝ) < 1 + x).ne')
    have h3 := ((h2.const_sub 1).const_mul (κ * |CF| / s)).const_add ‖z.2‖
    convert h3 using 1
    rw [show -s - 1 = -(1 + s) by ring]
    field_simp
  have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have hcomp := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun u => (Φ u z).2) (a := 0) (b := τ)
    (f' := fun u => κ • rieszFieldSmooth s (f u) (Φ u z).1)
    (fun u hu => (hderS u (hsub hu)).continuousWithinAt.mono hsub)
    (fun u hu => (hderS u (hsub (Ico_subset_Icc_self hu))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (show u ∈ Ico (0 : ℝ) T from ⟨hu.1, lt_of_lt_of_le hu.2 hτ.2⟩)))
    (B := fun u : ℝ => ‖z.2‖ + κ * |CF| / s * (1 - (1 + u) ^ (-s)))
    (B' := fun u : ℝ => κ * |CF| * (1 + u) ^ (-(1 + s)))
    (by rw [h0 z]; simp)
    (fun u hu => (hBd u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hBd u hu.1).hasDerivWithinAt)
    (fun u hu => by
      have hu' : u ∈ Icc (0 : ℝ) T := hsub (Ico_subset_Icc_self hu)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      exact (hCF u hu' _).trans (mul_le_mul_of_nonneg_right (le_abs_self CF)
        (Real.rpow_nonneg (by linarith [hu.1]) _)))
  have h := hcomp (x := τ) ⟨hτ.1, le_rfl⟩
  have hpow : 0 ≤ (1 + τ) ^ (-s) := by
    have : (0 : ℝ) ≤ 1 + τ := by linarith [hτ.1]
    positivity
  have : κ * |CF| / s * (1 - (1 + τ) ^ (-s)) ≤ κ * |CF| / s := by nlinarith
  linarith

/-- **S-L2** (`uniform_domination`). One constant `C` bounds the P29 time integrand by `C (1+t)^(-(1+s))` for all `κ ∈ (0, κ₀)` and `t > 0`. -/
theorem uniform_domination (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hc : HasCompactSupport f₀) {κ0 : ℝ} (fam : ℝ → ℝ → Phase d → ℝ)
    (hsol : ∀ κ ∈ Ioo 0 κ0, ∀ T : ℝ, 0 < T → IsSmoothRieszSol s κ f₀ 0 T (fam κ))
    (hF : ∃ CF : ℝ, ∀ κ ∈ Ioo 0 κ0, ∀ t : ℝ, 0 ≤ t → ∀ x : Pos d,
      ‖rieszFieldSmooth s (fam κ t) x‖ ≤ CF * (1 + t) ^ (-(1 + s))) :
    ∃ C : ℝ, ∀ κ ∈ Ioo 0 κ0, ∀ t ∈ Ioi (0 : ℝ),
      ‖∫ z, packetB hd z.2 (rieszFieldSmooth s (fam κ t) z.1) ∂(densMeas (fam κ t))‖ ≤
        C * (1 + t) ^ (-(1 + s)) := by
  obtain ⟨CF, hCF⟩ := hF
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, hsd⟩
  obtain ⟨R, hR0, hR⟩ := ae_snd_bound hc
  refine ⟨2 * (R + κ0 * |CF| / s) * CF * (densMeas f₀).real univ, fun κ hκ t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  have hT : (0 : ℝ) < t + 1 := by linarith
  have hf := hsol κ hκ (t + 1) hT
  obtain ⟨Φ, hΦ⟩ := KineticRiesz.Impl.LaneH.G4b.exists_smoothCharFlow hs hf le_rfl hT.le
  have htT : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht0.le, by linarith⟩
  have : IsFiniteMeasure (densMeas f₀) := densMeas_init_finite hT hf hc
  have hw : 0 < (1 + t) ^ (-(1 + s)) := by positivity
  have hCFnn : 0 ≤ CF := by
    have h := hCF κ hκ 0 le_rfl 0
    have h2 : 0 ≤ ‖rieszFieldSmooth s (fam κ 0) 0‖ := norm_nonneg _
    have h3 : (0 : ℝ) < (1 + 0) ^ (-(1 + s)) := by norm_num
    exact (mul_nonneg_iff_of_pos_right h3).1 (h2.trans h)
  have hVn : 0 ≤ R + κ0 * |CF| / s := by
    have : 0 ≤ κ0 * |CF| / s := div_nonneg (mul_nonneg (hκ.1.le.trans hκ.2.le) (abs_nonneg _)) hs0.le
    linarith
  have hFbd : ∀ t' ∈ Icc (0 : ℝ) (t + 1), ∀ x,
      ‖rieszFieldSmooth s (fam κ t') x‖ ≤ CF * (1 + t') ^ (-(1 + s)) := fun t' ht' x => hCF κ hκ t' ht'.1 x
  rw [← moment_slice hd hs hT hf hΦ htT]
  have hbound : ∀ᵐ z ∂(densMeas f₀), ‖packetB hd (Φ t z).2 (rieszFieldSmooth s (fam κ t) (Φ t z).1)‖ ≤
      2 * (R + κ0 * |CF| / s) * (CF * (1 + t) ^ (-(1 + s))) := by
    filter_upwards [hR] with z hz
    have hv : ‖(Φ t z).2‖ ≤ R + κ0 * |CF| / s := by
      have h1 := vel_bound_of_force hs hs0 hT hκ.1.le hf hΦ hFbd z htT
      have h2 : κ * |CF| / s ≤ κ0 * |CF| / s :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ.2.le (abs_nonneg _)) hs0.le
      linarith
    have hFw := hFbd t htT (Φ t z).1
    have hB := abs_packetB_le hd (Φ t z).2 (rieszFieldSmooth s (fam κ t) (Φ t z).1)
    rw [Real.norm_eq_abs]
    calc _ ≤ 2 * (‖(Φ t z).2‖ * ‖rieszFieldSmooth s (fam κ t) (Φ t z).1‖) := hB
      _ ≤ 2 * ((R + κ0 * |CF| / s) * (CF * (1 + t) ^ (-(1 + s)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hv hFw (norm_nonneg _) hVn) (by norm_num)
      _ = _ := by ring
  have hint := norm_integral_le_of_norm_le_const hbound
  refine hint.trans (le_of_eq ?_)
  ring

end KineticRiesz.Impl.LaneW.Packet

end
