module

public import KineticRiesz.Impl.LaneD.RegularAvgNear

/-!
# L3 (eq:regularavg, source l.9636-9672, 9690-9760), author A

`regularAvg_core`: with the kernel cut at radius `r ≤ min τ 1`,
`|∫ ⟪amp v, -∫ g_s(y) ∇ρ(w v - y) dy⟫ dv| ≤ K r^{-σ} Mamp B`.
Pointwise, `⟪a, -∫ g_s ∇ρ(p - ·)⟫ = -DΦ₁(p) a - ∫ g₂(y) Dρ(p - y) a dy`, `Φ₁ = (cut r · g_s) ⋆ ρ`;
the first term is handled by `near_ibp`, the second by `far_term`.

`lemLocal_L3T` (D's `hL3T`, L3T_interface 8d21bd5d) and `lemLocal_L3` (the `hL3` binder of
`lemLocal_uniq`, L8_L9_interface 92bdd910, the `T = 1` instance with the same `σ`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.RegularAvg

open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneH

variable {d : ℕ}

theorem decayAll_gradient_single {N : ℝ} {ρ : Pos d → ℝ} (h : DecayAll N ρ) :
    DecayAll N (gradient ρ) :=
  (KineticRiesz.Impl.LaneD.SpatialDecay.decayAll_gradient (ρ := fun _ : Unit => ρ)
    ⟨fun _ => h.1, fun k => by obtain ⟨C, hC⟩ := h.2 k; exact ⟨C, fun _ x => hC x⟩⟩).single ()

theorem regularAvg_core {s σ η r τ M C : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hη : 0 < η) (hη1 : η ≤ 1) (hα : s - σ + η + 1 < d)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hrτ : r ≤ τ) (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) x‖ ≤ C)
    {w amp : Pos d → Pos d} (hw : ContDiff ℝ 2 w) (hamp : ContDiff ℝ 1 amp)
    (hw1 : ∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2)
    (hw2 : ∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ) {Mamp : ℝ}
    (hab : ∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1)))
    {ρ : Pos d → ℝ} (hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρd : ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C')
    {B : ℝ} (hB : ∀ x, |ρ x| ≤ B) (hBi : ∫ x, |ρ x| ≤ B) :
    |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
      (d * ((1 / s + 1 / η) * 2 * ((∫ y, nearOne (d := d) (s - σ + η) y) + 1) * (4 * |M| + 2) *
          ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) +
        (1 + 2 * (1 / s + 1 / η) * C) * ((∫ y, nearOne (d := d) (s - σ + η) y) + 1) *
          ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * r ^ (-σ) * Mamp * B := by
  have hd : 1 ≤ d := KineticRiesz.Impl.LaneD.FieldPackage.one_le_d hs
  have hs0 : 0 ≤ s := s_nonneg hs
  have hτ : 0 < τ := hr0.trans_le hrτ
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hw2 0)) hτ
  have hMabs : |M| = M := abs_of_nonneg hM
  have hMamp : 0 ≤ Mamp := by
    have := hab 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at this
    linarith [norm_nonneg (amp 0), norm_nonneg (fderiv ℝ amp 0)]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set ω : Pos d → ℝ := fun v => (1 + ‖v‖) ^ (-((d : ℝ) + 1)) with hω
  have hωi : Integrable ω := KineticRiesz.Impl.LaneD.SpatialDecay.integrable_vweight
  have hω0 : ∀ v, 0 ≤ ω v := fun v => Real.rpow_nonneg (by positivity) _
  set Kn := ∫ y, nearOne (d := d) (s - σ + η) y with hKn
  set Kω := ∫ v, ω v with hKω
  have hKn0 : 0 ≤ Kn := integral_nonneg fun y => nearOne_nonneg _ y
  have hKω0 : 0 ≤ Kω := integral_nonneg hω0
  set Cg := 1 / s + 1 / η with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  set Cf := 1 + 2 * Cg * C with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  have hrσ : 0 ≤ r ^ (-σ) := Real.rpow_nonneg hr0.le _
  -- decay of ρ
  have hN : (d : ℝ) + 1 < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hdec := decayAll_of_pow hρs hρd (d + 2)
  have hρdiff : Differentiable ℝ ρ := hρs.differentiable (by simp)
  have hρc : Continuous ρ := hρdiff.continuous
  have hρi : Integrable ρ := hdec.integrable (by linarith)
  obtain ⟨β, c, hβ, hc, hg⟩ := abs_rieszPotential_le_kernel hs
  have hgm := measurable_rieszPotential (d := d) s
  -- the near potential
  set g1 : Pos d → ℝ := fun y => cut r y * rieszPotential s y with hg1
  have hcutc : Continuous (cut (d := d) r) :=
    (bump0 : ContDiffBump (0 : Pos d)).continuous.comp (continuous_const_smul r⁻¹)
  have hg1m : Measurable g1 := hcutc.measurable.mul hgm
  have hg1le : ∀ y, |g1 y| ≤ c * (nearOne β y + (1 + ‖y‖)) := fun y => by
    simp only [hg1, abs_mul, abs_of_nonneg (cut_nonneg r y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le_one r y)).trans (hg y)
  have hg1near : ∀ y, |g1 y| ≤ Cg * (2 * r) ^ (1 - σ) * (nearOne (s - σ + η) y + 1) :=
    fun y => abs_near_le hs0 hσ1 hη hη1 hr0 hr1 y
  set Φ1 : Pos d → ℝ := conv g1 ρ with hΦ1
  have hΦ1d : ∀ p, HasFDerivAt Φ1 (conv g1 (fderiv ℝ ρ) p) p := fun p =>
    hasFDerivAt_conv hd hg1m hβ hc hg1le hN hdec p
  have hc1 : 0 ≤ Cg * (2 * r) ^ (1 - σ) := mul_nonneg hCg0 (Real.rpow_nonneg (by linarith) _)
  have hK := kernel_int hd hα hρc hρi hB hBi
  have hA0 : ∀ p, |Φ1 p| ≤ Cg * (2 * r) ^ (1 - σ) * (B * (Kn + 1)) := fun p => by
    have hm : AEStronglyMeasurable (fun y => g1 y * ρ (p - y)) volume :=
      hg1m.aestronglyMeasurable.mul (hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hbd : ∀ y, |g1 y * ρ (p - y)| ≤
        Cg * (2 * r) ^ (1 - σ) * ((nearOne (s - σ + η) y + 1) * |ρ (p - y)|) := fun y => by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg1near y) (abs_nonneg _)
    have hint : Integrable (fun y => g1 y * ρ (p - y)) :=
      ((hK p).1.const_mul _).mono' hm (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hbd y)
    show |∫ y, g1 y • ρ (p - y)| ≤ _
    simp only [smul_eq_mul]
    calc |∫ y, g1 y * ρ (p - y)| ≤ ∫ y, |g1 y * ρ (p - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, Cg * (2 * r) ^ (1 - σ) * ((nearOne (s - σ + η) y + 1) * |ρ (p - y)|) :=
          integral_mono hint.abs ((hK p).1.const_mul _) hbd
      _ = Cg * (2 * r) ^ (1 - σ) * ∫ y, (nearOne (s - σ + η) y + 1) * |ρ (p - y)| :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK p).2 hc1
  obtain ⟨C1, hC1⟩ := hdec.fderiv.bound
  have hA1 : ∀ p, ‖fderiv ℝ Φ1 p‖ ≤ Cg * (2 * r) ^ (1 - σ) *
      (|C1| * nearConst d (s - σ + η) + ∫ x, ‖fderiv ℝ ρ x‖) := fun p => by
    rw [(hΦ1d p).fderiv]
    refine norm_conv_le hd hα hc1 hg1near (hdec.fderiv.integrable (by linarith)) (fun x => ?_) le_rfl p
    refine (hC1 x).trans ?_
    calc C1 * (1 + ‖x‖) ^ (-((d + 2 : ℕ) : ℝ)) ≤ |C1| * 1 :=
          mul_le_mul (le_abs_self _) (weight_le_one (by positivity) x)
            (weight_nonneg _ x) (abs_nonneg _)
      _ = |C1| := mul_one _
  have hnear := near_ibp hτ hw hamp hw1 hw2 hab (fun p => (hΦ1d p).differentiableAt) hA0 hA1
  -- the pointwise decomposition
  have hgrad := decayAll_gradient_single hdec
  have hint_g : ∀ p, Integrable (fun y => rieszPotential s y • gradient ρ (p - y)) := fun p => by
    obtain ⟨Cg', hCg'⟩ := hgrad.bound
    exact integrable_conv_integrand hd hgm hβ hc hg hN hgrad.continuous hCg' p
  have hint_d : ∀ p, Integrable (fun y => g1 y • fderiv ℝ ρ (p - y)) := fun p =>
    integrable_conv_integrand hd hg1m hβ hc hg1le hN hdec.fderiv.continuous hC1 p
  have hfar := fun a p => far_term hs hσ0 hσ1 hη hη1 hα hr0 hr1 hC0 hC hρs hρd hB hBi a p
  set F2 : Pos d → Pos d → ℝ :=
    fun p a => ∫ y, (1 - cut r y) * rieszPotential s y * fderiv ℝ ρ (p - y) a with hF2
  have hpt : ∀ a p, inner ℝ a (-∫ y, rieszPotential s y • gradient ρ (p - y)) =
      -(fderiv ℝ Φ1 p a) - F2 p a := fun a p => by
    rw [inner_neg_right, ← integral_inner (hint_g p)]
    have e1 : ∀ y, inner ℝ a (rieszPotential s y • gradient ρ (p - y)) =
        g1 y * fderiv ℝ ρ (p - y) a + (1 - cut r y) * rieszPotential s y * fderiv ℝ ρ (p - y) a :=
      fun y => by
        rw [inner_smul_right, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
        simp only [hg1]; ring
    simp_rw [e1]
    have hi1 : Integrable (fun y => g1 y * fderiv ℝ ρ (p - y) a) := by
      have := (hint_d p).apply_continuousLinearMap a
      simpa [ContinuousLinearMap.smul_apply, smul_eq_mul] using this
    rw [integral_add hi1 (hfar a p).1, (hΦ1d p).fderiv, conv,
      ContinuousLinearMap.integral_apply (hint_d p)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  -- integrability in `v`
  have hGc : Continuous (fun p => -∫ y, rieszPotential s y • gradient ρ (p - y)) :=
    (continuous_iff_continuousAt.2 fun p =>
      (hasFDerivAt_conv hd hgm hβ hc hg hN hgrad p).continuousAt).neg
  have hampc : Continuous amp := hamp.continuous
  have hwc : Continuous w := hw.continuous
  have hfarb : ∀ a p, |F2 p a| ≤ Cf * r ^ (-σ) * ‖a‖ * (B * (Kn + 1)) := fun a p => (hfar a p).2
  set A1 := Cg * (2 * r) ^ (1 - σ) * (|C1| * nearConst d (s - σ + η) + ∫ x, ‖fderiv ℝ ρ x‖)
  have hI : Integrable (fun v => inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))) := by
    refine ((hωi.const_mul Mamp).const_mul (A1 + Cf * r ^ (-σ) * (B * (Kn + 1)))).mono'
      ((hampc.inner (hGc.comp hwc)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, hpt]
    have h1 : |fderiv ℝ Φ1 (w v) (amp v)| ≤ A1 * ‖amp v‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ Φ1 (w v)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hA1 _) (norm_nonneg _))
    have h2 := hfarb (amp v) (w v)
    have ha : ‖amp v‖ ≤ Mamp * ω v := by linarith [hab v, norm_nonneg (fderiv ℝ amp v)]
    have hA1' : 0 ≤ A1 := (norm_nonneg _).trans (hA1 0)
    calc |-(fderiv ℝ Φ1 (w v) (amp v)) - F2 (w v) (amp v)|
        ≤ |fderiv ℝ Φ1 (w v) (amp v)| + |F2 (w v) (amp v)| := by
          rw [sub_eq_add_neg, ← neg_add]; rw [abs_neg]; exact abs_add_le _ _
      _ ≤ A1 * ‖amp v‖ + Cf * r ^ (-σ) * ‖amp v‖ * (B * (Kn + 1)) := add_le_add h1 h2
      _ = (A1 + Cf * r ^ (-σ) * (B * (Kn + 1))) * ‖amp v‖ := by ring
      _ ≤ (A1 + Cf * r ^ (-σ) * (B * (Kn + 1))) * (Mamp * ω v) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
  have hI2 : Integrable (fun v => F2 (w v) (amp v)) := by
    have : (fun v => F2 (w v) (amp v)) = fun v =>
        -(fderiv ℝ Φ1 (w v) (amp v)) -
          inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y)) := by
      funext v; rw [hpt]; ring
    rw [this]; exact hnear.1.neg.sub hI
  have hsplit : ∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y)) =
      -(∫ v, fderiv ℝ Φ1 (w v) (amp v)) - ∫ v, F2 (w v) (amp v) := by
    simp_rw [hpt]
    rw [integral_sub (f := fun v => -(fderiv ℝ Φ1 (w v) (amp v))) (by exact hnear.1.neg) hI2, integral_neg]
  rw [hsplit]
  -- the two bounds
  have hfarI : |∫ v, F2 (w v) (amp v)| ≤ Cf * r ^ (-σ) * (B * (Kn + 1)) * (Mamp * Kω) := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ v, |F2 (w v) (amp v)| ≤ ∫ v, Cf * r ^ (-σ) * (B * (Kn + 1)) * (Mamp * ω v) :=
          integral_mono hI2.abs ((hωi.const_mul Mamp).const_mul _) fun v => by
            have ha : ‖amp v‖ ≤ Mamp * ω v := by
              linarith [hab v, norm_nonneg (fderiv ℝ amp v)]
            calc |F2 (w v) (amp v)| ≤ Cf * r ^ (-σ) * ‖amp v‖ * (B * (Kn + 1)) := hfarb _ _
              _ = Cf * r ^ (-σ) * (B * (Kn + 1)) * ‖amp v‖ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = Cf * r ^ (-σ) * (B * (Kn + 1)) * (Mamp * Kω) := by
          rw [integral_const_mul, integral_const_mul]
  have hpow : (2 * r) ^ (1 - σ) / τ ≤ 2 * r ^ (-σ) := by
    rw [Real.mul_rpow (by norm_num) hr0.le, Real.rpow_sub hr0, Real.rpow_one, Real.rpow_neg hr0.le]
    have h2s : (2 : ℝ) ^ (1 - σ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - σ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hrσ' : 0 < r ^ σ := Real.rpow_pos_of_pos hr0 σ
    rw [div_le_iff₀ hτ]
    calc 2 ^ (1 - σ) * (r / r ^ σ) ≤ 2 * (r / r ^ σ) :=
          mul_le_mul_of_nonneg_right h2s (by positivity)
      _ ≤ 2 * (τ / r ^ σ) := by gcongr
      _ = 2 * (r ^ σ)⁻¹ * τ := by ring
  have hnearI : |∫ v, fderiv ℝ Φ1 (w v) (amp v)| ≤
      d * (Cg * 2 * (Kn + 1) * (4 * M + 2) * Kω) * r ^ (-σ) * Mamp * B := by
    refine hnear.2.trans (le_of_eq_of_le rfl ?_)
    have e : (d : ℝ) * (Cg * (2 * r) ^ (1 - σ) * (B * (Kn + 1)) *
        ((4 * M + 2) / τ * Mamp * Kω)) =
        d * (Cg * (Kn + 1) * (4 * M + 2) * Kω) * Mamp * B * ((2 * r) ^ (1 - σ) / τ) := by
      field_simp
    rw [e]
    have h0 : 0 ≤ (d : ℝ) * (Cg * (Kn + 1) * (4 * M + 2) * Kω) * Mamp * B := by positivity
    calc (d : ℝ) * (Cg * (Kn + 1) * (4 * M + 2) * Kω) * Mamp * B * ((2 * r) ^ (1 - σ) / τ)
        ≤ (d : ℝ) * (Cg * (Kn + 1) * (4 * M + 2) * Kω) * Mamp * B * (2 * r ^ (-σ)) :=
          mul_le_mul_of_nonneg_left hpow h0
      _ = _ := by ring
  rw [hMabs]
  calc |-(∫ v, fderiv ℝ Φ1 (w v) (amp v)) - ∫ v, F2 (w v) (amp v)|
      ≤ |∫ v, fderiv ℝ Φ1 (w v) (amp v)| + |∫ v, F2 (w v) (amp v)| := by
        rw [sub_eq_add_neg, ← neg_add, abs_neg]; exact abs_add_le _ _
    _ ≤ d * (Cg * 2 * (Kn + 1) * (4 * M + 2) * Kω) * r ^ (-σ) * Mamp * B +
        Cf * r ^ (-σ) * (B * (Kn + 1)) * (Mamp * Kω) := add_le_add hnearI hfarI
    _ = _ := by ring

/-- `hL3T` (D's L3T_interface 8d21bd5d): eq:regularavg on `0 < τ ≤ T`. -/
theorem lemLocal_L3T {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
  ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ M T : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ T →
    ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
      (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
      (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ) →
      ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
      ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
        (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
        ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
          |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
            C * (1 + τ ^ (-σ)) * Mamp * B := by
  set m : ℝ := max 0 (1 + s - d) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hsd : s < d := by
    rcases hs with h | h
    · exact h.2
    · rw [h.1]; exact_mod_cast (by omega : 0 < d)
  have hm1 : m < 1 := max_lt one_pos (by linarith)
  have hsm : 1 + s - d ≤ m := le_max_right _ _
  refine ⟨(1 + m) / 2, by linarith, by linarith, fun M T => ?_⟩
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_fderiv_bump0 (d := d)
  have hKn0 : 0 ≤ ∫ y, nearOne (d := d) (s - (1 + m) / 2 + (1 - m) / 4) y :=
    integral_nonneg fun y => nearOne_nonneg _ y
  have hKω0 : 0 ≤ ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) :=
    integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  have hs0 : 0 ≤ s := s_nonneg hs
  have hη : 0 < (1 - m) / 4 := by linarith
  refine ⟨(d * ((1 / s + 1 / ((1 - m) / 4)) * 2 *
      ((∫ y, nearOne (d := d) (s - (1 + m) / 2 + (1 - m) / 4) y) + 1) * (4 * |M| + 2) *
        ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) +
      (1 + 2 * (1 / s + 1 / ((1 - m) / 4)) * Cχ) *
        ((∫ y, nearOne (d := d) (s - (1 + m) / 2 + (1 - m) / 4) y) + 1) *
        ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))), by positivity, ?_⟩
  intro τ hτ _ w amp hw hamp hw1 hw2 Mamp hab ρ hρs hρd B hB hBi
  have hr0 : 0 < min τ 1 := lt_min hτ one_pos
  have hcore := regularAvg_core (σ := (1 + m) / 2) (η := (1 - m) / 4) hs (by linarith)
    (by linarith) hη (by linarith) (by linarith) hr0 (min_le_right _ _) (min_le_left _ _)
    hCχ0 hCχ hw hamp hw1 hw2 hab hρs hρd hB hBi
  have hMamp : 0 ≤ Mamp := by
    have := hab 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at this
    linarith [norm_nonneg (amp 0), norm_nonneg (fderiv ℝ amp 0)]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hpow : min τ 1 ^ (-((1 + m) / 2)) ≤ 1 + τ ^ (-((1 + m) / 2)) := by
    rcases le_total τ 1 with h | h
    · rw [min_eq_left h]; linarith [Real.rpow_nonneg hτ.le (-((1 + m) / 2))]
    · rw [min_eq_right h, Real.one_rpow]; linarith [Real.rpow_nonneg hτ.le (-((1 + m) / 2))]
  refine hcore.trans ?_
  have hK : 0 ≤ (d * ((1 / s + 1 / ((1 - m) / 4)) * 2 *
      ((∫ y, nearOne (d := d) (s - (1 + m) / 2 + (1 - m) / 4) y) + 1) * (4 * |M| + 2) *
        ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) +
      (1 + 2 * (1 / s + 1 / ((1 - m) / 4)) * Cχ) *
        ((∫ y, nearOne (d := d) (s - (1 + m) / 2 + (1 - m) / 4) y) + 1) *
        ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := by positivity
  gcongr

/-- `hL3` (the binder of `lemLocal_uniq`, L8_L9_interface 92bdd910): the `T = 1` instance. -/
theorem lemLocal_L3 {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ M * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C * (1 + τ ^ (-σ)) * Mamp * B := by
  obtain ⟨σ, hσ0, hσ1, hT⟩ := lemLocal_L3T (d := d) s hs
  exact ⟨σ, hσ0, hσ1, fun M => hT M 1⟩

end KineticRiesz.Impl.LaneD.RegularAvg
