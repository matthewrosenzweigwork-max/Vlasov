module

public import KineticRiesz.Impl.LaneD.PairI1M0

/-!
# th:failure (i), Fi5 step G1 (at risk, PRD-55 addendum pending): `s = 0` inverse Lipschitz

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/FI5_PRD55_ADDENDUM.txt (G1). Port of L3/L4
(PairSection.section_dist, PairInverse.central_inverse_lip, PairThetaLip) to the log interaction at
one fixed coupling `(lam, N)`; constants from the compact parameter set only (N6).

* `thetaLog_sub_le`: `|θ(b) - θ(b')| ≤ (π/2)(1 + 2B²)|b - b'|` on `[0,B]` (direct integrand bound, N5);
* `qParam0_lip`: `k ↦ (p, n₋, n₊, u₀)` Lipschitz for `b ∈ [0,B]`, unit `A, B`;
* `secParam0`, `secParam0_eq`, `contDiffOn_secParam0`: the closest-approach section determines `k`;
* `sigma_abs0`: `κ |t - τ| ≤ |σ(t)|`;
* `central_inverse_lip0`: `|qParam 0 k - qParam 0 k'| ≤ L |w 0 0 - w' 0 0|` on `kSet`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairInverse0

open MeasureTheory Set Filter Metric Topology intervalIntegral KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneD.PairSection KineticRiesz.Impl.LaneD.PairInverse
open KineticRiesz.Impl.LaneD.PairMeas KineticRiesz.Impl.LaneD.PairI1M0
open KineticRiesz.Impl.LaneD.PairThetaRange

variable {d : ℕ} {lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}

/-! ### `thetaLog` is Lipschitz on `[0, B]` -/

theorem neg_two_log_ge {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 1 - u ^ 2 ≤ -2 * Real.log u := by
  have h := Real.log_le_sub_one_of_pos hu.1
  nlinarith [hu.1, hu.2]

theorem thetaLog_integrand_sub_le {B b b' u : ℝ} (hb : b ∈ Icc 0 B) (hb' : b' ∈ Icc 0 B)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖b / Real.sqrt (b ^ 2 * (1 - u ^ 2) - 2 * Real.log u) -
        b' / Real.sqrt (b' ^ 2 * (1 - u ^ 2) - 2 * Real.log u)‖ ≤
      (1 + 2 * B ^ 2) * |b - b'| * (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hq := one_sub_sq_pos hu
  have hl := neg_two_log_ge hu
  rw [rpow_neg_half_eq hq.le]
  set q := 1 - u ^ 2 with hqdef
  set X := b ^ 2 * q - 2 * Real.log u with hXdef
  set Y := b' ^ 2 * q - 2 * Real.log u with hYdef
  have hX : q ≤ X := by
    have := mul_nonneg (sq_nonneg b) hq.le
    rw [hXdef]; linarith
  have hY : q ≤ Y := by
    have := mul_nonneg (sq_nonneg b') hq.le
    rw [hYdef]; linarith
  have hB : 0 ≤ B := hb.1.trans hb.2
  have hD : |X - Y| ≤ 2 * B * |b - b'| * q := by
    have e : X - Y = (b - b') * (b + b') * q := by rw [hXdef, hYdef]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg (by linarith [hb.1, hb'.1] : 0 ≤ b + b')]
    have h2 : b + b' ≤ 2 * B := by linarith [hb.2, hb'.2]
    have h3 := abs_nonneg (b - b')
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h3) hq.le
    linarith [h4]
  have hinv := PairThetaLip.inv_sqrt_sub_le hq hq hX hY hX hD
  have hsq := Real.sqrt_pos.2 hq
  have hsX : Real.sqrt q ≤ Real.sqrt X := Real.sqrt_le_sqrt hX
  have hX0 : 0 < X := hq.trans_le hX
  have hsX0 := Real.sqrt_pos.2 hX0
  have e2 : b / Real.sqrt X - b' / Real.sqrt Y =
      (b - b') * (1 / Real.sqrt X) + b' * (1 / Real.sqrt X - 1 / Real.sqrt Y) := by ring
  rw [Real.norm_eq_abs, e2]
  have h1 : |(b - b') * (1 / Real.sqrt X)| ≤ |b - b'| * (1 / Real.sqrt q) := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 hsX0)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hsq hsX) (abs_nonneg _)
  have h2 : |b' * (1 / Real.sqrt X - 1 / Real.sqrt Y)| ≤
      B * (2 * B * |b - b'| * q / (q * Real.sqrt q)) := by
    rw [abs_mul, abs_of_nonneg hb'.1]
    exact mul_le_mul hb'.2 hinv (abs_nonneg _) hB
  have e3 : 2 * B * |b - b'| * q / (q * Real.sqrt q) = 2 * B * |b - b'| * (1 / Real.sqrt q) := by
    have := hq.ne'
    have := hsq.ne'
    field_simp
  rw [e3] at h2
  calc _ ≤ |(b - b') * (1 / Real.sqrt X)| + |b' * (1 / Real.sqrt X - 1 / Real.sqrt Y)| :=
        abs_add_le _ _
    _ ≤ |b - b'| * (1 / Real.sqrt q) + B * (2 * B * |b - b'| * (1 / Real.sqrt q)) :=
        add_le_add h1 h2
    _ = _ := by ring

theorem thetaLog_sub_le {B b b' : ℝ} (hb : b ∈ Icc 0 B) (hb' : b' ∈ Icc 0 B) :
    |PairAngle.thetaLog b - PairAngle.thetaLog b'| ≤
      Real.pi / 2 * (1 + 2 * B ^ 2) * |b - b'| := by
  have hi : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable
      (fun u : ℝ => c / Real.sqrt (c ^ 2 * (1 - u ^ 2) - 2 * Real.log u)) volume 0 1 :=
    fun c hc => intervalIntegrable_of_dom (measurable_thetaLog_integrand c)
      fun _ hu => norm_thetaLog_integrand_le hc hu
  unfold PairAngle.thetaLog
  rw [← intervalIntegral.integral_sub (hi b hb.1) (hi b' hb'.1), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (domInt.const_mul ((1 + 2 * B ^ 2) * |b - b'|))).trans (le_of_eq ?_)
  · filter_upwards [ae_Ioo fun u hu => thetaLog_integrand_sub_le hb hb' hu] with u hu hmem
    exact hu (by rwa [uIoc_of_le zero_le_one])
  · rw [intervalIntegral.integral_const_mul, integral_dom]
    ring

/-- `k ↦ (p, n₋, n₊, u₀)` is Lipschitz for `b ∈ [0,B]` with unit `A, B` (`s = 0`). -/
theorem qParam0_lip {B : ℝ} {k k' : PairParam d} (he : k.2.1 ∈ Icc 0 B) (he' : k'.2.1 ∈ Icc 0 B)
    (hA : ‖k.2.2.1‖ = 1) (hB : ‖k.2.2.2.1‖ = 1) :
    dist (qParam 0 k) (qParam 0 k') ≤
      (2 * (Real.pi / 2 * (1 + 2 * B ^ 2)) + 2) * dist k k' := by
  set Lθ := Real.pi / 2 * (1 + 2 * B ^ 2)
  have hLθ : 0 ≤ Lθ := by positivity
  have hδ : 0 ≤ dist k k' := dist_nonneg
  have hθ : |pairTheta 0 k.2.1 - pairTheta 0 k'.2.1| ≤ Lθ * dist k k' := by
    simp only [pairTheta, ↓reduceIte]
    refine (thetaLog_sub_le he he').trans (mul_le_mul_of_nonneg_left ?_ hLθ)
    rw [← Real.dist_eq]
    exact (dist_fst_le' k.2 k'.2).trans (dist_snd_le' k k')
  have hud : dist k.2.2.2.2 k'.2.2.2.2 ≤ dist k k' :=
    (dist_snd_le' k.2.2.2 k'.2.2.2).trans ((dist_snd_le' k.2.2 k'.2.2).trans
      ((dist_snd_le' k.2 k'.2).trans (dist_snd_le' k k')))
  have hAd : ‖k.2.2.1 - k'.2.2.1‖ ≤ dist k k' := by
    rw [← dist_eq_norm]
    exact (dist_fst_le' k.2.2 k'.2.2).trans ((dist_snd_le' k.2 k'.2).trans (dist_snd_le' k k'))
  have hBd : ‖k.2.2.2.1 - k'.2.2.2.1‖ ≤ dist k k' := by
    rw [← dist_eq_norm]
    exact (dist_fst_le' k.2.2.2 k'.2.2.2).trans ((dist_snd_le' k.2.2 k'.2.2).trans
      ((dist_snd_le' k.2 k'.2).trans (dist_snd_le' k k')))
  have hpd : dist k.1 k'.1 ≤ dist k k' := dist_fst_le' k k'
  have hcos := Real.abs_cos_sub_cos_le (pairTheta 0 k.2.1) (pairTheta 0 k'.2.1)
  have hsin := Real.abs_sin_sub_sin_le (pairTheta 0 k.2.1) (pairTheta 0 k'.2.1)
  have hframe : ∀ σc : ℝ, σc = 1 ∨ σc = -1 →
      ‖((σc * Real.cos (pairTheta 0 k.2.1)) • k.2.2.1 + Real.sin (pairTheta 0 k.2.1) • k.2.2.2.1) -
        ((σc * Real.cos (pairTheta 0 k'.2.1)) • k'.2.2.1 +
          Real.sin (pairTheta 0 k'.2.1) • k'.2.2.2.1)‖ ≤ (2 * Lθ + 2) * dist k k' := by
    intro σc hσc
    have hσ1 : |σc| = 1 := by rcases hσc with h | h <;> simp [h]
    refine (norm_frame_sub_le hA hB ?_ (Real.abs_sin_le_one _)).trans ?_
    · rw [abs_mul, hσ1, one_mul]; exact Real.abs_cos_le_one _
    · rw [← mul_sub, abs_mul, hσ1, one_mul]
      nlinarith
  have hnp := hframe 1 (Or.inl rfl)
  have hnm := hframe (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hnp hnm
  simp only [qParam]
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · exact hpd.trans (le_mul_of_one_le_left hδ (by linarith))
  · rw [dist_eq_norm]; simpa only [pairNMinus] using hnm
  · rw [dist_eq_norm]; simpa only [pairNPlus] using hnp
  · exact hud.trans (le_mul_of_one_le_left hδ (by linarith))

/-! ### The closest-approach section determines the parameters (`s = 0`) -/

/-- `((r₀ A, v₀ B), τ) ↦ (p, b, A, B, u₀)` at `s = 0`: `p = √(-2κ log r₀)`, `b = v₀/√κ`,
`u₀ = -τ√κ/r₀`. -/
@[expose] def secParam0 {d : ℕ} (κ : ℝ) (c : Phase d × ℝ) : PairParam d :=
  (Real.sqrt (-(2 * κ * Real.log ‖c.1.1‖)), ‖c.1.2‖ / Real.sqrt κ,
    ‖c.1.1‖⁻¹ • c.1.1, ‖c.1.2‖⁻¹ • c.1.2, -(c.2 * Real.sqrt κ / ‖c.1.1‖))

theorem secParam0_eq (hlam : 0 < lam) (hN : 0 < N) (hk : IsPairParamDomain 0 k)
    (hw : IsPairOrbit 0 lam N k w) :
    secParam0 (pairKappa 0 lam N)
      (w (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) 0, pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) = k := by
  obtain ⟨hp, -, he0, hA, hB, -⟩ := hk
  have hb := he0 rfl
  have hkap := pairKappa_pos (s := 0) hlam hN
  have hsk := Real.sqrt_pos.2 hkap
  have hkap' := hkap.ne'
  have hsk' := hsk.ne'
  have hr : 0 < pairR0 0 lam N k.1 k.2.1 := by
    simp only [pairR0, ↓reduceIte]; exact Real.exp_pos _
  have hr' := hr.ne'
  have hv0 : 0 < pairV0 0 lam N k.1 k.2.1 := by
    simp only [pairV0, ↓reduceIte]; positivity
  have hnA : ‖pairR0 0 lam N k.1 k.2.1 • k.2.2.1‖ = pairR0 0 lam N k.1 k.2.1 := by
    rw [norm_smul, hA, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hnB : ‖pairV0 0 lam N k.1 k.2.1 • k.2.2.2.1‖ = pairV0 0 lam N k.1 k.2.1 := by
    rw [norm_smul, hB, mul_one, Real.norm_eq_abs, abs_of_pos hv0]
  rw [(pair_tau_eq hw).1]
  simp only [secParam0, hnA, hnB]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · show Real.sqrt (-(2 * pairKappa 0 lam N * Real.log (pairR0 0 lam N k.1 k.2.1))) = k.1
    have e : -(2 * pairKappa 0 lam N * Real.log (pairR0 0 lam N k.1 k.2.1)) = k.1 ^ 2 := by
      simp only [pairR0, ↓reduceIte, Real.log_exp]
      field_simp
    rw [e]
    exact Real.sqrt_sq hp.le
  · show pairV0 0 lam N k.1 k.2.1 / Real.sqrt (pairKappa 0 lam N) = k.2.1
    simp only [pairV0, ↓reduceIte]
    field_simp
  · show (pairR0 0 lam N k.1 k.2.1)⁻¹ • pairR0 0 lam N k.1 k.2.1 • k.2.2.1 = k.2.2.1
    rw [smul_smul, inv_mul_cancel₀ hr', one_smul]
  · show (pairV0 0 lam N k.1 k.2.1)⁻¹ • pairV0 0 lam N k.1 k.2.1 • k.2.2.2.1 = k.2.2.2.1
    rw [smul_smul, inv_mul_cancel₀ hv0.ne', one_smul]
  · show -(pairTau 0 lam N k.1 k.2.1 k.2.2.2.2 * Real.sqrt (pairKappa 0 lam N) /
        pairR0 0 lam N k.1 k.2.1) = k.2.2.2.2
    simp only [pairTau, ↓reduceIte]
    field_simp

theorem contDiffOn_secParam0 {κ : ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ 1 (secParam0 (d := d) κ)
      {c : Phase d × ℝ | c.1.1 ≠ 0 ∧ c.1.2 ≠ 0 ∧ ‖c.1.1‖ < 1} := by
  intro c hc
  refine ContDiffAt.contDiffWithinAt ?_
  have h11 : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => c.1.1) c := by fun_prop
  have h12 : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => c.1.2) c := by fun_prop
  have h2 : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => c.2) c := by fun_prop
  have hr0 : 0 < ‖c.1.1‖ := norm_pos_iff.2 hc.1
  have hv0 : 0 < ‖c.1.2‖ := norm_pos_iff.2 hc.2.1
  have hr : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => ‖c.1.1‖) c := h11.norm ℝ hc.1
  have hv : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => ‖c.1.2‖) c := h12.norm ℝ hc.2.1
  have hlog : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => Real.log ‖c.1.1‖) c := hr.log hr0.ne'
  have hneg : Real.log ‖c.1.1‖ < 0 := Real.log_neg hr0 hc.2.2
  have harg : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => -(2 * κ * Real.log ‖c.1.1‖)) c :=
    (contDiffAt_const.mul hlog).neg
  have hpos : -(2 * κ * Real.log ‖c.1.1‖) ≠ 0 := by
    have : 0 < 2 * κ := by positivity
    nlinarith
  have hp : ContDiffAt ℝ 1 (fun c : Phase d × ℝ => Real.sqrt (-(2 * κ * Real.log ‖c.1.1‖))) c :=
    harg.sqrt hpos
  unfold secParam0
  exact hp.prodMk ((hv.div_const _).prodMk (((hr.inv hr0.ne').smul h11).prodMk
    (((hv.inv hv0.ne').smul h12).prodMk ((h2.mul contDiffAt_const).div hr hr0.ne').neg)))

/-- `κ |t - τ| ≤ |σ(t)|` at `s = 0`. -/
theorem sigma_abs0 (hk : IsPairParamDomain 0 k) (hw : IsPairOrbit 0 lam N k w) (t : ℝ) :
    pairKappa 0 lam N * |t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤
      |inner ℝ (w t 0).1 (w t 0).2| := by
  have h0 := sigma_tau hk hw
  rcases le_total (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) t with h | h
  · have := sigma_mono0 hw h
    rw [h0, sub_zero] at this
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact this.trans (le_abs_self _)
  · have := sigma_mono0 hw h
    rw [h0, zero_sub] at this
    rw [abs_of_nonpos (sub_nonpos.2 h), mul_neg, ← mul_neg, neg_sub]
    exact this.trans (neg_le_abs _)

/-! ### G1 headline -/

/-- **G1.** At one fixed coupling, on the compact parameter set `kSet` (`s = 0`, `b ∈ [a,b]`,
`0 < a`), `|q - q'| ≤ L |w 0 0 - w' 0 0|`; `L` depends on `(Kp, Ku, a, b, lam, N)` only. -/
theorem central_inverse_lip0 (hlam : 0 < lam) (hN : 0 < N) {Kp Ku : Set ℝ} (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, ∀ k ∈ kSet d Kp Ku a b, ∀ k' ∈ kSet d Kp Ku a b, ∀ w w' : ℝ → Config d 2,
      IsPairOrbit 0 lam N k w → IsPairOrbit 0 lam N k' w' →
      dist (qParam 0 k) (qParam 0 k') ≤ L * dist (w 0 0) (w' 0 0) := by
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hKp0 hKu
  have hkap := pairKappa_pos (s := 0) hlam hN
  set κ := pairKappa 0 lam N with hκdef
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hkap
  set rmin := Real.exp (-(pmax ^ 2) / (2 * κ))
  set rmax := Real.exp (-(pmin ^ 2) / (2 * κ))
  have hrmin : 0 < rmin := Real.exp_pos _
  have hrmax : rmax < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos
    (neg_neg_of_pos (pow_pos hpmin 2)) (by positivity))
  set T := U / Real.sqrt κ
  set V := Real.sqrt κ * b + κ / rmin * (4 * T)
  set R := 1 + V * (4 * T) + V
  set Cs : Set (Phase d) := {Y | rmin ≤ ‖Y.1‖ ∧ ‖Y‖ ≤ R}
  obtain ⟨L, hL⟩ := relField_lipschitz (d := d) κ 0 hrmin R
  have hCr : ∀ Y ∈ Cs, (Y.1, -Y.2) ∈ Cs := fun Y hY => by
    refine ⟨hY.1, ?_⟩
    have : ‖((Y.1, -Y.2) : Phase d)‖ = ‖Y‖ := by simp [Prod.norm_def, norm_neg]
    rw [this]; exact hY.2
  set G := Real.exp (L * (3 * T))
  set M := V + κ / rmin
  -- per-orbit facts on the box (as in `central_fwd_lip0`, plus `r₀ ≤ rmax` and `v₀ ≥ √κ a`)
  have hfacts : ∀ k ∈ kSet d Kp Ku a b, ∀ w : ℝ → Config d 2, IsPairOrbit 0 lam N k w →
      |pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ T ∧ rmin ≤ pairR0 0 lam N k.1 k.2.1 ∧
      pairR0 0 lam N k.1 k.2.1 ≤ rmax ∧ Real.sqrt κ * a ≤ pairV0 0 lam N k.1 k.2.1 ∧
      pairV0 0 lam N k.1 k.2.1 ≤ Real.sqrt κ * b ∧
      (∀ t, |t| ≤ 3 * T → ‖(w t 0).2‖ ≤ V) ∧ (∀ t, |t| ≤ 3 * T → w t 0 ∈ Cs) ∧
      (∀ t ∈ Icc (-(3 * T)) (3 * T), ‖relField κ 0 (w t 0)‖ ≤ M) := by
    intro k hkK w hw
    have hk := domain0 hKp0 ha hkK
    obtain ⟨hp, he, -, -, hu, -⟩ := mem_kSet.1 hkK
    have hpI := hKpI hp
    have hU := hKuU _ hu
    have hp0 : 0 < k.1 := hKp0 hp
    have hr0 : 0 < pairR0 0 lam N k.1 k.2.1 :=
      pairR0_pos (s := 0) hlam hN (e := k.2.1) hp0 (fun h => (lt_irrefl _ h).elim) le_rfl
    have hr1 : pairR0 0 lam N k.1 k.2.1 ≤ 1 := by
      simp only [pairR0, ↓reduceIte]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hrm : rmin ≤ pairR0 0 lam N k.1 k.2.1 := by
      simp only [pairR0, ↓reduceIte, rmin]
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
      nlinarith [hpI.2]
    have hrM : pairR0 0 lam N k.1 k.2.1 ≤ rmax := by
      simp only [pairR0, ↓reduceIte, rmax]
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
      nlinarith [hpI.1]
    have hτ : |pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ T := by
      simp only [pairTau, ↓reduceIte, abs_neg, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos hr0]
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hr1).trans hU)
        hsk.le
    have hT : 0 ≤ T := (abs_nonneg _).trans hτ
    have hva : Real.sqrt κ * a ≤ pairV0 0 lam N k.1 k.2.1 := by
      simp only [pairV0, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left he.1 hsk.le
    have hv0 : pairV0 0 lam N k.1 k.2.1 ≤ Real.sqrt κ * b := by
      simp only [pairV0, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left he.2 hsk.le
    have hκr : κ / pairR0 0 lam N k.1 k.2.1 ≤ κ / rmin :=
      div_le_div_of_nonneg_left hkap.le hrmin hrm
    have hvel : ∀ t, |t| ≤ 3 * T → ‖(w t 0).2‖ ≤ V := fun t ht => by
      have h1 := norm_v_le0 hlam hN hk hw t
      have h2 : |t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ 4 * T := by
        linarith [abs_sub t (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)]
      calc ‖(w t 0).2‖ ≤ _ := h1
        _ ≤ Real.sqrt κ * b + κ / rmin * (4 * T) :=
            add_le_add hv0 (mul_le_mul hκr h2 (abs_nonneg _) (by positivity))
    have hV : 0 ≤ V := (norm_nonneg _).trans (hvel 0 (by simp; positivity))
    refine ⟨hτ, hrm, hrM, hva, hv0, hvel, fun t ht => ⟨hrm.trans (norm_y_ge0 hlam hN hk hw t),
      norm_prod_le_iff.2 ⟨?_, ?_⟩⟩, fun t ht => ?_⟩
    · set τ := pairTau 0 lam N k.1 k.2.1 k.2.2.2.2
      have hτS : τ ∈ Icc (-(3 * T)) (3 * T) := by
        constructor <;> linarith [abs_le.1 hτ]
      have htS : t ∈ Icc (-(3 * T)) (3 * T) := abs_le.1 ht
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (w t 0).1)
        (s := Icc (-(3 * T)) (3 * T))
        (fun x _ => (pair_hasDerivAt hw.1 0 1 (by decide) x).1.hasDerivWithinAt)
        (fun x hx => hvel x (abs_le.2 hx)) (convex_Icc _ _) hτS htS
      have hyτ : ‖(w τ 0).1‖ = pairR0 0 lam N k.1 k.2.1 := by
        rw [(pair_tau_eq hw).1, norm_smul, hk.2.2.2.1, mul_one, Real.norm_eq_abs,
          abs_of_pos hr0]
      have h2 : ‖t - τ‖ ≤ 4 * T := by
        rw [Real.norm_eq_abs]; linarith [abs_sub t τ]
      calc ‖(w t 0).1‖ ≤ ‖(w τ 0).1‖ + ‖(w t 0).1 - (w τ 0).1‖ := norm_le_insert' _ _
        _ ≤ 1 + V * (4 * T) := by
            rw [hyτ]; nlinarith [mul_le_mul_of_nonneg_left h2 hV]
        _ ≤ R := le_add_of_nonneg_right hV
    · have := hvel t ht
      have : 0 ≤ 1 + V * (4 * T) := by positivity
      linarith
    · refine norm_prod_le_iff.2 ⟨(hvel t (abs_le.2 ht)).trans (le_add_of_nonneg_right
        (div_nonneg hkap.le hrmin.le)), ?_⟩
      exact (norm_force_le0 hlam hN hk hw t).trans (hκr.trans (le_add_of_nonneg_left hV))
  -- the compact section set and the Lipschitz constant of `secParam0` there
  set D : Set (Phase d × ℝ) := {c | rmin ≤ ‖c.1.1‖ ∧ ‖c.1.1‖ ≤ rmax ∧
    Real.sqrt κ * a ≤ ‖c.1.2‖ ∧ ‖c.1.2‖ ≤ Real.sqrt κ * b ∧ |c.2| ≤ T}
  have hDc : IsCompact D := by
    refine isCompact_of_isClosed_isBounded ?_ ?_
    · have f1 : Continuous (fun c : Phase d × ℝ => ‖c.1.1‖) := by fun_prop
      have f2 : Continuous (fun c : Phase d × ℝ => ‖c.1.2‖) := by fun_prop
      have f3 : Continuous (fun c : Phase d × ℝ => |c.2|) := by fun_prop
      exact (isClosed_le continuous_const f1).inter ((isClosed_le f1 continuous_const).inter
        ((isClosed_le continuous_const f2).inter ((isClosed_le f2 continuous_const).inter
        (isClosed_le f3 continuous_const))))
    · refine (isBounded_closedBall (x := (0 : Phase d × ℝ))
        (r := max (max rmax (Real.sqrt κ * b)) T)).subset fun c hc => mem_closedBall_zero_iff.2 ?_
      refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩
      · exact hc.2.1.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact hc.2.2.2.1.trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [Real.norm_eq_abs]; exact hc.2.2.2.2.trans (le_max_right _ _)
  have hDU : D ⊆ {c : Phase d × ℝ | c.1.1 ≠ 0 ∧ c.1.2 ≠ 0 ∧ ‖c.1.1‖ < 1} := fun c hc =>
    ⟨norm_pos_iff.1 (hrmin.trans_le hc.1),
      norm_pos_iff.1 ((mul_pos hsk ha).trans_le hc.2.2.1), hc.2.1.trans_lt hrmax⟩
  have hU : IsOpen {c : Phase d × ℝ | c.1.1 ≠ 0 ∧ c.1.2 ≠ 0 ∧ ‖c.1.1‖ < 1} :=
    (isOpen_ne_fun (f := fun c : Phase d × ℝ => c.1.1) (by fun_prop) continuous_const).inter
      ((isOpen_ne_fun (f := fun c : Phase d × ℝ => c.1.2) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun c : Phase d × ℝ => ‖c.1.1‖) (by fun_prop) continuous_const))
  obtain ⟨LJ, hLJ⟩ := KineticRiesz.Impl.LaneG.Failure.exists_lipschitzOnWith_of_open hU
    (contDiffOn_secParam0 (d := d) hkap) hDc hDU
  set Lq := 2 * (Real.pi / 2 * (1 + 2 * b ^ 2)) + 2
  have hLq : 0 ≤ Lq := by positivity
  set Cτ := (V + R) * G / κ
  refine ⟨Lq * LJ * (M * Cτ + G + Cτ), fun k hkK k' hkK' w w' hw hw' => ?_⟩
  have hk := domain0 hKp0 ha hkK
  have hk' := domain0 hKp0 ha hkK'
  obtain ⟨hτ, hrm, hrM, hva, hvb, hvel, hC, hspd⟩ := hfacts k hkK w hw
  obtain ⟨hτ', hrm', hrM', hva', hvb', -, hC', -⟩ := hfacts k' hkK' w' hw'
  set τ := pairTau 0 lam N k.1 k.2.1 k.2.2.2.2
  set τ' := pairTau 0 lam N k'.1 k'.2.1 k'.2.2.2.2
  set δ := dist (w 0 0) (w' 0 0)
  have hδ : 0 ≤ δ := dist_nonneg
  have hT : 0 ≤ T := (abs_nonneg _).trans hτ
  have hG : 0 < G := Real.exp_pos _
  have hgr := gronwall_two hL hCr (hasDerivAt_phase hw) (hasDerivAt_phase hw') (T := 3 * T)
    (fun t ht => hC t (abs_le.2 ht)) (fun t ht => hC' t (abs_le.2 ht))
  have hτ'I : τ' ∈ Icc (-(3 * T)) (3 * T) := by
    constructor <;> linarith [abs_le.1 hτ']
  have hτI : τ ∈ Icc (-(3 * T)) (3 * T) := by
    constructor <;> linarith [abs_le.1 hτ]
  have hVR : 0 ≤ V + R := by
    have h1 := hvel 0 (by simp; positivity)
    have h2 := (hC 0 (by simp; positivity)).2
    linarith [norm_nonneg (w 0 0).2, norm_nonneg (w 0 0)]
  -- hitting-time comparison
  have hσ : κ * |τ' - τ| ≤ (V + R) * (δ * G) := by
    have h1 := sigma_abs0 hk hw τ'
    have h0 := sigma_tau hk' hw'
    have h2 := inner_sub_le (w τ' 0) (w' τ' 0)
    rw [h0, sub_zero] at h2
    have h3 : ‖(w τ' 0).2‖ + ‖(w' τ' 0).1‖ ≤ V + R := by
      have := (hC' τ' (abs_le.2 hτ'I)).2
      have : ‖(w' τ' 0).1‖ ≤ ‖w' τ' 0‖ := norm_fst_le _
      linarith [hvel τ' (abs_le.2 hτ'I)]
    calc κ * |τ' - τ| ≤ |inner ℝ (w τ' 0).1 (w τ' 0).2| := h1
      _ ≤ (‖(w τ' 0).2‖ + ‖(w' τ' 0).1‖) * dist (w τ' 0) (w' τ' 0) := h2
      _ ≤ (V + R) * (δ * G) := mul_le_mul h3 (hgr τ' hτ'I) dist_nonneg hVR
  have hτd : |τ - τ'| ≤ Cτ * δ := by
    rw [abs_sub_comm, div_mul_eq_mul_div, le_div_iff₀ hkap]
    nlinarith
  have hCτ : 0 ≤ Cτ := by positivity
  have hMnn : 0 ≤ M := (norm_nonneg _).trans (hspd 0 ⟨by linarith, by linarith⟩)
  have hM : ‖w τ 0 - w τ' 0‖ ≤ M * ‖τ - τ'‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => w t 0)
      (s := Icc (-(3 * T)) (3 * T)) (fun x _ => (hasDerivAt_phase hw x).hasDerivWithinAt)
      hspd (convex_Icc _ _) hτ'I hτI
  rw [Real.norm_eq_abs] at hM
  have hd : dist (w τ 0) (w' τ' 0) ≤ (M * Cτ + G) * δ := by
    calc dist (w τ 0) (w' τ' 0) ≤ dist (w τ 0) (w τ' 0) + dist (w τ' 0) (w' τ' 0) :=
          dist_triangle _ _ _
      _ ≤ M * |τ - τ'| + δ * G := add_le_add (by rw [dist_eq_norm]; exact hM) (hgr τ' hτ'I)
      _ ≤ M * (Cτ * δ) + δ * G := by gcongr
      _ = (M * Cτ + G) * δ := by ring
  have hcc : dist (w τ 0, τ) (w' τ' 0, τ') ≤ (M * Cτ + G + Cτ) * δ := by
    rw [Prod.dist_eq, Real.dist_eq]
    have e1 := mul_nonneg (mul_nonneg hMnn hCτ) hδ
    have e2 := mul_nonneg hG.le hδ
    have e3 := mul_nonneg hCτ hδ
    refine max_le (hd.trans ?_) (hτd.trans ?_) <;> nlinarith
  have hmem : ∀ (k : PairParam d) (w : ℝ → Config d 2), IsPairParamDomain 0 k →
      IsPairOrbit 0 lam N k w → rmin ≤ pairR0 0 lam N k.1 k.2.1 →
      pairR0 0 lam N k.1 k.2.1 ≤ rmax → Real.sqrt κ * a ≤ pairV0 0 lam N k.1 k.2.1 →
      pairV0 0 lam N k.1 k.2.1 ≤ Real.sqrt κ * b → |pairTau 0 lam N k.1 k.2.1 k.2.2.2.2| ≤ T →
      (w (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) 0, pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) ∈ D := by
    intro k w hk hw h1 h2 h3 h4 h5
    have hr := hrmin.trans_le h1
    have hv := (mul_pos hsk ha).trans_le h3
    rw [(pair_tau_eq hw).1]
    simp only [D, mem_ofPred_eq, norm_smul, hk.2.2.2.1, hk.2.2.2.2.1, mul_one, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos hv]
    exact ⟨h1, h2, h3, h4, h5⟩
  have hc := hmem k w hk hw hrm hrM hva hvb hτ
  have hc' := hmem k' w' hk' hw' hrm' hrM' hva' hvb' hτ'
  obtain ⟨-, he, -, -, -, -⟩ := mem_kSet.1 hkK
  obtain ⟨-, he', -, -, -, -⟩ := mem_kSet.1 hkK'
  have hb0 : k.2.1 ∈ Icc 0 b := ⟨ha.le.trans he.1, he.2⟩
  have hb0' : k'.2.1 ∈ Icc 0 b := ⟨ha.le.trans he'.1, he'.2⟩
  calc dist (qParam 0 k) (qParam 0 k') ≤ Lq * dist k k' :=
        qParam0_lip hb0 hb0' hk.2.2.2.1 hk.2.2.2.2.1
    _ = Lq * dist (secParam0 κ (w τ 0, τ)) (secParam0 κ (w' τ' 0, τ')) := by
        rw [secParam0_eq hlam hN hk hw, secParam0_eq hlam hN hk' hw']
    _ ≤ Lq * (LJ * dist (w τ 0, τ) (w' τ' 0, τ')) :=
        mul_le_mul_of_nonneg_left (hLJ.dist_le_mul _ hc _ hc') hLq
    _ ≤ Lq * (LJ * ((M * Cτ + G + Cτ) * δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcc LJ.2) hLq
    _ = Lq * LJ * (M * Cτ + G + Cτ) * δ := by ring

end KineticRiesz.Impl.LaneD.PairInverse0
