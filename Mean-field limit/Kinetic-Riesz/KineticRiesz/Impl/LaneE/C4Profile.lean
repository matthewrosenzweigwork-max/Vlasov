module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import KineticRiesz.Frozen.LaneF.BumpForm

/-!
# th:main approximation chain, C4.5: the prescribed profiles

Source l.5484-5508. `b(t) = t · smoothTransition (t - 1)` is smooth, zero up to one, positive above one and the
identity from two onwards. `φ_m(u) = u · e^{-1/b(mu)}` (zero where `b(mu) = 0`). For `C > sup G`,
`h = b(mG) / (1 + b(mG) log(C/G))` extends smoothly by zero and `C e^{-1/h} = φ_m(G)` on `{h > 0} = {mG > 1}`.
`bumpForm_of_profile` gives `BumpForm` for the normalized `φ_m ∘ G`, when `{mG > 1}` is nonempty and its closure
avoids the zero sets of the angular momenta.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneF

/-- The scalar profile `b`. -/
noncomputable def bfun (t : ℝ) : ℝ := t * Real.smoothTransition (t - 1)

theorem contDiff_bfun : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bfun :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem bfun_eq_zero {t : ℝ} (ht : t ≤ 1) : bfun t = 0 := by
  simp [bfun, Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]

theorem bfun_pos {t : ℝ} (ht : 1 < t) : 0 < bfun t :=
  mul_pos (by linarith) (Real.smoothTransition.pos_of_pos (by linarith))

theorem bfun_eq_self {t : ℝ} (ht : 2 ≤ t) : bfun t = t := by
  simp [bfun, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1)]

theorem bfun_nonneg (t : ℝ) : 0 ≤ bfun t := by
  rcases le_or_gt t 1 with h | h
  · rw [bfun_eq_zero h]
  · exact (bfun_pos h).le

theorem bfun_pos_iff {t : ℝ} : 0 < bfun t ↔ 1 < t := by
  refine ⟨fun h => ?_, bfun_pos⟩
  by_contra h'
  rw [bfun_eq_zero (not_lt.1 h')] at h
  exact lt_irrefl _ h

/-- `φ_m(u) = u · e^{-1/b(mu)}`. -/
noncomputable def phi (m u : ℝ) : ℝ := u * expNegInvGlue (bfun (m * u))

theorem contDiff_phi (m : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phi m) :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp (contDiff_bfun.comp (contDiff_const.mul contDiff_id)))

theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]; norm_num
  · rw [expNegInvGlue, ite_eq_right (not_le.2 h), Real.exp_le_one_iff, neg_nonpos]
    exact (inv_pos.2 h).le

theorem phi_nonneg (m : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phi m u :=
  mul_nonneg hu (expNegInvGlue.nonneg _)

theorem phi_le (m : ℝ) {u : ℝ} (hu : 0 ≤ u) : phi m u ≤ u :=
  mul_le_of_le_one_right hu (expNegInvGlue_le_one _)

theorem phi_zero (m : ℝ) : phi m 0 = 0 := by simp [phi]

theorem phi_eq_zero {m u : ℝ} (h : m * u ≤ 1) : phi m u = 0 := by
  simp [phi, bfun_eq_zero h, expNegInvGlue.zero]

theorem phi_pos {m u : ℝ} (hm : 0 < m) (h : 1 < m * u) : 0 < phi m u := by
  have hu : 0 < u := by
    by_contra h'
    have : m * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 h')
    linarith
  exact mul_pos hu (expNegInvGlue.pos_of_pos (bfun_pos h))

/-- The profile function `h` (zero off `{G > 0}`). -/
noncomputable def hfun {X : Type*} (m C : ℝ) (G : X → ℝ) (z : X) : ℝ :=
  if 0 < G z then bfun (m * G z) / (1 + bfun (m * G z) * Real.log (C / G z)) else 0

theorem hfun_eq_zero {X : Type*} {m C : ℝ} {G : X → ℝ} {z : X} (h : m * G z ≤ 1) :
    hfun m C G z = 0 := by
  unfold hfun
  split_ifs
  · rw [bfun_eq_zero h, zero_div]
  · rfl

theorem log_pos_of_lt {C g : ℝ} (hg : 0 < g) (hC : g < C) : 0 < Real.log (C / g) :=
  Real.log_pos ((one_lt_div hg).2 hC)

theorem hfun_pos_iff {X : Type*} {m C : ℝ} {G : X → ℝ} {z : X} (hm : 0 < m) (hC : G z < C) :
    0 < hfun m C G z ↔ 1 < m * G z := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h'
    rw [hfun_eq_zero (not_lt.1 h')] at h
    exact lt_irrefl _ h
  · have hG : 0 < G z := by
      by_contra h'
      have : m * G z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 h')
      linarith
    unfold hfun
    rw [ite_eq_left hG]
    have hb := bfun_pos h
    have hl := log_pos_of_lt hG hC
    positivity

/-- `C e^{-1/h} = φ_m(G)` on `{h > 0}`, and `φ_m(G) = 0` elsewhere. -/
theorem phi_eq_ite {X : Type*} {m C : ℝ} {G : X → ℝ} {z : X} (hm : 0 < m) (hC : G z < C) :
    phi m (G z) = if 0 < hfun m C G z then C * Real.exp (-1 / hfun m C G z) else 0 := by
  split_ifs with hpos
  · have h1 := (hfun_pos_iff hm hC).1 hpos
    have hG : 0 < G z := by
      by_contra h'
      have : m * G z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 h')
      linarith
    have hb := bfun_pos h1
    have hC0 : 0 < C := hG.trans hC
    unfold hfun
    rw [ite_eq_left hG, phi, expNegInvGlue, ite_eq_right (not_le.2 hb)]
    have hkey : -1 / (bfun (m * G z) / (1 + bfun (m * G z) * Real.log (C / G z))) =
        -(bfun (m * G z))⁻¹ + -Real.log (C / G z) := by
      field_simp
      ring
    rw [hkey, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (div_pos hC0 hG)]
    field_simp
  · exact phi_eq_zero (not_lt.1 (fun h => hpos ((hfun_pos_iff hm hC).2 h)))

theorem contDiff_hfun {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m C : ℝ} {G : X → ℝ}
    (hGs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hm : 0 < m) (hC : ∀ z, G z < C) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hfun m C G) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hm2 : 0 < 1 / (2 * m) := by positivity
  rcases lt_or_ge (1 / (2 * m)) (G z) with hz | hz
  · have hev : ∀ᶠ w in 𝓝 z, 1 / (2 * m) < G w :=
      hGs.continuous.continuousAt.eventually (lt_mem_nhds hz)
    have hGz : 0 < G z := hm2.trans hz
    have hCz : 0 < C / G z := div_pos (hGz.trans (hC z)) hGz
    have hb : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => bfun (m * G w)) z :=
      (contDiff_bfun.comp (contDiff_const.mul hGs)).contDiffAt
    have hlog : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => Real.log (C / G w)) z :=
      (contDiffAt_const.div hGs.contDiffAt hGz.ne').log hCz.ne'
    have hden : 1 + bfun (m * G z) * Real.log (C / G z) ≠ 0 := by
      have := mul_nonneg (bfun_nonneg (m * G z)) (log_pos_of_lt hGz (hC z)).le
      linarith
    refine (hb.div (contDiffAt_const.add (hb.mul hlog)) hden).congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    unfold hfun
    rw [ite_eq_left (hm2.trans hw)]
    rfl
  · have hev : ∀ᶠ w in 𝓝 z, G w < 1 / m := by
      have : G z < 1 / m := hz.trans_lt (by
        rw [div_lt_div_iff₀ (by positivity) hm]; linarith)
      exact hGs.continuous.continuousAt.eventually (gt_mem_nhds this)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    refine hfun_eq_zero ?_
    have := (lt_div_iff₀' hm).1 hw
    linarith

/-- C4.5: `BumpForm` for the normalized profile `φ_m ∘ G`. -/
theorem bumpForm_of_profile {d q : ℕ} (hq : 2 * q ≤ d) {G : Phase d → ℝ}
    (hGs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ z, 0 ≤ G z) (hGinv : ∀ α z, G (phaseRotation q hq α z) = G z) {m C : ℝ} (hm : 0 < m)
    (hC : ∀ z, G z < C) (hne : ∃ z, 1 < m * G z)
    (hax : closure {z | 1 < m * G z} ⊆ {z | ∀ j, angMom q hq j z ≠ 0}) :
    0 < ∫ z, phi m (G z) ∧ BumpForm q hq (fun z => phi m (G z) / ∫ z, phi m (G z)) := by
  have hcont : Continuous fun z => phi m (G z) := (contDiff_phi m).continuous.comp hGs.continuous
  have hcs : HasCompactSupport fun z => phi m (G z) := hGc.comp_left (phi_zero m)
  obtain ⟨z₀, hz₀⟩ := hne
  have hpos : 0 < ∫ z, phi m (G z) :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (fun z => phi_nonneg m (hG0 z))
      (phi_pos hm hz₀).ne'
  set a := ∫ z, phi m (G z) with ha
  have hset : {z | 0 < hfun m C G z} = {z | 1 < m * G z} := by
    ext z; exact hfun_pos_iff hm (hC z)
  refine ⟨hpos, C / a, hfun m C G, contDiff_hfun hGs hm hC, fun α z => ?_, fun z => ?_,
    ⟨z₀, ?_⟩, ?_, ?_, ?_⟩
  · simp only [hfun, hGinv]
  · show phi m (G z) / a = _
    rw [phi_eq_ite hm (hC z)]
    split_ifs
    · ring
    · simp
  · show 0 < hfun m C G z₀
    exact (hfun_pos_iff hm (hC z₀)).2 hz₀
  · rw [hset]
    refine hGc.of_isClosed_subset isClosed_closure (closure_minimal (fun z hz => ?_) (isClosed_tsupport _))
    refine subset_tsupport _ ?_
    have hz' : 1 < m * G z := hz
    have : 0 < G z := by
      by_contra h'
      have : m * G z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 h')
      linarith
    exact this.ne'
  · rw [hset]; exact hax
  · have hint : Integrable (fun z => phi m (G z) / a) :=
      (hcont.integrable_of_hasCompactSupport hcs).div_const a
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z => div_nonneg (phi_nonneg m (hG0 z)) hpos.le), integral_div, ← ha,
      div_self hpos.ne', ENNReal.ofReal_one]

end KineticRiesz.Impl.LaneE.C4
