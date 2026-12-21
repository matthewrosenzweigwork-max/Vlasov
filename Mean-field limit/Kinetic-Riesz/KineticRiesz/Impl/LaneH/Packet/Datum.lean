module

public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.LaneH.SwapFirstTwo
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Lane H checked helper: lem:packet P23 (the two-blob datum)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P23 (source l.7593-7604: "Let ε be a fair sign and take
X(0) = ε(e₁+e₂)+ξ, V(0) = ε(e₁-e₂)+ζ, with independent smooth radial noises supported in balls of radius r, independent
of the sign").
* `bump r`, `noise r`: the radial profile `x ↦ smoothTransition (1 - ‖x‖²/r²)` and its normalisation (smooth, nonneg,
  support in `closedBall 0 r`, integral one, invariant under linear isometries).
* `swapIso hd`: `S` as a linear isometry, `swapIso_apply_eq` (= frozen `swapFirstTwo`).
* `datum hd r`: density of `(X(0), V(0))`; `datum_contDiff`, `datum_hasCompactSupport`, `datum_isProbDensity`;
  invariances `datum_neg` (`(x,v) ↦ (-x,-v)`) and `datum_swap` (`(x,v) ↦ (Sx,-Sv)`).
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Metric KineticRiesz

variable {d : ℕ}

/-- Radial smooth bump of radius `r`. -/
@[expose] noncomputable def bump (r : ℝ) (x : Pos d) : ℝ := Real.smoothTransition (1 - ‖x‖ ^ 2 / r ^ 2)

theorem bump_nonneg (r : ℝ) (x : Pos d) : 0 ≤ bump r x := Real.smoothTransition.nonneg _

theorem contDiff_bump (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump (d := d) r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem bump_eq_zero {r : ℝ} (hr : 0 < r) {x : Pos d} (hx : r < ‖x‖) : bump r x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : r ^ 2 < ‖x‖ ^ 2 := by gcongr
  have h2 : 1 < ‖x‖ ^ 2 / r ^ 2 := by rw [one_lt_div (by positivity)]; exact h1
  linarith

theorem bump_zero {r : ℝ} : bump (d := d) r 0 = 1 := by
  simp [bump, Real.smoothTransition.one]

theorem bump_isometry (O : Pos d ≃ₗᵢ[ℝ] Pos d) (r : ℝ) (x : Pos d) : bump r (O x) = bump r x := by
  simp only [bump, LinearIsometryEquiv.norm_map]

theorem hasCompactSupport_bump {r : ℝ} (hr : 0 < r) : HasCompactSupport (bump (d := d) r) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) r) (fun x hx => bump_eq_zero hr (by
    simpa [mem_closedBall, dist_zero_right] using hx))

theorem integral_bump_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ x, bump (d := d) r x :=
  (contDiff_bump r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hasCompactSupport_bump hr)
    (bump_nonneg r) (x := 0) (by rw [bump_zero]; norm_num)

/-- The normalised noise density. -/
@[expose] noncomputable def noise (r : ℝ) (x : Pos d) : ℝ := bump r x / ∫ y, bump (d := d) r y

theorem noise_nonneg {r : ℝ} (hr : 0 < r) (x : Pos d) : 0 ≤ noise r x :=
  div_nonneg (bump_nonneg r x) (integral_bump_pos hr).le

theorem contDiff_noise (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (noise (d := d) r) :=
  (contDiff_bump r).div_const _

theorem noise_eq_zero {r : ℝ} (hr : 0 < r) {x : Pos d} (hx : r < ‖x‖) : noise r x = 0 := by
  simp [noise, bump_eq_zero hr hx]

theorem noise_isometry (O : Pos d ≃ₗᵢ[ℝ] Pos d) (r : ℝ) (x : Pos d) : noise r (O x) = noise r x := by
  simp only [noise, bump_isometry]

theorem noise_neg (r : ℝ) (x : Pos d) : noise r (-x) = noise r x :=
  noise_isometry (LinearIsometryEquiv.neg ℝ) r x

theorem hasCompactSupport_noise {r : ℝ} (hr : 0 < r) : HasCompactSupport (noise (d := d) r) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) r) (fun x hx => noise_eq_zero hr (by
    simpa [mem_closedBall, dist_zero_right] using hx))

theorem integrable_noise {r : ℝ} (hr : 0 < r) : Integrable (noise (d := d) r) :=
  (contDiff_noise r).continuous.integrable_of_hasCompactSupport (hasCompactSupport_noise hr)

theorem integral_noise {r : ℝ} (hr : 0 < r) : ∫ x, noise (d := d) r x = 1 := by
  simp only [noise]
  rw [integral_div]
  exact div_self (integral_bump_pos hr).ne'

/-- `S` interchanging the first two coordinates, as a linear isometry. -/
@[expose] noncomputable def swapIso (hd : 2 ≤ d) : Pos d ≃ₗᵢ[ℝ] Pos d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩)

theorem swapIso_apply (hd : 2 ≤ d) (v : Pos d) (j : Fin d) :
    swapIso hd v j = v (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩ j) := by
  simp [swapIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_swap]

theorem swapIso_apply_eq (hd : 2 ≤ d) (v : Pos d) : swapIso hd v = KineticRiesz.LaneH.swapFirstTwo hd v := by
  ext j
  rw [swapIso_apply]
  rfl

/-- `e₁ + e₂`. -/
@[expose] noncomputable def pVec (hd : 2 ≤ d) : Pos d :=
  EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 + EuclideanSpace.single (⟨1, by omega⟩ : Fin d) 1

/-- `e₁ - e₂`. -/
@[expose] noncomputable def qVec (hd : 2 ≤ d) : Pos d :=
  EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 - EuclideanSpace.single (⟨1, by omega⟩ : Fin d) 1

theorem swapIso_pVec (hd : 2 ≤ d) : swapIso hd (pVec hd) = pVec hd := by
  ext j
  rw [swapIso_apply]
  simp only [pVec, PiLp.add_apply, PiLp.single_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem swapIso_qVec (hd : 2 ≤ d) : swapIso hd (qVec hd) = -qVec hd := by
  ext j
  rw [swapIso_apply]
  simp only [qVec, PiLp.sub_apply, PiLp.neg_apply, PiLp.single_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- The two-blob datum: density of `(ε(e₁+e₂)+ξ, ε(e₁-e₂)+ζ)` with a fair sign `ε`. -/
@[expose] noncomputable def datum (hd : 2 ≤ d) (r : ℝ) (z : Phase d) : ℝ :=
  (noise r (z.1 - pVec hd) * noise r (z.2 - qVec hd) + noise r (z.1 + pVec hd) * noise r (z.2 + qVec hd)) / 2

theorem datum_contDiff (hd : 2 ≤ d) (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (datum hd r) := by
  have hn := contDiff_noise (d := d) r
  unfold datum
  refine ContDiff.div_const (ContDiff.add (ContDiff.mul ?_ ?_) (ContDiff.mul ?_ ?_)) _
  · exact hn.comp (contDiff_fst.sub contDiff_const)
  · exact hn.comp (contDiff_snd.sub contDiff_const)
  · exact hn.comp (contDiff_fst.add contDiff_const)
  · exact hn.comp (contDiff_snd.add contDiff_const)

theorem datum_hasCompactSupport (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : HasCompactSupport (datum hd r) := by
  refine HasCompactSupport.intro
    (((isCompact_closedBall (pVec hd) r).prod (isCompact_closedBall (qVec hd) r)).union
      ((isCompact_closedBall (-pVec hd) r).prod (isCompact_closedBall (-qVec hd) r))) (fun z hz => ?_)
  simp only [mem_union, mem_prod, mem_closedBall, dist_eq_norm, not_or, not_and_or, not_le] at hz
  obtain ⟨h1, h2⟩ := hz
  have t1 : noise r (z.1 - pVec hd) * noise r (z.2 - qVec hd) = 0 := by
    rcases h1 with h | h
    · rw [noise_eq_zero hr h, zero_mul]
    · rw [noise_eq_zero hr h, mul_zero]
  have t2 : noise r (z.1 + pVec hd) * noise r (z.2 + qVec hd) = 0 := by
    rcases h2 with h | h
    · rw [sub_neg_eq_add] at h; rw [noise_eq_zero hr h, zero_mul]
    · rw [sub_neg_eq_add] at h; rw [noise_eq_zero hr h, mul_zero]
  simp [datum, t1, t2]

theorem datum_isProbDensity (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : IsProbDensity (datum hd r) := by
  have hi := integrable_noise (d := d) hr
  have i1 : Integrable (fun z : Phase d => noise r (z.1 - pVec hd) * noise r (z.2 - qVec hd)) :=
    (hi.comp_sub_right (pVec hd)).mul_prod (hi.comp_sub_right (qVec hd))
  have i2 : Integrable (fun z : Phase d => noise r (z.1 + pVec hd) * noise r (z.2 + qVec hd)) :=
    (hi.comp_add_right (pVec hd)).mul_prod (hi.comp_add_right (qVec hd))
  refine ⟨fun z => ?_, (i1.add i2).div_const _, ?_⟩
  · unfold datum
    have h := noise_nonneg (d := d) hr
    exact div_nonneg (add_nonneg (mul_nonneg (h _) (h _)) (mul_nonneg (h _) (h _))) two_pos.le
  · unfold datum
    rw [integral_div, integral_add i1 i2]
    have e1 : ∫ z : Phase d, noise r (z.1 - pVec hd) * noise r (z.2 - qVec hd) = 1 := by
      rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl, integral_prod_mul
        (fun x => noise r (x - pVec hd)) (fun v => noise r (v - qVec hd)),
        integral_sub_right_eq_self (noise r) (pVec hd), integral_sub_right_eq_self (noise r) (qVec hd),
        integral_noise hr, one_mul]
    have e2 : ∫ z : Phase d, noise r (z.1 + pVec hd) * noise r (z.2 + qVec hd) = 1 := by
      rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl, integral_prod_mul
        (fun x => noise r (x + pVec hd)) (fun v => noise r (v + qVec hd)),
        integral_add_right_eq_self (noise r) (pVec hd), integral_add_right_eq_self (noise r) (qVec hd),
        integral_noise hr, one_mul]
    rw [e1, e2]
    norm_num

/-- Invariance under `(x, v) ↦ (-x, -v)`. -/
theorem datum_neg (hd : 2 ≤ d) (r : ℝ) (z : Phase d) : datum hd r (-z.1, -z.2) = datum hd r z := by
  unfold datum
  have a1 : -z.1 - pVec hd = -(z.1 + pVec hd) := by abel
  have a2 : -z.2 - qVec hd = -(z.2 + qVec hd) := by abel
  have a3 : -z.1 + pVec hd = -(z.1 - pVec hd) := by abel
  have a4 : -z.2 + qVec hd = -(z.2 - qVec hd) := by abel
  simp only [a1, a2, a3, a4, noise_neg]
  ring

/-- Invariance under `(x, v) ↦ (Sx, -Sv)`. -/
theorem datum_swap (hd : 2 ≤ d) (r : ℝ) (z : Phase d) :
    datum hd r (swapIso hd z.1, -swapIso hd z.2) = datum hd r z := by
  unfold datum
  set S := swapIso hd
  have hp := swapIso_pVec hd
  have hq := swapIso_qVec hd
  have a1 : S z.1 - pVec hd = S (z.1 - pVec hd) := by rw [map_sub, hp]
  have a2 : -S z.2 - qVec hd = -S (z.2 - qVec hd) := by rw [map_sub, hq]; abel
  have a3 : S z.1 + pVec hd = S (z.1 + pVec hd) := by rw [map_add, hp]
  have a4 : -S z.2 + qVec hd = -S (z.2 + qVec hd) := by rw [map_add, hq]; abel
  rw [a1, a2, a3, a4, noise_neg, noise_neg, noise_isometry, noise_isometry, noise_isometry, noise_isometry]

end KineticRiesz.Impl.LaneH.Packet
