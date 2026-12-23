module

public import KineticRiesz.LaneG.GroupOrbit
public import KineticRiesz.LaneG.TailsLog
public import KineticRiesz.LaneG.PerturbPairsLog
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# I1-C2, node C2-1: the normalized logarithmic profile `Y_b` (lane F)

th:failure sub-chain (i), interface I1-C2 (accepted text 0fb902cd), `s = 0`, eq:logorbit
(l.5885-5890): `Y'' = F₀(Y)`, `Y(0) = 1`, `Y'(0) = i b` (planar normalisation of the staged
`PairAngle.IsLogPair 1 1 b`).

* `exists_isLogPair_unit` — a unit log pair exists for every `b > 0` (the staged `s = 0` pair orbit
  `exists_isPairOrbit_of_zero` in `d = 2`, reduced by `orbit_planar_log` and rescaled by
  `Perturb.isLogPair_unit`; provenance G).
* `logPair b` — a fixed choice of such a pair (`(0, 0)` if none, which never happens for `b > 0`).
* `IsLogPair.contDiff` — every log pair is `C³` (`z`) resp. `C²` (`z'`) (bootstrap through the
  smooth field `w ↦ κ |w|⁻² w` on `w ≠ 0`).

Author F; reviewer B. Consumer: C2-2 (the witness `Ψ`), C2-3 (conjunct (b)).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

/-- A unit logarithmic pair exists for every `b > 0`. -/
theorem exists_isLogPair_unit {b : ℝ} (hb : 0 < b) :
    ∃ P : (ℝ → ℂ) × (ℝ → ℂ), PairAngle.IsLogPair 1 1 b P.1 P.2 := by
  have hk : IsPairParamDomain (d := 2) 0
      ((1 : ℝ), b, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, (0 : ℝ)) := by
    refine ⟨one_pos, fun h => absurd h (lt_irrefl 0), fun _ => hb, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [EuclideanSpace.inner_single_left]
  obtain ⟨w, hw⟩ := exists_isPairOrbit_of_zero (lam := 1) (N := 1) one_pos one_pos _ hk
  obtain ⟨z, z', hz, -, -⟩ := orbit_planar_log one_pos one_pos hk hw
  have h := Impl.LaneG.Perturb.isLogPair_unit hz rfl
  exact ⟨(_, _), h⟩

open scoped Classical in
/-- The chosen unit logarithmic pair `(Y_b, Y_b')`. -/
@[expose] def logPair (b : ℝ) : (ℝ → ℂ) × (ℝ → ℂ) :=
  if h : ∃ P : (ℝ → ℂ) × (ℝ → ℂ), PairAngle.IsLogPair 1 1 b P.1 P.2 then h.choose else (0, 0)

theorem isLogPair_logPair {b : ℝ} (hb : 0 < b) :
    PairAngle.IsLogPair 1 1 b (logPair b).1 (logPair b).2 := by
  have h := exists_isLogPair_unit hb
  unfold logPair
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- The `s = 0` relative field `w ↦ κ |w|⁻² w` in the plane. -/
@[expose] def logField (κ : ℝ) (w : ℂ) : ℂ := ((κ * (‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * w

theorem contDiffAt_logField (κ : ℝ) {w : ℂ} (hw : w ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (logField κ) w := by
  have h1 : ContDiffAt ℝ n (fun x : ℂ => ‖x‖ ^ 2) w := (contDiff_norm_sq ℝ).contDiffAt
  have h2 : ContDiffAt ℝ n (fun x : ℂ => κ * (‖x‖ ^ 2)⁻¹) w :=
    contDiffAt_const.mul (h1.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hw)))
  have h3 : ContDiffAt ℝ n (fun x : ℂ => ((κ * (‖x‖ ^ 2)⁻¹ : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w h2
  exact h3.mul contDiffAt_id

namespace IsLogPair

variable {κ r v : ℝ} {z z' : ℝ → ℂ}

theorem deriv_eq (h : PairAngle.IsLogPair κ r v z z') : deriv z = z' :=
  funext fun t => (h.dz t).deriv

theorem deriv_deriv_eq (h : PairAngle.IsLogPair κ r v z z') :
    deriv z' = fun t => logField κ (z t) :=
  funext fun t => (h.ddz t).deriv

/-- Every logarithmic pair is smooth enough: `z ∈ C³`, `z' ∈ C²`. -/
theorem contDiff (h : PairAngle.IsLogPair κ r v z z') : ContDiff ℝ 3 z ∧ ContDiff ℝ 2 z' := by
  have hz'c : Continuous z' := continuous_iff_continuousAt.2 fun t => (h.ddz t).continuousAt
  have hz1 : ContDiff ℝ 1 z :=
    contDiff_one_iff_deriv.2 ⟨fun t => (h.dz t).differentiableAt, by rw [deriv_eq h]; exact hz'c⟩
  have hF1 : ContDiff ℝ 1 (fun t => logField κ (z t)) :=
    contDiff_iff_contDiffAt.2 fun t => (contDiffAt_logField κ (h.ne t)).comp t hz1.contDiffAt
  have hz'2 : ContDiff ℝ 2 z' := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun t => (h.ddz t).differentiableAt, by simp, by rw [deriv_deriv_eq h]; exact hF1⟩
  refine ⟨?_, hz'2⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun t => (h.dz t).differentiableAt, by simp, by rw [deriv_eq h]; exact hz'2⟩

end IsLogPair

end KineticRiesz.Impl.LaneG.I1C2
