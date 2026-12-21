module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Impl.LaneH.MollKernel
public import KineticRiesz.Impl.LaneD.LocalLimitApprox
public import KineticRiesz.Impl.LaneD.LocalLimitCore

/-!
# lem:local, node L5 (owner D): the ε → 0 limit, local existence (lane F)

Source: proof of lem:local, l.9612-9618 (the regularized problem) and l.9776-9804 (the limit).

`lemLocal_exist` is the L5 export, with the statement of Workers/F/shared/L5_interface.lean.txt v2
(sha256 fab1439d…, accepted by D). The premise `hL4` is D's L4 export, verbatim.

Proof. For data `g` (`C^∞`, integrable, with a first moment) and a set of couplings, `exists_approx`
builds the regularized solutions with mollifiers `mollSeq d n` for each `(n, κ)`. One application of
`hL4` to the family over `ℕ × {κ}` bounds all of them uniformly. `limit_core` then passes to the
limit for each `κ` separately, keeping the uniform field bounds (`sol_of_L4`). (R1) and (R2) apply
this to `f₀`. (hLoc) applies it to compactly supported signed data, with `K := |κ|` in (R3).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.Impl.LaneH.MollKernel
open scoped ENNReal NNReal SchwartzMap

/-- Integrability of `C^∞` compactly supported data and of its first moment. -/
theorem data_props_cpt {d : ℕ} {g : Phase d → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hc : HasCompactSupport g) :
    Integrable g ∧ Integrable (fun z => g z * ‖z‖) :=
  ⟨hg.continuous.integrable_of_hasCompactSupport hc,
    (hg.continuous.mul continuous_norm).integrable_of_hasCompactSupport hc.mul_right⟩

/-- Smoothness and the first moment of the data, from the frozen regularity premise. -/
theorem data_props {d : ℕ} {f₀ : Phase d → ℝ}
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ Integrable (fun z => f₀ z * ‖z‖) := by
  rcases hreg with ⟨hg, hc⟩ | ⟨φ, rfl⟩
  · exact ⟨hg, (data_props_cpt hg hc).2⟩
  · have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure volume volume
    refine ⟨φ.smooth ⊤, (φ.integrable_pow_mul volume 1).mono
      (φ.continuous.mul continuous_norm).aestronglyMeasurable (ae_of_all _ fun z => ?_)⟩
    simp [norm_mul, mul_comm]

/-- Solutions for every coupling of a class, with field bounds uniform over the class, from one
application of an L4 bound to the family over `ℕ × {κ // P κ}`. -/
theorem sol_of_L4 {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {g : Phase d → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgi : Integrable g)
    (hgm : Integrable (fun z => g z * ‖z‖)) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (P : ℝ → Prop)
    (hL : ∀ {ι : Type} (χ : ι → Pos d → ℝ) (κe : ι → ℝ),
      (∀ e, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ e)) → (∀ e, HasCompactSupport (χ e)) →
      (∀ e x, 0 ≤ χ e x) → (∀ e, ∫ x, χ e x = 1) → (∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1) →
      (∀ e, P (κe e)) →
      ∀ Φ : ι → ℝ → Phase d → Phase d, (∀ e, Continuous (fun p : ℝ × Phase d => Φ e p.1 p.2)) →
      (∀ e t z, Φ e t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ e u z).2, κe e • ∫ z', g z' • mollKernel s (χ e) ((Φ e u z).1 - (Φ e u z').1))) →
      ∀ fe : ι → ℝ → Phase d → ℝ, (∀ e t z, fe e t (Φ e t z) = g z) →
        (∀ e t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe e t)) ∧
        (∀ k L : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc a b, ∀ z,
          ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe e t) z‖ ≤ C) ∧
        (∀ j : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc a b, ∀ x,
          ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ e) (fe e t))) x‖ ≤ C)) :
    ∃ Cs : ℕ → ℝ, ∀ κ : ℝ, P κ → ∃ f, IsSmoothRieszSol s κ g a b f ∧
      ∀ (j : ℕ), ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ Cs j := by
  choose Φ fe hΦc hΦeq hfe hfs hpde using
    fun e : ℕ × {κ : ℝ // P κ} => exists_approx hs hg hgi hgm (e.2 : ℝ) e.1
  obtain ⟨-, hdec, hF⟩ := hL (fun e : ℕ × {κ : ℝ // P κ} => mollSeq d e.1) (fun e => (e.2 : ℝ))
    (fun e => mollSeq_contDiff e.1) (fun e => mollSeq_hasCompactSupport e.1)
    (fun e => mollSeq_nonneg e.1) (fun e => mollSeq_integral e.1)
    (fun e => mollSeq_tsupport_one e.1) (fun e => e.2.2) Φ hΦc hΦeq fe hfe
  choose Cs hCs using hF
  refine ⟨Cs, fun κ hκ => ?_⟩
  have h0 : ∀ n, fe (n, ⟨κ, hκ⟩) 0 = g := fun n => funext fun z => by
    have := hfe (n, ⟨κ, hκ⟩) 0 z
    rwa [hΦeq (n, ⟨κ, hκ⟩) 0 z, intervalIntegral.integral_same, add_zero] at this
  obtain ⟨f, hf, hbd⟩ := limit_core hs (χ := fun n => mollSeq d n) ha hb
    (fun n => mollSeq_contDiff n) (fun n => mollSeq_hasCompactSupport n)
    (fun n => mollSeq_nonneg n) (fun n => mollSeq_integral n)
    (tendsto_one_div_add_atTop_nhds_zero_nat) (fun n => (mollSeq_tsupport n).subset) h0
    (fun n => hfs (n, ⟨κ, hκ⟩)) (fun n => hpde (n, ⟨κ, hκ⟩))
    (fun k L => by
      obtain ⟨C, hC⟩ := hdec k L
      exact ⟨C, fun n => hC (n, ⟨κ, hκ⟩)⟩)
    (fun j => ⟨Cs j, fun n => hCs j (n, ⟨κ, hκ⟩)⟩)
  exact ⟨f, hf, fun j => hbd j (Cs j) fun n => hCs j (n, ⟨κ, hκ⟩)⟩

/-- L5: local existence (clause (1) existence, clause (3a) with uniform field bounds, L7's `hLoc`) from D's L4 export. -/
theorem lemLocal_exist {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀)
    (hL4 :
  -- (R1) any coupling bound, short symmetric window
  (∀ K : ℝ, ∃ τ : ℝ, 0 < τ ∧
    ∀ {ι : Type} (χ : ι → Pos d → ℝ) (κe : ι → ℝ),
      (∀ e, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ e)) → (∀ e, HasCompactSupport (χ e)) →
      (∀ e x, 0 ≤ χ e x) → (∀ e, ∫ x, χ e x = 1) → (∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1) →
      (∀ e, |κe e| ≤ K) →
      ∀ Φ : ι → ℝ → Phase d → Phase d, (∀ e, Continuous (fun p : ℝ × Phase d => Φ e p.1 p.2)) →
      (∀ e t z, Φ e t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ e u z).2, κe e • ∫ z', f₀ z' • mollKernel s (χ e) ((Φ e u z).1 - (Φ e u z').1))) →
      ∀ fe : ι → ℝ → Phase d → ℝ, (∀ e t z, fe e t (Φ e t z) = f₀ z) →
        (∀ e t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe e t)) ∧
        (∀ k L : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-τ) τ, ∀ z,
          ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe e t) z‖ ≤ C) ∧
        (∀ j : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-τ) τ, ∀ x,
          ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ e) (fe e t))) x‖ ≤ C)) ∧
  -- (R2) any window [a, b] ∋ 0, small coupling
  (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ {ι : Type} (χ : ι → Pos d → ℝ) (κe : ι → ℝ),
      (∀ e, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ e)) → (∀ e, HasCompactSupport (χ e)) →
      (∀ e x, 0 ≤ χ e x) → (∀ e, ∫ x, χ e x = 1) → (∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1) →
      (∀ e, |κe e| < κ₀) →
      ∀ Φ : ι → ℝ → Phase d → Phase d, (∀ e, Continuous (fun p : ℝ × Phase d => Φ e p.1 p.2)) →
      (∀ e t z, Φ e t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ e u z).2, κe e • ∫ z', f₀ z' • mollKernel s (χ e) ((Φ e u z).1 - (Φ e u z').1))) →
      ∀ fe : ι → ℝ → Phase d → ℝ, (∀ e t z, fe e t (Φ e t z) = f₀ z) →
        (∀ e t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe e t)) ∧
        (∀ k L : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc a b, ∀ z,
          ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe e t) z‖ ≤ C) ∧
        (∀ j : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc a b, ∀ x,
          ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ e) (fe e t))) x‖ ≤ C)) ∧
  -- (R3) any coupling bound, uniformly over signed data with support radius R and C⁶ norm ≤ B
  (∀ K R B : ℝ, ∃ τ : ℝ, 0 < τ ∧
    ∀ g : Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → tsupport g ⊆ Metric.closedBall 0 R →
      (∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
    ∀ {ι : Type} (χ : ι → Pos d → ℝ) (κe : ι → ℝ),
      (∀ e, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ e)) → (∀ e, HasCompactSupport (χ e)) →
      (∀ e x, 0 ≤ χ e x) → (∀ e, ∫ x, χ e x = 1) → (∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1) →
      (∀ e, |κe e| ≤ K) →
      ∀ Φ : ι → ℝ → Phase d → Phase d, (∀ e, Continuous (fun p : ℝ × Phase d => Φ e p.1 p.2)) →
      (∀ e t z, Φ e t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ e u z).2, κe e • ∫ z', g z' • mollKernel s (χ e) ((Φ e u z).1 - (Φ e u z').1))) →
      ∀ fe : ι → ℝ → Phase d → ℝ, (∀ e t z, fe e t (Φ e t z) = g z) →
        (∀ e t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe e t)) ∧
        (∀ k L : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-τ) τ, ∀ z,
          ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe e t) z‖ ≤ C) ∧
        (∀ j : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-τ) τ, ∀ x,
          ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ e) (fe e t))) x‖ ≤ C))) :
    (∀ K : ℝ, ∃ τ : ℝ, 0 < τ ∧ ∀ κ : ℝ, |κ| ≤ K → ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f) ∧
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ Cs : ℕ → ℝ, ∀ κ : ℝ, |κ| < κ₀ →
      ∃ f, IsSmoothRieszSol s κ f₀ a b f ∧
        ∀ (j : ℕ), ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ Cs j) ∧
    (∀ κ R B : ℝ, ∃ τ : ℝ, 0 < τ ∧ ∀ g : Phase d → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → tsupport g ⊆ Metric.closedBall 0 R →
      (∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
      ∃ h : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ g (-τ) τ h) := by

  obtain ⟨hR1, hR2, hR3⟩ := hL4
  obtain ⟨hg, hgm⟩ := data_props hreg
  have hgi : Integrable f₀ := hf₀.2.1
  refine ⟨fun K => ?_, fun a b ha hb => ?_, fun κ R B => ?_⟩
  · obtain ⟨τ, hτ, hL⟩ := hR1 K
    obtain ⟨Cs, h⟩ := sol_of_L4 hs hg hgi hgm (a := -τ) (b := τ) (by linarith) hτ.le
      (fun κ => |κ| ≤ K) hL
    refine ⟨τ, hτ, fun κ hκ => ?_⟩
    obtain ⟨f, hf, -⟩ := h κ hκ
    exact ⟨f, hf⟩
  · obtain ⟨κ₀, hκ₀, hL⟩ := hR2 a b ha hb
    obtain ⟨Cs, h⟩ := sol_of_L4 hs hg hgi hgm ha hb (fun κ => |κ| < κ₀) hL
    exact ⟨κ₀, hκ₀, Cs, h⟩
  · obtain ⟨τ, hτ, hL⟩ := hR3 |κ| R B
    refine ⟨τ, hτ, fun g hg hsupp hB => ?_⟩
    have hc : HasCompactSupport g :=
      (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport g) hsupp
    obtain ⟨hgi, hgm⟩ := data_props_cpt hg hc
    obtain ⟨Cs, h⟩ := sol_of_L4 hs hg hgi hgm (a := -τ) (b := τ) (by linarith) hτ.le
      (fun κ' => |κ'| ≤ |κ|) (hL g hg hsupp hB)
    obtain ⟨f, hf, -⟩ := h κ le_rfl
    exact ⟨f, hf⟩

end KineticRiesz.Impl.LaneD.LocalLimit
