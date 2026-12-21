module

public import KineticRiesz.Impl.ManyBalls
public import KineticRiesz.Frozen.LaneG.IsAllowedCenters

/-!
# Sampling side of th:failure for `s = 0` (sec:many l.6162-6180, sec:logpair#choose-l l.6728-6735)

Consumer-facing helpers on B's shared `paramLaw0` (KineticRiesz.Impl.ManyBalls):
* `ae_fourBall_supp`: almost every sample satisfies the separation/four-ball event and the compact
  restriction `‖C i‖ ≤ ρC`, `‖P i‖ ≤ ρP`;
* `choose_l`: the combinatorial step of sec:logpair#choose-l;
* `marginal_at_source`: B's first-`k` bound at the source's `m = 2`, `D = 3`.

* `allowed_of_fourBall`, `ae_allowed`: the bridge to lem:perturb's frozen allowed set
  `IsAllowedCenters` at `s = 0`, `m = 2`, `B = sepB D (2n)` (FREEZE-7).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG.FailureSampling

open MeasureTheory Filter Topology Set ProbabilityTheory
open KineticRiesz.Impl.ManyBalls

/-- Almost every sample of `paramLaw0` satisfies the four-ball event and the compact restriction. -/
theorem ae_fourBall_supp {d : ℕ} (L : ℕ) {cη pη : Pos d → ℝ} {ρC ρP : ℝ}
    (hcη : ∀ x, ρC < ‖x‖ → cη x = 0) (hpη : ∀ x, ρP < ‖x‖ → pη x = 0) (B r ρ₄ c : ℝ) :
    ∀ᵐ ϖ ∂(paramLaw0 L cη pη B r ρ₄ c),
      FourBallEvent B r ρ₄ c ϖ ∧ ∀ i, ‖(ϖ i).1‖ ≤ ρC ∧ ‖(ϖ i).2‖ ≤ ρP := by
  filter_upwards [paramLaw0_ae L cη pη B r ρ₄ c, paramLaw0_ae_supp L hcη hpη B r ρ₄ c] with ϖ h1 h2
  exact ⟨h1, h2⟩

/-- Bridge to lem:perturb's frozen allowed set at `s = 0`, `m = 2`. -/
theorem allowed_of_fourBall {d n : ℕ} {D ρC ρP C₀ R₀ r ρ₄ c : ℝ} {ϖ : Fin n → Pos d × Pos d}
    (h : FourBallEvent (sepB D (2 * n)) r ρ₄ c ϖ) (hb : ∀ i, ‖(ϖ i).1‖ ≤ ρC ∧ ‖(ϖ i).2‖ ≤ ρP) :
    IsAllowedCenters d 0 D ρC ρP C₀ R₀ r ρ₄ c 2 n (fun i => (ϖ i).1) (fun i => (ϖ i).2) :=
  ⟨hb, h.1, fun hs => (lt_irrefl _ hs).elim, fun _ => h.2⟩

/-- Almost every sample of `paramLaw0` at `B = sepB D (2n)` is allowed (`s = 0`, `m = 2`). -/
theorem ae_allowed {d : ℕ} (n : ℕ) {cη pη : Pos d → ℝ} {D ρC ρP C₀ R₀ r ρ₄ c : ℝ}
    (hcη : ∀ x, ρC < ‖x‖ → cη x = 0) (hpη : ∀ x, ρP < ‖x‖ → pη x = 0) :
    ∀ᵐ ϖ ∂(paramLaw0 n cη pη (sepB D (2 * n)) r ρ₄ c),
      IsAllowedCenters d 0 D ρC ρP C₀ R₀ r ρ₄ c 2 n (fun i => (ϖ i).1) (fun i => (ϖ i).2) := by
  filter_upwards [ae_fourBall_supp n hcη hpη (sepB D (2 * n)) r ρ₄ c] with ϖ h
  exact allowed_of_fourBall h.1 h.2

/-- sec:logpair#choose-l (l.6732-6733): if fewer than `c n` groups are observed, each of the four
balls about `±r e₁`, `±r e_d` contains the center of an unobserved group. -/
theorem choose_l {d n : ℕ} {B r ρ₄ c : ℝ} {ϖ : Fin n → Pos d × Pos d}
    (h : FourBallEvent B r ρ₄ c ϖ) {k : ℕ} (hk : (k : ℝ) < c * n)
    (S : Finset (Fin n)) (hS : S.card ≤ k) (j : Fin d) (hj : j.val = 0 ∨ j.val = d - 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ l ∉ S, ‖(ϖ l).1 - (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄ := by
  have hcount := h.2 j hj σ hσ
  by_contra hne
  push Not at hne
  have hsub : (Finset.univ.filter fun i =>
      ‖(ϖ i).1 - (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄) ⊆ S := by
    intro i hi
    rw [Finset.mem_filter] at hi
    by_contra hiS
    exact absurd hi.2 (not_le.2 (hne i hiS))
  have h2 : ((Finset.univ.filter fun i =>
      ‖(ϖ i).1 - (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄).card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_le_card hsub).trans hS
  linarith

/-- B's first-`k` marginal bound and the probability-measure property at the source's `m = 2`,
`D = 3` (`B = (2n)^{-3}`, l.6166-6168). -/
theorem marginal_at_source {d : ℕ} (hd : 2 ≤ d) (c p : Pos d → ℝ)
    (hc : LaneH.IsProbDens c) (hp : LaneH.IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M)
    (r ρ₄ c₄ : ℝ)
    (h4 : ∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      c₄ < (LaneG.densLaw c
        (Metric.closedBall ((σ * r) • EuclideanSpace.single j (1 : ℝ)) ρ₄)).toReal) :
    (∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (paramLaw0 n c p (((2 * n : ℕ) : ℝ) ^ (-3 : ℝ)) r ρ₄ c₄)) ∧
    ∀ k : ℕ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n,
      (paramLaw0 n c p (((2 * n : ℕ) : ℝ) ^ (-3 : ℝ)) r ρ₄ c₄).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k =>
          (LaneG.densLaw c).prod (LaneG.densLaw p)) := by
  have hd1 : 1 ≤ d := by omega
  have hD : 2 / (d : ℝ) < 3 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨h1, h2⟩ := paramLaw0_eventually (m := 2) hd1 (by norm_num) c p hc hp hM hD r ρ₄ c₄ h4
  exact ⟨h1.mono fun n hn => hn.2, h2⟩

end KineticRiesz.LaneG.FailureSampling
