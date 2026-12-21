module

public import KineticRiesz.Impl.LaneC.FailIII.SecBound
public import KineticRiesz.Impl.LaneC.FailIII.Endpoint

/-!
# th:failure (iii), node Fiii5 (part 5c (γ)): the density ratio on the level-`j` balls

Source l.6352-6356: "On the selected compact sets `g(C,P)/g(C_*,P_*) = 1 + o(1)` by positivity."

* `density_ratio_le` (generic): for densities `fC`, `fP` on `Pos d`, continuous, vanishing outside the balls of
  radii `ρC`, `ρP`, and positive on the closed balls of radii `RC`, `RP`: for every `ε > 0` there is `η > 0`
  with `fC C fP P ≤ (1+ε) fC x fP v` whenever `‖C‖ ≤ RC`, `‖P‖ ≤ RP`, `‖x - C‖ < η`, `‖v - P‖ < η`;
* `density_ratio_pair`: the instance `fC = rC ‖·‖`, `fP = rP ‖·‖` of admissible data at level `j`
  (`RC = radIn j ρC`, `RP = radIn j ρP`).

In the assembly the ratio is applied pointwise with the endpoint `(x, v - u)` on the image side of the
change of variables (PRD-63 C2): `f(z) ≤ c ψ(Φ z)` as in `setLIntegral_le_of_map_le`.
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- The density ratio on compact balls, from uniform continuity and positivity. -/
theorem density_ratio_le {fC fP : Pos d → ℝ} (hC : Continuous fC) (hP : Continuous fP) {ρC ρP RC RP : ℝ}
    (hC0 : ∀ x, ρC ≤ ‖x‖ → fC x = 0) (hP0 : ∀ v, ρP ≤ ‖v‖ → fP v = 0)
    (hCpos : ∀ x, ‖x‖ ≤ RC → 0 < fC x) (hPpos : ∀ v, ‖v‖ ≤ RP → 0 < fP v) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ C P x v : Pos d, ‖C‖ ≤ RC → ‖P‖ ≤ RP → ‖x - C‖ < η → ‖v - P‖ < η →
      fC C * fP P ≤ (1 + ε) * (fC x * fP v) := by
  set g : Pos d × Pos d → ℝ := fun z => fC z.1 * fP z.2 with hgdef
  have hgc : Continuous g := (hC.comp continuous_fst).mul (hP.comp continuous_snd)
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : Pos d) ρC).prod
      (isCompact_closedBall (0 : Pos d) ρP)) fun z hz => ?_
    simp only [mem_prod, mem_closedBall, dist_zero_right, not_and_or, not_le] at hz
    rcases hz with h | h
    · simp [hgdef, hC0 z.1 h.le]
    · simp [hgdef, hP0 z.2 h.le]
  have hgu : UniformContinuous g := hgs.uniformContinuous_of_continuous hgc
  set K : Set (Pos d × Pos d) := closedBall (0 : Pos d) RC ×ˢ closedBall (0 : Pos d) RP with hKdef
  obtain ⟨b, hb, hbK⟩ : ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, b ≤ g z := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨1, one_pos, fun z hz => by rw [hK] at hz; exact hz.elim⟩
    · have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hK hgc.continuousOn
      refine ⟨g z₀, ?_, fun z hz => hmin hz⟩
      simp only [hKdef, mem_prod, mem_closedBall, dist_zero_right] at hz₀
      exact mul_pos (hCpos _ hz₀.1) (hPpos _ hz₀.2)
  obtain ⟨η, hη, hratio⟩ := exists_ratio_le hgu hb hbK hε
  refine ⟨η, hη, fun C P x v hCR hPR hx hv => ?_⟩
  have hz : ((C, P) : Pos d × Pos d) ∈ K := by
    simp only [hKdef, mem_prod, mem_closedBall, dist_zero_right]
    exact ⟨hCR, hPR⟩
  have hd : dist ((C, P) : Pos d × Pos d) (x, v) < η := by
    rw [Prod.dist_eq, max_lt_iff, dist_comm C x, dist_comm P v, dist_eq_norm, dist_eq_norm]
    exact ⟨hx, hv⟩
  exact hratio _ hz _ hd

/-- Fiii5 5c (γ): the density ratio for admissible data on the level-`j` balls. -/
theorem density_ratio_pair {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ C P x v : Pos d, ‖C‖ ≤ radIn j δ.ρC → ‖P‖ ≤ radIn j δ.ρP →
      ‖x - C‖ < η → ‖v - P‖ < η →
      δ.rC ‖C‖ * δ.rP ‖P‖ ≤ (1 + ε) * (δ.rC ‖x‖ * δ.rP ‖v‖) := by
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, -⟩ := hδ
  have hjC : radIn j δ.ρC < δ.ρC := by
    unfold radIn
    have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    nlinarith
  have hjP : radIn j δ.ρP < δ.ρP := by
    unfold radIn
    have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    nlinarith
  exact density_ratio_le (fC := fun x : Pos d => δ.rC ‖x‖) (fP := fun v : Pos d => δ.rP ‖v‖)
    hCs.continuous hPs.continuous hC0 hP0
    (fun x hx => hCpos x (lt_of_le_of_lt hx hjC)) (fun v hv => hPpos v (lt_of_le_of_lt hv hjP)) hε

end KineticRiesz.Impl.LaneC.FailIII
