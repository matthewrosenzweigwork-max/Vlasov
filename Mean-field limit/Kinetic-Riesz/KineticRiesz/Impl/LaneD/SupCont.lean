module

public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# L4 sub-chain Q2 (SupCont), author A, reviewer D

`t ↦ sup_x (1 + ‖x‖)^L |G t x|` is continuous on `[a, b]` if `G` is jointly continuous there and
`|G t x| ≤ C (1 + ‖x‖)^{-(L+1)}` holds uniformly. The conclusion is byte-identical to Q2 in
`Workers/D/shared/L4_Q_interface.lean.txt` (8ea3bc66…).
Route: the weighted functions converge uniformly as `t → t₀`. Outside a large ball both are `≤ C/(1+R)`.
Inside it, use uniform continuity on the compact set `[a,b] × closedBall 0 R`. A supremum is 1-Lipschitz
in the uniform distance.
-/

set_option autoImplicit false

public section

open Set MeasureTheory KineticRiesz

namespace KineticRiesz.Impl.LaneD.SupCont

/-- Suprema of two bounded real families are close when the families are uniformly close. -/
theorem abs_ciSup_sub_le {X : Type*} [Nonempty X] {F₁ F₂ : X → ℝ} (h₁ : BddAbove (range F₁))
    (h₂ : BddAbove (range F₂)) {η : ℝ} (h : ∀ x, |F₁ x - F₂ x| ≤ η) :
    |(⨆ x, F₁ x) - ⨆ x, F₂ x| ≤ η := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun x => ?_
    have := (abs_sub_le_iff.1 (h x)).1
    have := le_ciSup h₂ x
    linarith
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun x => ?_
    have := (abs_sub_le_iff.1 (h x)).2
    have := le_ciSup h₁ x
    linarith

theorem weighted_le {d : ℕ} {L C g : ℝ} (x : Pos d) (hg : |g| ≤ C * (1 + ‖x‖) ^ (-(L + 1))) :
    (1 + ‖x‖) ^ L * |g| ≤ C * (1 + ‖x‖)⁻¹ := by
  have hp : 0 < 1 + ‖x‖ := by positivity
  have hw : 0 ≤ (1 + ‖x‖) ^ L := Real.rpow_nonneg hp.le L
  calc (1 + ‖x‖) ^ L * |g| ≤ (1 + ‖x‖) ^ L * (C * (1 + ‖x‖) ^ (-(L + 1))) :=
        mul_le_mul_of_nonneg_left hg hw
    _ = C * ((1 + ‖x‖) ^ L * (1 + ‖x‖) ^ (-(L + 1))) := by ring
    _ = C * (1 + ‖x‖)⁻¹ := by
        rw [← Real.rpow_add hp, show L + -(L + 1) = -1 by ring, Real.rpow_neg_one]

theorem supCont {d : ℕ} :
  ∀ (G : ℝ → Pos d → ℝ) (a b L C : ℝ), 0 ≤ L →
    ContinuousOn (fun p : ℝ × Pos d => G p.1 p.2) (Icc a b ×ˢ univ) →
    (∀ t ∈ Icc a b, ∀ x, |G t x| ≤ C * (1 + ‖x‖) ^ (-(L + 1))) →
    ContinuousOn (fun t => ⨆ x : Pos d, (1 + ‖x‖) ^ L * |G t x|) (Icc a b) := by
  intro G a b L C _hL hG hdec
  set F : ℝ → Pos d → ℝ := fun t x => (1 + ‖x‖) ^ L * |G t x| with hFdef
  have hF : ∀ t ∈ Icc a b, ∀ x, |F t x| ≤ C * (1 + ‖x‖)⁻¹ := by
    intro t ht x
    rw [abs_of_nonneg (by positivity)]
    exact weighted_le x (hdec t ht x)
  have hC : ∀ t ∈ Icc a b, 0 ≤ C := by
    intro t ht
    have h0 := hF t ht 0
    simp only [norm_zero, add_zero, inv_one, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hbdd : ∀ t ∈ Icc a b, BddAbove (range (F t)) := by
    intro t ht
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hp : 0 < 1 + ‖x‖ := by positivity
    have : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
    calc F t x ≤ |F t x| := le_abs_self _
      _ ≤ C * (1 + ‖x‖)⁻¹ := hF t ht x
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left this (hC t ht)
      _ = C := mul_one C
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hC0 := hC t₀ ht₀
  -- radius: 2C/(1+R) ≤ ε/2
  set R : ℝ := 4 * C / ε with hR
  have hR0 : 0 ≤ R := by positivity
  have hout : ∀ x : Pos d, R < ‖x‖ → 2 * (C * (1 + ‖x‖)⁻¹) ≤ ε / 2 := by
    intro x hx
    have hp : 0 < 1 + ‖x‖ := by positivity
    rw [← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ hp]
    have : 4 * C ≤ ε * ‖x‖ := by
      rw [hR, div_lt_iff₀ hε] at hx; linarith
    nlinarith
  -- uniform continuity on the compact piece
  have hK : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : Pos d) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hUC := hK.uniformContinuousOn_of_continuous
    (hG.mono (prod_mono subset_rfl (subset_univ _)))
  rw [Metric.uniformContinuousOn_iff] at hUC
  set M : ℝ := (1 + R) ^ L with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) L
  obtain ⟨δ, hδ, hδG⟩ := hUC (ε / 2 / M) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  have hclose : ∀ x, |F t x - F t₀ x| ≤ ε / 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · have hmem : ∀ s ∈ Icc a b, (s, x) ∈ Icc a b ×ˢ Metric.closedBall (0 : Pos d) R :=
        fun s hs => ⟨hs, by simpa using hx⟩
      have hd : dist (t, x) (t₀, x) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      have hGc := hδG _ (hmem t ht) _ (hmem t₀ ht₀) hd
      rw [Real.dist_eq] at hGc
      have hw0 : 0 ≤ (1 + ‖x‖) ^ L := by positivity
      have hwM : (1 + ‖x‖) ^ L ≤ M :=
        Real.rpow_le_rpow (by positivity) (by linarith) _hL
      calc |F t x - F t₀ x| = (1 + ‖x‖) ^ L * |(|G t x| - |G t₀ x|)| := by
            rw [hFdef, ← mul_sub, abs_mul, abs_of_nonneg hw0]
        _ ≤ M * |G t x - G t₀ x| :=
            mul_le_mul hwM (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _) hM0.le
        _ ≤ M * (ε / 2 / M) := mul_le_mul_of_nonneg_left hGc.le hM0.le
        _ = ε / 2 := by field_simp
    · push Not at hx
      calc |F t x - F t₀ x| ≤ |F t x| + |F t₀ x| := abs_sub _ _
        _ ≤ C * (1 + ‖x‖)⁻¹ + C * (1 + ‖x‖)⁻¹ := add_le_add (hF t ht x) (hF t₀ ht₀ x)
        _ = 2 * (C * (1 + ‖x‖)⁻¹) := by ring
        _ ≤ ε / 2 := hout x hx
  rw [Real.dist_eq]
  exact (abs_ciSup_sub_le (hbdd t ht) (hbdd t₀ ht₀) hclose).trans_lt (by linarith)

end KineticRiesz.Impl.LaneD.SupCont
