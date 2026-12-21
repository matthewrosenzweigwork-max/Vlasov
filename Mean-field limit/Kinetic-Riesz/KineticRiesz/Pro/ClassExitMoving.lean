module

public import KineticRiesz.Pro.ClassExitDensity
public import KineticRiesz.Pro.ClassExitRates

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

def movingExit {X : Type*} (Y : ℝ → X → X) (σ : X → ℝ) (H : ℝ → Fin n → X → ℝ)
    (Q : ℝ → X → ℝ) (T L b r : ℝ) : Set X :=
  {z | z ∈ movingBad b r (H 0) (Q 0) ∨ (0 < σ z ∧ σ z ≤ T ∧
      ((∃ i, H (σ z) i (Y (σ z) z) ≤ b ∧
        ∀ a ∈ Icc 0 (σ z), ∀ u ∈ Icc 0 (σ z),
          |H a i (Y a z) - H u i (Y u z)| ≤ L * |a-u|) ∨
       (r ≤ |Q (σ z) (Y (σ z) z)| ∧
        ∀ a ∈ Icc 0 (σ z), ∀ u ∈ Icc 0 (σ z),
          |Q a (Y a z) - Q u (Y u z)| ≤ L * |a-u|)))}

theorem mesh_bounds {n H B l : ℝ} (hn : 1 < n) (hH : 0 < H) (hHn : H ≤ n) (hl : 1 ≤ l*Real.log n/2) :
    n^(B-2) * n^(-B) ≤ 1/(H * Real.log n) ∧ n^(B-2) * n^(-B) < l*Real.log n/2 := by
  have hn0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have he : n^(B-2) * n^(-B) = 1/n^2 := by
    rw [← Real.rpow_add hn0, show B-2 + -B = -(2:ℝ) by ring, Real.rpow_neg hn0.le, Real.rpow_two, one_div]
  rw [he]
  refine ⟨?_, lt_of_lt_of_le ((div_lt_iff₀ (by positivity : 0 < n^2)).mpr (by nlinarith)) hl⟩
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [sq]
  exact mul_le_mul hHn ((Real.log_le_sub_one_of_pos hn0).trans (by linarith)) hlog.le hn0.le

/-- Moving-boundary exits (TC-11). The mesh exponent is the derivative
bound exponent plus two and is chosen before the score and tail constants. -/
theorem rep_moving_exit (hb : BumpWith q hq c₀ h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (Y : ℝ → Config d n → Config d n) (σ : Config d n → ℝ) (Q : ℝ → Config d n → ℝ)
    {T R H B C K l γ : ℝ} (hn : 1 < (n : ℝ)) (hT : 0 ≤ T) (hTT : T ≤ Tst)
    (hl : 0 ≤ l) (hB : 0 ≤ B) (hC : 0 ≤ C) (hH : 0 < H) (hHn : H ≤ n)
    (hlg : 1 ≤ l*Real.log n/2) (hHr : 1 + 3*l + B + γ ≤ H/2) (hKr : 3*l + B + γ ≤ K*l/2)
    (hV : c₀ * (volume (Metric.closedBall (0 : Phase d) R)).toReal ≤ C)
    (hprob : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)))
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ R)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, Measurable (Q t))
    (htail : ∀ t ∈ Icc (0 : ℝ) T, repLaw f₀ Ψ t {x | l*Real.log n/2 < |Q t x|} ≤
      ENNReal.ofReal (C * Real.exp (-K*(l*Real.log n/2))))
    (hlaw : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (Y t) ((repLaw f₀ Ψ 0).restrict {z | t < σ z}) ∧
      ((repLaw f₀ Ψ 0).restrict {z | t < σ z}).map (Y t) ≤
        ENNReal.ofReal ((n : ℝ) ^ (3*l)) • repLaw f₀ Ψ t) :
    repLaw f₀ Ψ 0 (movingExit Y σ (fun t i z => h (Ψ i t 0 (z i))) Q T
      ((n : ℝ) ^ (B-2)) (1/(H * Real.log n)) (l*Real.log n)) ≤
      ENNReal.ofReal (((T+2)*(2*C)) * (n : ℝ) ^ (-γ)) := by
  have hn0 := zero_lt_one.trans hn
  obtain ⟨hb', hr'⟩ := mesh_bounds (B := B) hn hH hHn hlg
  refine le_trans ?_ (moving_exit_rate hn.le hT hB hl hC hHr hKr)
  refine moving_exit (repLaw f₀ Ψ) Y σ (fun t i z => h (Ψ i t 0 (z i))) Q _ (by positivity)
    (by positivity) hT hb' hr' (fun t ht => (hlaw t ht).1) (fun t ht => (hlaw t ht).2) ?_ ?_ (fun _ h => h)
  · intro t ht i
    have hp := hprob t ht
    obtain ⟨hm, hm'⟩ := score_exit_at_time hb
      (fun j => hΨ.flow_continuous j t ⟨ht.1,ht.2.trans hTT⟩ 0 ⟨le_rfl,hT.trans hTT⟩)
      (hR t ht) hH hn i
    exact ⟨hm, hm'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hV (by positivity)))⟩
  · intro t ht
    refine ⟨hQ t ht, (htail t ht).trans_eq ?_⟩
    rw [Real.rpow_def_of_pos hn0]
    ring_nf

end KineticRiesz.Pro.Class
