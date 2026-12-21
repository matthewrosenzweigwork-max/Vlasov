module

public import KineticRiesz.Pro.ClassExitPair
public import KineticRiesz.Pro.ClassExitMoving
public import KineticRiesz.Pro.ClassExitLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- Combination of the three exit estimates using the actual product
measures, for any finite list of pair families. The remaining inputs are
properties of the representative trajectories and the TC-8 estimates. -/
theorem representative_stop {J : Type*} [Fintype J]
    (hb : BumpWith q hq c₀ h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (Y : ℝ → Config d n → Config d n) (σ : Config d n → ℝ)
    (Q P E I D : ℝ → Config d n → ℝ)
    {T c C ξ l γ : ℝ} (hn : 1 < (n : ℝ)) (hT : 0 ≤ T) (hTT : T ≤ Tst)
    (hc : 0 < c) (hC : 0 ≤ C) (hg : 0 ≤ γ) (hgξ : 3*l + γ ≤ ξ)
    (hr : ((C + 3*(γ * Real.log n)/c)*T + 1/c) * Real.exp ((2/c)*T) < l * Real.log n)
    (hprob : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)))
    (hD : ∀ z, IntervalIntegrable (fun t => D t z) volume 0 T)
    (hI : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, I t z = ∫ u in (0 : ℝ)..t, D u z)
    (hDm : Measurable (fun x : Config d n × ℝ => D x.2 x.1))
    (hIm : Measurable (fun x : Config d n × ℝ => I x.2 x.1))
    (hσ : Measurable σ)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, Measurable (Q t))
    (hP : ∀ t ∈ Icc (0 : ℝ) T, Measurable (P t))
    (hE : ∀ t ∈ Icc (0 : ℝ) T, Measurable (E t))
    (hY : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (Y t) (volume.restrict {z | t < σ z}))
    (hvol : ∀ t ∈ Icc (0 : ℝ) T, (volume.restrict {z | t < σ z}).map (Y t) ≤ volume)
    (hzero : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, σ z ≤ t → D t z = 0 ∧ 0 ≤ I t z)
    (hpre : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, t < σ z →
      0 < repDensity f₀ Ψ 0 z ∧ 0 < repDensity f₀ Ψ t (Y t z) ∧
      0 ≤ E t (Y t z) ∧ D t z ≤ C + P t (Y t z) + E t (Y t z) ∧
      |Q 0 z| ≤ l * Real.log n ∧ |Q t (Y t z)| ≤ l * Real.log n ∧ I t z ≤ l * Real.log n ∧
      ∃ A, Real.log (repDensity f₀ Ψ 0 z / repDensity f₀ Ψ t (Y t z)) =
        Q t (Y t z) - Q 0 z - A ∧ |A| ≤ I t z)
    (hscore : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, scoreCost (l * Real.log n) (Q t) z ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal C)
    (hpe : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * P t z)) ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal C)
    (hee : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal (E t z) ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-ξ)))
    {R M Rr H B K L Cp : ℝ} (hl : 0 ≤ l) (hB : 0 ≤ B) (hH : 0 < H) (hHn : H ≤ n)
    (hlg : 1 ≤ l*Real.log n/2) (hHr : 1 + 3*l + B + γ ≤ H/2) (hKr : 3*l + B + γ ≤ K*l/2)
    (hV : c₀ * (volume (Metric.closedBall (0 : Phase d) R)).toReal ≤ C)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ R)
    (htail : ∀ t ∈ Icc (0 : ℝ) T, repLaw f₀ Ψ t {x | l*Real.log n/2 < |Q t x|} ≤
      ENNReal.ofReal (C * Real.exp (-K*(l*Real.log n/2))))
    (hL : 0 < L) (hM : 0 ≤ M) (hRr : 0 ≤ Rr) (hCp : 0 ≤ Cp)
    (hfM : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≤ M)
    (hrad : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≠ 0 → ∀ k, planeRadius q hq k z.1 ≤ Rr)
    (Pairs : J → Finset (Fin n × Fin n)) (a u : J → ℝ)
    (hPairs : ∀ j, ∀ p ∈ Pairs j, p.1 ≠ p.2)
    (ha : ∀ j, 0 ≤ a j) (hrad1 : ∀ j, 2 * (n : ℝ) ^ (-a j) ≤ 1)
    (hcard : ∀ j, ((Pairs j).card : ℝ) ≤ Cp * (n : ℝ)^(u j))
    (hγ : ∀ j, 3*l + u j - a j * (((d-q : ℕ) : ℝ)-1) ≤ -γ)
    (hstop : ∀ z, σ z ≤ T →
      l * Real.log n ≤ I T z ∨
      z ∈ movingExit Y σ (fun t i z => h (Ψ i t 0 (z i))) Q T
        ((n : ℝ) ^ (B-2)) (1/(H * Real.log n)) (l*Real.log n) ∨
      ∃ j, z ∈ pairExit hq (Pairs j) Y σ T L ((n : ℝ) ^ (-a j))) :
    prodLaw f₀ n {z | σ z ≤ T} ≤ ENNReal.ofReal
      ((T * (C+C+C+c*C) + (T+2)*(2*C) +
        (Fintype.card J : ℝ) * (Cp * sbConst d q M Rr R * (1 + (T*L + 1) * 2 ^ (d-q)))) *
        (n : ℝ) ^ (-γ)) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      ((prodLaw f₀ n).restrict {z | T < σ z}).map (Y t) ≤
        (n : ℝ≥0∞) ^ (3*l) • Measure.pi (fun i => densMeas (compDens f₀ Ψ i t)) := by
  obtain ⟨hInt,hLaw⟩ := rep_integral_exit hb hΨ Y σ Q P E I D hn.le hT hTT hc hC hg hgξ hr
    hprob hD hI hDm hIm hσ hQ hP hE hY hvol hzero hpre hscore hpe hee
  refine ⟨?_, survivor_law hl (hT.trans hTT) hΨ hLaw⟩
  have hm := rep_moving_exit hb hΨ Y σ Q hn hT hTT hl hB hC hH hHn hlg hHr hKr hV hprob hR hQ htail hLaw
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  let f := fun t i => compDens f₀ Ψ i t
  let Mv := movingExit Y σ (fun t i z => h (Ψ i t 0 (z i))) Q T
    ((n : ℝ) ^ (B-2)) (1/(H * Real.log n)) (l*Real.log n)
  let Ev := fun j => pairExit hq (Pairs j) Y σ T L ((n : ℝ) ^ (-a j))
  let F := {z | l * Real.log n ≤ I T z}
  let ν := repLaw f₀ Ψ 0
  let Dp := Cp * sbConst d q M Rr R * (1 + (T*L + 1) * 2 ^ (d-q))
  have hpair : ∀ j, ν (Ev j) ≤ ENNReal.ofReal (Dp * (n : ℝ) ^ (-γ)) := by
    intro j
    exact pair_exit_interval hq f Y σ hn.le hT hl hL hM hRr
      (fun t ht i => (hreg i t ⟨ht.1,ht.2.trans hTT⟩).1.continuous.measurable)
      hprob hfM (fun t ht i z hz => (norm_snd_le z).trans (hR t ht i z hz)) hrad
      (fun t ht => (hLaw t ht).1) (fun t ht => (hLaw t ht).2) (Pairs j) (hPairs j) (ha j)
      (hrad1 j) hCp (hcard j) (hγ j)
  have hsub : {z | σ z ≤ T} ⊆ (F ∪ Mv) ∪ ⋃ j ∈ Finset.univ, Ev j := by
    intro z hz
    rcases hstop z hz with hx | hx | ⟨j,hx⟩
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_univ _, hx⟩)
  rw [← repLaw_zero hΨ (hT.trans hTT)]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hInt hm))
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun j _ => hpair j)))).trans ?_))
  have hDp : 0 ≤ Dp := by
    have hK := sbConst_nonneg d q Rr R hM hRr
    unfold Dp
    positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, natCast_mul_ofReal _ (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (by unfold Dp; congr 1; ring)

#print axioms representative_stop

end KineticRiesz.Pro.Class
