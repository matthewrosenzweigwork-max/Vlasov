module

public import KineticRiesz.Pro.ClassExitDensity
public import KineticRiesz.Pro.ClassExitIntegral

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- TC-12 with the concrete nonidentical products on both sides. -/
theorem rep_integral_exit
    (hb : BumpWith q hq c₀ h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (Y : ℝ → Config d n → Config d n) (σ : Config d n → ℝ)
    (Q P E I D : ℝ → Config d n → ℝ)
    {T c C ξ l γ : ℝ} (hn : 1 ≤ (n : ℝ)) (hT : 0 ≤ T) (hTT : T ≤ Tst)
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
      ∫⁻ z, ENNReal.ofReal (E t z) ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-ξ))) :
    repLaw f₀ Ψ 0 {z | l * Real.log n ≤ I T z} ≤
      ENNReal.ofReal (T * (C+C+C+c*C) * (n : ℝ) ^ (-γ)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (Y t) ((repLaw f₀ Ψ 0).restrict {z | t < σ z}) ∧
      ((repLaw f₀ Ψ 0).restrict {z | t < σ z}).map (Y t) ≤
        ENNReal.ofReal ((n : ℝ) ^ (3*l)) • repLaw f₀ Ψ t := by
  have hsub : Icc 0 T ⊆ Icc 0 Tst := Icc_subset_Icc_right hTT
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl,hT⟩
  have hp := hprob 0 ht0
  have he := fun t (ht : t ∈ Icc 0 T) => repLaw_density hb hΨ (hsub ht) (hprob t ht)
  have : SFinite (weightLaw volume (repDensity f₀ Ψ 0)) := by
    rw [he 0 ht0]
    unfold repLaw
    infer_instance
  have hint := integral_exit volume Y σ (repDensity f₀ Ψ) Q P E I D hn hT hc hC hg hgξ hr hD hI
      hDm hIm hσ (fun t ht => repDensity_meas hΨ (hsub ht)) hQ hP hE hY hvol hzero hpre
      (fun t ht => by rw [he t ht]; exact hscore t ht)
      (fun t ht => by rw [he t ht]; exact hpe t ht)
      (fun t ht => by rw [he t ht]; exact hee t ht)
  rw [he 0 ht0] at hint
  refine ⟨hint.1, fun t ht => ⟨?_, ?_⟩⟩
  · rw [← he 0 ht0, weightLaw, restrict_withDensity (measurableSet_lt measurable_const hσ)]
    exact (hY t ht).mono_ac (withDensity_absolutelyContinuous _ _)
  · rw [← he t ht]
    exact hint.2 t ht

/-- Restrict from the open survival set at time t to the survivors at T. -/
theorem survivor_law {Y : ℝ → Config d n → Config d n} {σ : Config d n → ℝ}
    {T l : ℝ} (hl : 0 ≤ l) (hTst : 0 ≤ Tst) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hlaw : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (Y t) ((repLaw f₀ Ψ 0).restrict {z | t < σ z}) ∧
      ((repLaw f₀ Ψ 0).restrict {z | t < σ z}).map (Y t) ≤
        ENNReal.ofReal ((n : ℝ) ^ (3*l)) • repLaw f₀ Ψ t) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ((prodLaw f₀ n).restrict {z | T < σ z}).map (Y t) ≤
        (n : ℝ≥0∞) ^ (3*l) • Measure.pi (fun i => densMeas (compDens f₀ Ψ i t)) := by
  intro t ht
  have hsub : {z | T < σ z} ⊆ {z | t < σ z} := fun z hz => lt_of_le_of_lt ht.2 hz
  rw [← repLaw_zero hΨ hTst]
  refine (Measure.map_mono_of_aemeasurable (Measure.restrict_mono hsub le_rfl) (hlaw _ ht).1).trans ?_
  have hla := (hlaw _ ht).2
  rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity), ENNReal.ofReal_natCast] at hla
  exact hla

end KineticRiesz.Pro.Class
