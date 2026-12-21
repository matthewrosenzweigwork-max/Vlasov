module
public import KineticRiesz.Pro.ClassAct
public import KineticRiesz.Pro.ClassTripleRest

/-! Power decay for the centered distinct-label part of line 4282. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
variable {F : E → E → E → ℝ} {p : ℝ}
variable {d : ℕ} {K : E → E → Pos d} {L : E → E → Pos d →L[ℝ] ℝ}

lemma act_bounds {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hcK : ∀ᵐ x ∂μ, Integrable (K x) ν ∧ ∫ y, K x y ∂ν = 0)
    (hcL : ∀ᵐ x ∂μ, Integrable (L x) ρ ∧ ∫ z, L x z ∂ρ = 0)
    (hk : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ^ ((8:ℝ)/5) ∂ν ≤ A)
    (hl : eLpNorm (Function.uncurry L) 2 (μ.prod ρ) ≤ B) :
    let F := act K L
    let G := rest μ F
    IsCentered ν ρ (project μ F) ∧ Integrable (unc G) (μ.prod (ν.prod ρ)) ∧
    (∀ᵐ q ∂ν.prod ρ, ∫ x, G x q.1 q.2 ∂μ = 0) ∧
    (∀ᵐ q ∂μ.prod ρ, ∫ y, G q.1 y q.2 ∂ν = 0) ∧
    (∀ᵐ q ∂μ.prod ν, ∫ z, G q.1 q.2 z ∂ρ = 0) ∧
    eLpNorm (unc G) (ENNReal.ofReal (8/5)) (μ.prod (ν.prod ρ)) ≤ 2 * (A ^ ((5:ℝ)/8) * B) := by
  have hp : 1 ≤ (8:ℝ)/5 := by norm_num
  have hm := act_meas hK hL
  have hb := (act_lp hp (by norm_num) hK hL hk).trans (mul_le_mul_right hl _)
  rw [show (1:ℝ)/(8/5) = 5/8 by norm_num] at hb
  have hlp : MemLp (unc (act K L)) (ENNReal.ofReal (8/5)) (μ.prod (ν.prod ρ)) :=
    hb.trans_lt (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 5/8) hA) hB).lt_top
  have h1 := hlp.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)
  obtain ⟨h2,h3⟩ := act_center hcK hcL
  obtain ⟨hi,ha,hb',hc⟩ := centered_rest h1 h2 h3
  exact ⟨project_centered h1 h2 h3,hi,ha,hb',hc,(rest_lp hm hp).trans (mul_le_mul_right hb 2)⟩

theorem distinct_rate (m : Fin N → Measure E) [∀ i, IsProbabilityMeasure (m i)]
    (K : Fin N → E → E → Pos d) (L : Fin N → Fin N → E → E → Pos d →L[ℝ] ℝ)
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hK : ∀ j, Measurable (Function.uncurry (K j)))
    (hL : ∀ i k, i ≠ k → Measurable (Function.uncurry (L i k)))
    (hcK : ∀ i j, i ≠ j → ∀ᵐ x ∂m i, Integrable (K j x) (m j) ∧ ∫ y, K j x y ∂m j = 0)
    (hcL : ∀ i k, i ≠ k → ∀ᵐ x ∂m i, Integrable (L i k x) (m k) ∧ ∫ z, L i k x z ∂m k = 0)
    (hk : ∀ i j, i ≠ j → ∀ᵐ x ∂m i, ∫⁻ y, ‖K j x y‖ₑ ^ ((8:ℝ)/5) ∂m j ≤ A)
    (hl : ∀ i k, i ≠ k → eLpNorm (Function.uncurry (L i k)) 2 ((m i).prod (m k)) ≤ B) :
    let F := fun i j k => act (K j) (L i k)
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → IsCentered (m j) (m k) (project (m i) (F i j k))) ∧
    eLpNorm (fun Z : Fin N → E => ((N : ℝ) ^ 2)⁻¹ *
        ∑ r ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
          (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2),
          rest (m r.1) (F r.1 r.2.1 r.2.2) (Z r.1) (Z r.2.1) (Z r.2.2))
        (ENNReal.ofReal (8/5)) (Measure.pi m) ≤
      ENNReal.ofReal (216 * (N : ℝ) ^ ((-1:ℝ)/8)) * (2 * (A ^ ((5:ℝ)/8) * B)) := by
  have h := fun i j k hij hik => act_bounds hA hB (hK j) (hL i k hik)
    (hcK i j hij) (hcL i k hik) (hk i j hij) (hl i k hik)
  refine ⟨fun i j k hij hik _ => (h i j k hij hik).1,?_⟩
  rw [show (-1:ℝ)/8 = 3/(8/5)-2 by norm_num]
  exact nonident_triple m (fun i j k => rest (m i) (act (K j) (L i k)))
    (fun i j k hij hik _ => (h i j k hij hik).2) (by norm_num) (by norm_num)

#print axioms distinct_rate
end KineticRiesz.Pro.Class.Triple
