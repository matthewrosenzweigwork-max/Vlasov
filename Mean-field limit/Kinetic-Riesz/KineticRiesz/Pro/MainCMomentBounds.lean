module
public import KineticRiesz.Pro.MainCFixedAJ

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

theorem WindowBounds.moment_costs {l : ℝ}
    (hQ : WindowBounds K χ ψ f a T N e c₀ r R b l h C Cp Q)
    (ht : t ∈ Icc (0:ℝ) T) [IsProbabilityMeasure (densMeas (f t))]
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ)
      (B K χ ψ f a r b l h (inRange1 N c₀ r) Q)) (ha : ∀ x, 0 ≤ a t x)
    (hNr : (N:ℝ)^(-c₀) ≤ r) :
    let U := B K χ ψ f a r b l h (inRange1 N c₀ r) Q
    let V := fun x y => project (fun v => densMeas (f v)) U (t,x,y)
    let μ := densMeas (f t)
    let D := 4 * (|C| * r^xStar e * Real.sqrt h)
    IsCentered μ μ V ∧
    eLpNorm (Function.uncurry V) 2 (μ.prod μ) ≤ ENNReal.ofReal D ∧
    max (essSup (fun z => eLpNorm (V z) 2 μ) μ)
      (essSup (fun z => eLpNorm (fun y => V y z) 2 μ) μ) ≤ ENNReal.ofReal ((1+b⁻¹)*D) ∧
    eLpNorm (Function.uncurry V) ∞ (μ.prod μ) ≤ ENNReal.ofReal (4*(|C| * r^(1-alpha d e)/l)) := by
  intro U V μ D
  have hr := hQ.hr
  have hl := hQ.hl
  have hb := hl.trans_le hQ.hlb
  have hm : Continuous (fun p => U (t,p)) := hU.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hb' (x y) : |U (t,x,y)| ≤ |C| * r^(1-alpha d e)/l := by
    unfold U
    rw [inRange1,decide_eq_true hNr]
    exact (hQ.sup t ht hNr (x,y)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hl.le)
  obtain ⟨hVm,hVb,hVc⟩ := recenter_props (μ := μ) (T := fun x y => U (t,x,y))
    hm.stronglyMeasurable _ hb'
  refine ⟨hVc,?_,?_,?_⟩
  · have hB : eLpNorm (fun p => U (t,p)) 2 (μ.prod μ) ≤
        ENNReal.ofReal (|C| * r^xStar e * Real.sqrt h) := by
      refine ((le_add_right le_rfl).trans (hQ.B2 t ht)).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_abs_self _
    unfold D
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
    exact (recenter_square (V := fun x y => U (t,x,y)) hm.stronglyMeasurable).trans
      (mul_le_mul_right hB _)
  · have hrow (z) : eLpNorm (V z) 2 μ + eLpNorm (fun y => V y z) 2 μ ≤
        ENNReal.ofReal ((1+b⁻¹)*D) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      refine (hQ.rows_project ht hU z (ha z)).trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)) _)
      exact inv_anti₀ hb (le_add_of_nonneg_left (ha z))
    exact max_le (essSup_le_of_ae_le _ (Eventually.of_forall fun z =>
      (le_add_right le_rfl).trans (hrow z))) (essSup_le_of_ae_le _ (Eventually.of_forall fun z =>
      (le_add_left le_rfl).trans (hrow z)))
  · have := eLpNorm_le_of_ae_bound (p := ∞) (μ := μ.prod μ)
      (C := 4*(|C| * r^(1-alpha d e)/l)) hVm.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hVb _ _)
    simpa [V, project, μ] using this

#print axioms WindowBounds.moment_costs
end KineticRiesz.Pro.MainC
