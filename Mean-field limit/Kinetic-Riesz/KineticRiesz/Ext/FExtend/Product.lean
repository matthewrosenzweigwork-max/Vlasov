module
public import KineticRiesz.Ext.FExtend.Approx

/-! Convergence on products implies convergence on bounded continuous functions. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped BoundedContinuousFunction
namespace KineticRiesz.Pro.Fluct
open Ext
variable {m : ℕ} {H : Type} [PseudoMetricSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
local notation "X" => (Fin m → H)
local notation "Tests" => (Fin m → H →ᵇ ℝ)

theorem product_lower (μ : ℕ → Measure X) [∀ N, IsFiniteMeasure (μ N)]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (h : ∀ f : Tests, Tendsto (fun N => ∫ y, ∏ i, f i (y i) ∂μ N) atTop
      (𝓝 (∫ y, ∏ i, f i (y i) ∂ν))) (φ : X →ᵇ ℝ)
    (b : ℝ) (hb : b < ∫ y, φ y ∂ν) :
    ∀ᶠ N in atTop, b < ∫ y, φ y ∂μ N := by
  have : Nonempty X := by
    by_contra! he
    have hu : (univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    exact one_ne_zero (by simpa only [hu,measure_empty] using (measure_univ (μ := ν)).symm)
  let ε := ((∫ y, φ y ∂ν) - b) / 3
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨U,hG,hbnd,happ⟩ := approx_seq μ ν h φ hε
  let L := fun n x => min (U n x) (φ x - 2*ε)
  have hme (n : ℕ) : Integrable (L n) ν := (hG n).result.2.1.inf
    ((φ.integrable ν).sub (integrable_const _))
  have ht : Tendsto (fun n => ∫ x, L n x ∂ν) atTop (𝓝 (∫ x, φ x - 2*ε ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖+2*ε)
      (Eventually.of_forall fun n => (hme n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
      (integrable_const _) (Eventually.of_forall fun x => ?_)
    · have ha : |φ x| ≤ ‖φ‖ := by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm x
      have hy := abs_le.mp ha
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_min (by linarith [(hbnd n x).1]) (by linarith),
        (min_le_right _ _).trans (by linarith)⟩
    exact tendsto_const_nhds.congr' ((happ x).mono fun n hn => (min_eq_right hn).symm)
  have hl : b < ∫ x, φ x - 2*ε ∂ν := by
    rw [integral_sub (φ.integrable ν) (integrable_const _),integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    unfold ε
    linarith
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hl)).exists
  have hu : b < ∫ x, U n x ∂ν :=
    lt_of_lt_of_le hn (integral_mono (hme n) (hG n).result.2.1 (fun _ => min_le_left _ _))
  filter_upwards [(hG n).result.2.2.eventually (lt_mem_nhds hu)] with N hN
  exact lt_of_lt_of_le hN (integral_mono ((hG n).result.1 N) (φ.integrable _)
    (fun x => (hbnd n x).2))

theorem product_extension (μ : ℕ → Measure X) [∀ N, IsFiniteMeasure (μ N)]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (h : ∀ f : Tests, Tendsto (fun N => ∫ y, ∏ i, f i (y i) ∂μ N) atTop
      (𝓝 (∫ y, ∏ i, f i (y i) ∂ν))) (φ : X →ᵇ ℝ) :
    Tendsto (fun N => ∫ y, φ y ∂μ N) atTop (𝓝 (∫ y, φ y ∂ν)) := by
  refine tendsto_order.mpr ⟨product_lower μ ν h φ,?_⟩
  intro b hb
  have h' : -b < ∫ x, (-φ) x ∂ν := by simpa [integral_neg] using hb
  simpa [integral_neg] using product_lower μ ν h (-φ) (-b) h'

#check product_extension
#print axioms product_extension
end KineticRiesz.Pro.Fluct
