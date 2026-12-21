module
public import KineticRiesz.Pro.MainCProj
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Commutation of time differentiation with the pair projection
under a fixed law. Difference quotients on the interior of the slab
are dominated by the Lipschitz constant of the pulled-back primitive. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {τ t : ℝ} {U : ℝ × E × E → ℝ} {C : ℝ}
    {μ : Measure E} [IsProbabilityMeasure μ]

theorem deriv_lip_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {F : ℝ → α → ℝ} {V : α → ℝ}
    (ht : t ∈ Ioo (0:ℝ) τ)
    (hF : ∀ u ∈ Icc (0:ℝ) τ, Integrable (F u) ν)
    (hl : ∀ u ∈ Icc (0:ℝ) τ, ∀ v ∈ Icc (0:ℝ) τ, ∀ x, |F u x - F v x| ≤ C * |u-v|)
    (hd : ∀ᵐ x ∂ν, HasDerivAt (fun u => F u x) (V x) t) :
    Integrable V ν ∧ HasDerivAt (fun u => ∫ x, F u x ∂ν) (∫ x, V x ∂ν) t := by
  classical
  have hs := Icc_mem_nhds ht.1 ht.2
  have ht' := Ioo_subset_Icc_self ht
  have hm : AEStronglyMeasurable V ν := by
    let G := fun u x => if u ∈ Icc (0:ℝ) τ then (u-t)⁻¹ • (F u x - F t x) else (0:ℝ)
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t) (f := G) ?_ ?_
    · intro u
      by_cases hu : u ∈ Icc (0:ℝ) τ
      · simp only [G,ite_eq_left hu]
        exact ((hF u hu).aestronglyMeasurable.sub (hF t ht').aestronglyMeasurable).const_smul (u-t)⁻¹
      · simp only [G,ite_eq_right hu]
        exact aestronglyMeasurable_const
    · filter_upwards [hd] with x hx
      refine (hasDerivAt_iff_tendsto_slope.mp hx).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with u hu
      simp only [G, ite_eq_left hu, slope_def_field, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine hasDerivAt_integral_of_dominated_loc_of_lip (μ := ν) (F := F)
    (F' := V) (bound := fun _ => C) hs ?_ (hF t ht') hm ?_ (integrable_const _) hd
  · filter_upwards [hs] with u hu using (hF u hu).aestronglyMeasurable
  · refine ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (hl u hu v hv x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))

theorem PairBound.deriv_project (hU : PairBound τ U C) (ht : t ∈ Ioo (0:ℝ) τ)
    {V : E × E → ℝ} (hd : ∀ᵐ p ∂μ.prod μ, HasDerivAt (fun u => U (u,p)) (V p) t) :
    Integrable V (μ.prod μ) ∧ ∀ᵐ p ∂μ.prod μ,
      HasDerivAt (fun u => project (fun _ => μ) U (u,p))
        (recenter μ (fun x y => V (x,y)) p.1 p.2) t := by
  have hL (u) (hu : u ∈ Icc (0:ℝ) τ) (v) (hv : v ∈ Icc (0:ℝ) τ) (p : E × E) :
      |U (u,p)-U (v,p)| ≤ C * |u-v| := by
    simpa only [dist_self, add_zero] using hU.2.2 u hu v hv p p
  obtain ⟨hint,hc⟩ := deriv_lip_integral (F := fun u p => U (u,p))
    ht (fun _ hu => hU.both hu) hL hd
  have he : (fun u => ∫ x, ∫ y, U (u,x,y) ∂μ ∂μ) =ᶠ[𝓝 t]
      fun u => ∫ p, U (u,p) ∂μ.prod μ := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using (integral_prod _ (hU.both hu)).symm
  have hc' := hc.congr_of_eventuallyEq he
  rw [integral_prod _ hint] at hc'
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, HasDerivAt (fun u => U (u,x,y)) (V (x,y)) t :=
    Measure.ae_ae_of_ae_prod hd
  have hcol : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, HasDerivAt (fun u => U (u,x,y)) (V (x,y)) t :=
    Measure.ae_ae_of_ae_prod (p := fun q : E × E =>
      HasDerivAt (fun u => U (u,q.2,q.1)) (V (q.2,q.1)) t)
      (ae_swap_of_ae (p := fun p => HasDerivAt (fun u => U (u,p)) (V p) t) hd)
  refine ⟨hint, ?_⟩
  filter_upwards [hd, Measure.quasiMeasurePreserving_fst.ae hrow, Measure.quasiMeasurePreserving_snd.ae hcol] with p hp hr hc
  have h1 := (deriv_lip_integral (F := fun u x => U (u,x,p.2)) (V := fun x => V (x,p.2)) ht
    (fun _ hu => (hU.row hu p.2).2) (fun u hu v hv x => hL u hu v hv (x,p.2)) hc).2
  have h2 := (deriv_lip_integral (F := fun u y => U (u,p.1,y)) (V := fun y => V (p.1,y)) ht
    (fun _ hu => (hU.row hu p.1).1) (fun u hu v hv y => hL u hu v hv (p.1,y)) hr).2
  exact ((hp.sub h1).sub h2).add hc'

#print axioms PairBound.deriv_project
end KineticRiesz.Pro.MainC
