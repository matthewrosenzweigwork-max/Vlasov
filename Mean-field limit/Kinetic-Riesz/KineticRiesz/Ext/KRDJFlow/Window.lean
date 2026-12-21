module
public import KineticRiesz.Ext.KRDJFlow.Basic
public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2
public import Mathlib.Analysis.ODE.ExistUnique

/-! Two-sided autonomous trajectories on open time intervals. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}

open KineticRiesz.Impl.Holtsmark
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace E]

theorem centered_flow {V : E → E} (hV : ContDiff ℝ 1 V) {L : ℝ≥0} (hl : LipschitzWith L V)
    (r : ℝ) (hr : 0 < r) :
    ∃ X : ℝ → E → E, (∀ z, X 0 z = z) ∧
      (∀ z t, t ∈ Ioo (-r) r → HasDerivAt (fun u => X u z) (V (X t z)) t) ∧
      (∀ t ∈ Ioo (-r) r, Differentiable ℝ (X t)) ∧
      ContinuousOn (fun p : ℝ × E => fderiv ℝ (X p.1) p.2) (Ioo (-r) r ×ˢ univ) := by
  have hF : IsC1FieldM (fun _ : ℝ => V) (fun _ => fderiv ℝ V) L :=
    { cont := hV.continuous.comp continuous_snd
      hasDeriv := fun _ y => (hV.differentiable one_ne_zero y).hasFDerivAt
      dmeas := ((hV.continuous_fderiv one_ne_zero).comp continuous_snd).measurable
      dcont_y := fun _ => hV.continuous_fderiv one_ne_zero
      bound := fun _ _ => norm_fderiv_le_of_lipschitz ℝ hl }
  have hr' : r ∈ Icc (0 : ℝ) (2*r) := ⟨hr.le,by linarith⟩
  obtain ⟨Y,hY⟩ := hF.exists_flow (show (0:ℝ) ≤ 2*r by positivity)
  obtain ⟨hD,_,_,hDc⟩ := hF.base_theory hY hr'
  have hmem : ∀ t ∈ Ioo (-r) r, t+r ∈ Icc 0 (2*r) :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨fun t => Y r (t+r), fun z => ?_, fun z t ht => ?_, fun t ht z =>
    (hD (t+r) (hmem t ht) z).differentiableAt, ?_⟩
  · simpa using (hY r hr' z).2 r hr'
  · obtain ⟨hc,he⟩ := hY r hr' z
    have hT : 0 ≤ 2*r := by positivity
    have he' := hF.rebase hc hr' (left_mem_Icc.mpr hT) he
    have hder : HasDerivWithinAt (fun u => Y r u z) (V (Y r (t+r) z)) (Icc 0 (2*r)) (t+r) := by
      have hi := (hasDerivWithinAt_integral_Icc hT (hV.continuous.comp_continuousOn hc)
        (hmem t ht)).const_add (Y r 0 z)
      exact hi.congr (fun u hu => he' u hu) (he' _ (hmem t ht))
    exact (hder.hasDerivAt (Icc_mem_nhds (by linarith [ht.1])
      (by linarith [ht.2]))).comp_add_const t r
  · have hp : Continuous fun p : ℝ × E => (p.1+r,p.2) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    exact hDc.comp hp.continuousOn (fun p h => ⟨hmem p.1 h.1,mem_univ _⟩)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem centered_unique {V : E → E} {L : ℝ≥0} (hl : LipschitzWith L V)
    {r s : ℝ} {f g : ℝ → E} (hf : ∀ t ∈ Ioo (-r) r, HasDerivAt f (V (f t)) t)
    (hg : ∀ t ∈ Ioo (-s) s, HasDerivAt g (V (g t)) t) (h0 : f 0 = g 0)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) (ht' : t ∈ Ioo (-s) s) : f t = g t := by
  have h : 0 < min r s := lt_min (by linarith [ht.1,ht.2]) (by linarith [ht'.1,ht'.2])
  have hr : Ioo (-(min r s)) (min r s) ⊆ Ioo (-r) r :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hs : Ioo (-(min r s)) (min r s) ⊆ Ioo (-s) s :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  exact ODE_solution_unique_of_mem_Ioo (f := f) (g := g) (v := fun _ => V)
    (s := fun _ => univ) (fun _ _ => hl.lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-(min r s)) (min r s) from ⟨neg_lt_zero.mpr h,h⟩)
    (fun u hu => ⟨hf u (hr hu), trivial⟩) (fun u hu => ⟨hg u (hs hu),trivial⟩) h0
    ⟨(by have h' : -t < min r s := lt_min (by linarith [ht.1]) (by linarith [ht'.1]); linarith), lt_min ht.2 ht'.2⟩

#print axioms centered_flow
#print axioms centered_unique
end KineticRiesz.Pro.DJ
