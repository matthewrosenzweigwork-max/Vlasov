module
public import KineticRiesz.Ext.KRCycles.Rate
public import KineticRiesz.LaneG.RoundLaw
public import KineticRiesz.LaneG.FailureScaleEnergy
public import KineticRiesz.Frozen.LaneH.ObservedEntropy
public section
noncomputable section
namespace KRCycles
open MeasureTheory Filter Topology InformationTheory
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneG.Round
open scoped ENNReal

variable {d n N : ℕ}

theorem avg_symm (μ : Measure (Config d N)) {D : Phase d → Phase d} (hD : Measurable D)
    {g : Config d N → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g y ∂((symmLaw μ).map fun x i => D (x i))) =
      ∫⁻ y, avg g y ∂(μ.map fun x i => D (x i)) := by
  have m : Measurable (fun x : Config d N => fun i => D (x i)) :=
    measurable_pi_iff.mpr fun i => hD.comp (measurable_pi_apply i)
  rw [lintegral_map hg m, symmLaw, lintegral_smul_measure, smul_eq_mul,
    lintegral_finsetSum_measure]
  unfold avg
  rw [lintegral_const_mul _
      (show Measurable (fun x => ∑ π : Equiv.Perm (Fin N), g (x ∘ π)) from
        Finset.measurable_sum _ fun π _ => hg.comp (mperm π)),
    lintegral_finsetSum (f := fun (π : Equiv.Perm (Fin N)) x => g (x ∘ π)) _
      (fun π _ => hg.comp (mperm π))]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [lintegral_map (show Measurable (fun y => g (fun i => D (y i))) from hg.comp m)
    (measurable_comp_perm π), lintegral_map
      (show Measurable (fun y => g (y ∘ π)) from hg.comp (mperm π)) m]
  rfl

theorem twoLaw_obs {f : Phase d → ℝ} (hf : IsProbDensity f) {D : Phase d → Phase d}
    (hD : Measurable D) (μ₁ μ₂ : Measure (Config d (2*n)))
    [IsProbabilityMeasure (symmLaw (mixLaw μ₁ μ₂))]
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) (hn : 1 ≤ n)
    (hr : (((2*n : ℕ) : ℝ)^p - 1) * (1 + Real.log n) ≤ δ * (2*n : ℕ))
    (h₁ : Branch (μ₁.map fun x i => D (x i)) ((densMeas f).map D) δ p)
    (h₂ : Branch (μ₂.map fun x i => D (x i)) ((densMeas f).map D) δ p) :
    observedEntropy D (symmLaw (mixLaw μ₁ μ₂)) f ≤ ENNReal.ofReal (4*δ*(2*n : ℕ)) := by
  have := isProbabilityMeasure_densMeas hf
  unfold observedEntropy
  conv_rhs => rw [← Real.log_exp (4*δ*(2*n : ℕ))]
  refine Quad.kl (Real.exp_pos _) ?_
  intro g hg
  have m : Measurable (fun x : Config d (2*n) => fun i => D (x i)) :=
    measurable_pi_iff.mpr fun i => hD.comp (measurable_pi_apply i)
  have t₁ := h₁.avg hδ hp hn hr hg
  have t₂ := h₂.avg hδ hp hn hr hg
  rw [lintegral_map (mavg hg) m] at t₁ t₂
  rw [avg_symm _ hD hg, lintegral_map (mavg hg) m, mixLaw, lintegral_smul_measure,
    smul_eq_mul, lintegral_add_measure, mul_left_comm, mul_add]
  refine (mul_le_mul' le_rfl (add_le_add t₁ t₂)).trans ?_
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The two unsymmetrized endpoint measures entering the actual law. -/
@[expose] def endpointLaw (s lam a : ℝ) (μ : Measure (Config d (2*n))) (o : Bool) :=
  let h := stepH a (2*n)
  let F := exactFlowAt (odeField s lam) (-h) h
  if o then μ.map (fun Z i => (srcS d (F h Z i).1, srcS d (F h Z i).2))
  else μ.map (F (-h))

theorem roundLaw_obs {Θ : Type*} [MeasurableSpace Θ]
    (s lam a : ℝ) (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (allowed : (Fin n → Θ) → Prop) (X : (Fin n → Θ) → Config d (2*n))
    (hpos : Measure.pi (fun _ : Fin n => ρ) {ω | allowed ω} ≠ 0)
    {f : Phase d → ℝ} (hf : IsProbDensity f) {D : Phase d → Phase d} (hD : Measurable D)
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) (hn : 1 ≤ n)
    (hr : (((2*n : ℕ) : ℝ)^p - 1) * (1 + Real.log n) ≤ δ * (2*n : ℕ))
    (h : ∀ o : Bool, Branch
      ((endpointLaw s lam a (roundCentralLaw ρ allowed X) o).map fun x i => D (x i))
      ((densMeas f).map D) δ p) :
    observedEntropy D (roundLawGen s lam a ρ allowed X) f ≤ ENNReal.ofReal (4*δ*(2*n : ℕ)) := by
  let μ := roundCentralLaw ρ allowed X
  have hi : IsProbabilityMeasure (symmLaw (mixLaw (endpointLaw s lam a μ false)
      (endpointLaw s lam a μ true))) :=
    isProbabilityMeasure_roundLawGen s lam a ρ allowed X hpos
  exact twoLaw_obs hf hD (endpointLaw s lam a μ false) (endpointLaw s lam a μ true) hδ hp hn hr (h false) (h true)

end KRCycles
end
