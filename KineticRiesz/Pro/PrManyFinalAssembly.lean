module
public import KineticRiesz.Pro.PrManyFixedEntropy
public import KineticRiesz.Impl.LaneF.ThClass

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

variable {d q : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c s T θ : ℝ}
  {nG : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

/-- Consumes the checked KL branch of th:class on the actual raw experiment.
The passing component of the original input law is common to the th:class law
and the restored procedure. There is no replacement of representative data. -/
theorem closure_paths_for_actual_proc (hd : 2 ≤ d) (hq0 : 0 < q) (hs0 : 0 ≤ s)
    (R : (N : ℕ) → Measure (Config d (nG N))) [∀ N, IsProbabilityMeasure (R N)]
    (O : (N : ℕ) → ProcedureOutput hq μ θ N (sd N) (R N))
    (hmass : Tendsto (fun N => (O N).P univ) atTop (𝓝 1))
    (hraw : ∃ Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (sd N)),
      AdmData hq θ nG sd Ξ ∧
      (∀ᶠ N in atTop, (Ξ N).map Prod.fst = R N ∧ (O N).P ≤ Ξ N ∧
        Nonempty (Fin N ≃ Vertex (sd N))))
    (hkl : Tendsto (fun N => klDiv (R N) (prodLaw μ (nG N)) /
      ENNReal.ofReal (Real.log (nG N))) atTop (𝓝 0))
    {γ : Phase d → C(Icc (0:ℝ) T, Phase d)}
    (hclass : ∀ Ξ, AdmData hq θ nG sd Ξ →
      Tendsto (fun N => klDiv ((Ξ N).map Prod.fst) (prodLaw μ (nG N)) /
        ENNReal.ofReal (Real.log (nG N))) atTop (𝓝 0) →
      EqPaths id (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N)) (densMeas μ) γ) :
    EqPaths id (fun _ => odeField s 1) T
      (fun N => configMeas (O N).Q) (densMeas μ) γ := by
  classical
  obtain ⟨Ξ,hΞ,he⟩ := hraw
  have hk : Tendsto (fun N => klDiv ((Ξ N).map Prod.fst) (prodLaw μ (nG N)) /
      ENNReal.ofReal (Real.log (nG N))) atTop (𝓝 0) :=
    hkl.congr' (he.mono fun N h => by simp only [h.1])
  have hpath := hclass Ξ hΞ hk
  let D (N : ℕ) : Measure (Config d N) :=
    if h : (O N).P ≤ Ξ N then arrayLaw hq N (O N).P else 0
  have hD₁ (N) : D N ≤ arrayLaw hq N (Ξ N) := by
    unfold D
    split
    · rename_i h
      unfold arrayLaw
      refine Measure.le_iff'.2 fun U => ?_
      simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
      exact mul_le_mul' le_rfl (Finset.sum_le_sum fun e _ => Measure.map_mono h
        (measurable_pi_iff.mpr fun i => KineticRiesz.Pro.ThMain.array_vertex_meas hq (e i)) U)
    · exact Measure.zero_le _
  have hD₂ (N) : D N ≤ configMeas (O N).Q := by
    unfold D
    split
    · exact (O N).contains
    · exact Measure.zero_le _
  have hDm : Tendsto (fun N => D N univ) atTop (𝓝 1) := by
    refine hmass.congr' ?_
    filter_upwards [he] with N hN
    obtain ⟨e⟩ := hN.2.2
    dsimp only [D]
    rw [dif_pos hN.2.1,arrayLaw_mass' e]
  have hQ (N : ℕ) : IsProbabilityMeasure (configMeas (O N).Q) := (O N).nice.2.1
  exact paths_of_high_mass_common s T hs0 hD₁ hD₂ hDm hpath

/-- The output rows give the exact universal retained-data statement and the
original representative marginal in total variation, not merely weak closeness. -/
theorem closure_retained_for_actual_proc
    (R : (N : ℕ) → Measure (Config d (nG N))) [∀ N, IsProbabilityMeasure (R N)]
    (O : (N : ℕ) → ProcedureOutput hq μ θ N (sd N) (R N))
    (hmass : Tendsto (fun N => (O N).P univ) atTop (𝓝 1)) :
    ∃ Ξ' : (N : ℕ) → Measure (DataSp d q (nG N) (sd N)),
      (∀ N, Ξ' N univ ≤ 1 ∧ arrayLaw hq N (Ξ' N) ≤ configMeas (O N).Q ∧
        ∀ᵐ ξ ∂(Ξ' N), NoiseOK θ ξ.2.1 ξ.2.2) ∧
      Tendsto (fun N => Ξ' N univ) atTop (𝓝 1) ∧
      Tendsto (fun N => etvDist ((Ξ' N univ)⁻¹ • (Ξ' N).map Prod.fst) (R N))
        atTop (𝓝 0) :=
  ⟨_,fun N => ⟨(O N).mass.le,(O N).contains,(O N).noise⟩,hmass,
    smooth_proc_tv (fun N => (O N).P) R (fun N => (O N).reps) hmass⟩

end KineticRiesz.Pro.PrMany
