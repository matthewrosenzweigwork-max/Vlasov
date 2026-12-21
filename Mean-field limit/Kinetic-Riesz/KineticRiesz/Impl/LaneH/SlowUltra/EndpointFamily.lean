module

public import KineticRiesz.Impl.LaneH.SlowUltra.MixDominance
public import KineticRiesz.Impl.LaneH.GavgMeas
public import KineticRiesz.Impl.LaneH.G4b.Comp
public import KineticRiesz.Impl.LaneH.GavgBlockC
public import KineticRiesz.Impl.LaneH.GavgEnergyThm
public import KineticRiesz.Impl.LaneH.GavgPush

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The two clauses of lem:gavg choose solutions separately. Both solve the same
initial-value problem, so their endpoint functions must agree almost surely. -/
theorem endpoint_families_eq (π : Measure Ω)
    {s h : ℝ} (hh : 0 ≤ h) {g₀ : Ω → Phase d → ℝ}
    {u l : Ω → ℝ → Phase d → ℝ}
    (hU : ∀ᵐ ω ∂π, IsUniqueSmoothSol s (g₀ ω) (-h) h (u ω))
    (hL : ∀ᵐ ω ∂π, IsUniqueSmoothSol s (g₀ ω) (-h) h (l ω)) :
    ∀ᵐ ω ∂π, u ω (-h) = l ω (-h) ∧ u ω h = l ω h := by
  filter_upwards [hU,hL] with ω hu hl
  have he : ∀ t ∈ Icc (-h) h, u ω t = l ω t := fun t ht => (hu.2 _ hl.1 t ht).symm
  exact ⟨he _ ⟨le_rfl, neg_le_self hh⟩,he _ ⟨neg_le_self hh,le_rfl⟩⟩

/-- A smooth transported slice remains a probability density, on the original
phase space and at either physical endpoint. -/
theorem smooth_slice_probability {s : ℝ}
    (hs : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d))
    {g₀ : Phase d → ℝ} (hg₀ : IsProbDensity g₀) {a b : ℝ}
    (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b) {F : ℝ → Phase d → ℝ}
    (hF : IsSmoothRieszSol s 1 g₀ a b F) (t : ℝ) (ht : t ∈ Icc a b) :
    IsProbDensity (F t) := by
  obtain ⟨Φ,hΦ⟩ := G4b.exists_smoothCharFlow hs hF ha hb
  obtain ⟨Y,Yi,hYc,hYic,hi,he,_,hmp⟩ := charFlow_eq_flow_mp hs hab ha hb hF hΦ
  have hYt : Continuous (Y t) :=
    hYc.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Phase d => (t,z)))
  have hYit : Continuous (Yi t) :=
    hYic.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Phase d => (t,z)))
  have hEq : (fun z => g₀ (Yi t z)) = F t := by
    funext z
    have hz := he t ht (Yi t z)
    rw [(hi t).2] at hz
    exact hz.symm
  rw [← hEq]
  exact G4b.isProbDensity_comp_inv hg₀ hYt hYit (hi t).1 (hi t).2 (hmp t)

/-- Either reflected branch with its actual cloud witnesses is a probability
density; the measure on the branch choice is the uniform two-point law. -/
theorem endpoint_branch_probability (hd : 2 ≤ d) {s h : ℝ}
    (hs : 0 < s) (hsd : s < d) (hh : 0 < h) (π : Measure Ω) [SFinite π]
    {g₀ : Ω → Phase d → ℝ} (hg₀ : ∀ᵐ ω ∂π, IsProbDensity (g₀ ω))
    {sol : Ω → ℝ → Phase d → ℝ}
    (hsol : ∀ᵐ ω ∂π, IsUniqueSmoothSol s (g₀ ω) (-h) h (sol ω)) :
    ∀ᵐ q ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))),
      IsProbDensity (gBr hd sol h q) := by
  refine ae_prodBool π ?_
  filter_upwards [hg₀,hsol] with ω hp hu branch
  have hs' : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs,hsd⟩
  have h2 : -h < h := (neg_lt_zero.mpr hh).trans hh
  cases branch
  · exact smooth_slice_probability hs' hp h2 (neg_nonpos.mpr hh.le) hh.le hu.1 (-h)
      ⟨le_rfl,h2.le⟩
  · exact isProbDensity_swap hd (smooth_slice_probability hs' hp h2
      (neg_nonpos.mpr hh.le) hh.le hu.1 h ⟨h2.le,le_rfl⟩)

/-- Apply the manuscript's pointwise mean bound to the exact particle law
formed from the packet endpoints, rather than to an independently sampled law. -/
theorem endpoint_product_first_domination (hd : 2 ≤ d) {s h : ℝ}
    (hs : 0 < s) (hsd : s < d) (hh : 0 < h) (π : Measure Ω) [IsProbabilityMeasure π]
    {g₀ : Ω → Phase d → ℝ} (hg₀ : ∀ᵐ ω ∂π, IsProbDensity (g₀ ω))
    {sol : Ω → ℝ → Phase d → ℝ}
    (hsol : ∀ᵐ ω ∂π, IsUniqueSmoothSol s (g₀ ω) (-h) h (sol ω))
    (hm : Measurable (fun q : Ω × Set.Icc (-h) h × Phase d => sol q.1 q.2.1 q.2.2))
    {f : Phase d → ℝ} (hfm : Measurable f) {ε : ℝ} (hε : 0 ≤ ε)
    (hmean : ∀ z, (∫⁻ q, ENNReal.ofReal (gBr hd sol h q z)
      ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool)))) ≤ ENNReal.ofReal ((1 + ε) * f z))
    (N : ℕ) (i : Fin N) :
    (mixtureProduct (π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool)))
      (gBr hd sol h) N).map (fun Z => Z i) ≤ ENNReal.ofReal (1 + ε) • densMeas f := by
  let PL := π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure PL := by dsimp only [PL]; infer_instance
  have hg : Measurable (Function.uncurry (gBr hd sol h)) := measurable_g_joint hd hh.le hm
  have hprob := endpoint_branch_probability hd hs hsd hh π hg₀ hsol
  exact mixtureProduct_eval_le PL hprob N i hg (measurable_pi_densMeas hg N) hfm (by linarith) hmean

end KineticRiesz.Impl.LaneH.SlowUltra
