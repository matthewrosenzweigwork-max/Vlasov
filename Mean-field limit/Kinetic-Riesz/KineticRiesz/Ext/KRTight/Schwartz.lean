module
public import KineticRiesz.Ext.KRTight.Response
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Frozen.LaneE.IsPhaseCutoff
public import KineticRiesz.Frozen.LaneE.IsTestFamily
public import KineticRiesz.Frozen.LaneE.Pairing

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology SchwartzMap BesselPotentialSpace
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

section
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem param_deriv {F : V → 𝓢(E,ℂ)}
    (h : ContDiff ℝ ∞ (fun p : V × E => F p.1 p.2)) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : V × E => iteratedFDeriv ℝ j (F p.1) p.2) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.contDiff.comp h
  | succ j ih =>
    have h' : ContDiff ℝ ∞ (Function.uncurry
        (fun p : V × E => iteratedFDeriv ℝ j (F p.1))) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℂ).symm.contDiff.comp
      (h'.fderiv (n := ∞) contDiff_snd (by simp))

theorem schwartz_param_continuous {F : V → 𝓢(E,ℂ)}
    (h : ContDiff ℝ ∞ (fun p : V × E => F p.1 p.2))
    {S : Set E} (hS : IsCompact S) (hs : ∀ y, tsupport (F y) ⊆ S) :
    Continuous F := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  refine continuous_iff_continuousAt.mpr fun y => ?_
  apply ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds F (F y)).2
  rintro ⟨k,j⟩ ε hε
  let g : C(V × S, ℝ) :=
    ⟨fun p => ‖(p.2 : E)‖ ^ k * ‖iteratedFDeriv ℝ j (F p.1) p.2 -
      iteratedFDeriv ℝ j (F y) p.2‖, by
      exact ((continuous_snd.subtype_val.norm).pow k).mul
        (((param_deriv h j).continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).sub
          ((param_deriv h j).continuous.comp (continuous_const.prodMk continuous_snd.subtype_val))).norm⟩
  have h0 : g.curry y = 0 := by ext z; simp [g]
  have ht := g.curry.continuous.continuousAt (x := y)
  rw [ContinuousAt, h0] at ht
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hε)] with y' hy'
  rw [dist_zero_right] at hy'
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k j (F y' - F y) (norm_nonneg _) ?_) hy'
  intro z
  change ‖z‖ ^ k * ‖iteratedFDeriv ℝ j ((F y' : E → ℂ) - (F y : E → ℂ)) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((F y').smooth j).contDiffAt ((F y).smooth j).contDiffAt]
  by_cases hz : z ∈ S
  · refine (le_abs_self _).trans ?_
    exact (g.curry y').norm_coe_le_norm ⟨z,hz⟩
  · have he (v : V) : iteratedFDeriv ℝ j (F v) z = 0 := by
      by_contra hne
      exact hz (hs v (support_iteratedFDeriv_subset j hne))
    rw [he, he, sub_self, norm_zero, mul_zero]
    exact norm_nonneg _
end
#print axioms schwartz_param_continuous
variable {d : ℕ} {q : ℝ} {T : ℝ≥0}
  {ψ : Phase d → ℝ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {Kl : ℕ → Pos d → Pos d} {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)}

theorem tag_test_continuous (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (hφ : IsTestFamily ψ Kl φ) (n : ℕ) {R : ℝ} (hR : 0 < R) (c : Fin d) :
    Continuous (fun y => φ n R y c) := by
  have hS : IsCompact ((fun z => toE d (R • z)) '' Metric.closedBall (0 : Phase d) 2) :=
    (isCompact_closedBall _ _).image (by fun_prop)
  refine schwartz_param_continuous ?_ hS ?_
  · let G (p : Pos d × PhaseE d) := (toE d).symm p.2
    have he : (fun p : Pos d × PhaseE d => φ n R p.1 c p.2) = fun p =>
        ((ψ (R⁻¹ • G p) * (Kl n (p.1 - (G p).1)).ofLp c : ℝ) : ℂ) := by
      funext p
      simpa only [G, ContinuousLinearEquiv.apply_symm_apply] using
        hφ n R hR p.1 c ((toE d).symm p.2)
    rw [he]
    have hg : ContDiff ℝ ∞ G := (toE d).symm.contDiff.comp contDiff_snd
    have h1 : ContDiff ℝ ∞ (fun p => ψ (R⁻¹ • G p)) := hψ.1.comp ((R⁻¹ • ContinuousLinearMap.id ℝ (Phase d)).contDiff.comp hg)
    have h2 : ContDiff ℝ ∞ (fun p => Kl n (p.1 - (G p).1)) :=
      (hl n).1.comp (contDiff_fst.sub hg.fst)
    exact Complex.ofRealCLM.contDiff.comp
      (h1.mul ((EuclideanSpace.proj c : Pos d →L[ℝ] ℝ).contDiff.comp h2))
  · intro y
    apply closure_minimal _ hS.isClosed
    intro u hu
    obtain ⟨z,rfl⟩ := (toE d).surjective u
    change φ n R y c (toE d z) ≠ 0 at hu
    rw [hφ n R hR y c z] at hu
    have hz : ψ (R⁻¹ • z) ≠ 0 := fun h => hu (by simp [h])
    have hv := hψ.2.2.2 (subset_closure (show R⁻¹ • z ∈ Function.support ψ from hz))
    refine ⟨R⁻¹ • z, ?_, by dsimp only; rw [smul_inv_smul₀ hR.ne']⟩
    generalize R⁻¹ • z = v at *
    change Real.sqrt (‖v.1‖^2 + ‖v.2‖^2) ≤ 2 at hv
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hs := Real.sq_sqrt (show 0 ≤ ‖v.1‖^2 + ‖v.2‖^2 by positivity)
    exact max_le (by nlinarith [Real.sqrt_nonneg (‖v.1‖^2 + ‖v.2‖^2), sq_nonneg ‖v.2‖])
      (by nlinarith [Real.sqrt_nonneg (‖v.1‖^2 + ‖v.2‖^2), sq_nonneg ‖v.1‖])

#print axioms tag_test_continuous
end KineticRiesz.Pro.Fluct
