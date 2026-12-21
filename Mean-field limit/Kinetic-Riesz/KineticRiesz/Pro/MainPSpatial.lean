module
public import KineticRiesz.Pro.MainPShift
public import KineticRiesz.Pro.MainCProjDeriv
public import KineticRiesz.Pro.MainCAE
public import KineticRiesz.Frozen.LaneC.Sec2.VDeriv

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine
open KineticRiesz.Impl.LaneE.Criterion

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_config

theorem state_ae {G : ℝ → Config d N → Pos d} (hG : Family G) (a b : ℝ) :
    ∀ᵐ z, ∀ᵐ u ∂volume.restrict (Ioc a b), DifferentiableAt ℝ (G u) z := by
  have hσ : SigmaFinite (volume : Measure (Config d N)) :=
    Measure.pi.sigmaFinite (fun _ : Fin N => (volume : Measure (Phase d)))
  have hm : MeasurableSet {p : ℝ × Config d N | DifferentiableAt ℝ (G p.1) p.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hG.cont
  rw [Measure.ae_ae_comm (p := fun z u => DifferentiableAt ℝ (G u) z)
    (hm.preimage measurable_swap)]
  exact ae_of_all _ fun u => KineticRiesz.Impl.LaneA.ForceC1.ae_differentiableAt_of_locallyLipschitz
    volume (hG.loc u)

def stepV (v : Fin N → Pos d) : Config d N := fun i => (0,v i)

theorem sum_update {F : Config d N → Pos d} {z : Config d N} (hF : DifferentiableAt ℝ F z)
    (v : Fin N → Pos d) :
    fderiv ℝ F z (stepV v) = ∑ k, vDeriv F z k (v k) := by
  let g (k : Fin N) (l : Pos d) : Config d N :=
    Function.update z k ((z k).1,l)
  let a (k : Fin N) : Pos d →L[ℝ] Config d N :=
    ContinuousLinearMap.pi fun l => if l = k then ContinuousLinearMap.inr ℝ _ _ else 0
  have hz (k) : g k (z k).2 = z := by simp [g]
  have ha (k) (l) : g k l = (z - a k (z k).2) + a k l := by
    ext1 j
    by_cases h : j = k
    · subst j
      simp [a,g,Prod.ext_iff]
    · simp [a,g,h]
  have hd (k) : HasFDerivAt (g k) (a k) (z k).2 := by
    rw [show g k = _ from funext (ha k)]
    exact (a k).hasFDerivAt.const_add _
  have hv (k) : vDeriv F z k = (fderiv ℝ F z).comp (a k) := by
    have hF' : HasFDerivAt F (fderiv ℝ F z) (g k (z k).2) := by rw [hz]; exact hF.hasFDerivAt
    exact (hF'.comp _ (hd k)).fderiv
  have hs : stepV v = ∑ k, a k (v k) := by
    ext1 l
    rw [Finset.sum_apply,Finset.sum_eq_single l]
    · simp [a,stepV]
    · intro k _ hk; simp [a,Ne.symm hk]
    · simp
  rw [hs,map_sum]
  simp only [hv,ContinuousLinearMap.comp_apply]

#print axioms state_ae
#print axioms sum_update
end Fine
end KineticRiesz.Pro.MainC
