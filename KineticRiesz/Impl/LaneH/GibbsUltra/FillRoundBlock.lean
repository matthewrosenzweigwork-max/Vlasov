module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillInitial
public import KineticRiesz.LaneG.FailureAssemblyLaw
public import KineticRiesz.LaneG.FailureAssemblyChain
public import KineticRiesz.Ext.KRRec.Fixed
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory ProbabilityTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.Pro.Round KineticRiesz.Pro.Round.Recovery KineticRiesz.LaneG.Scaling
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb
open KineticRiesz.Impl.LaneG.Round KineticRiesz.Impl.LaneC.FailIII InformationTheory
open scoped ENNReal
variable {d N n k : ℕ}
variable {s lam a b c η u V W₀ R r K U : ℝ}
variable {D : FailData d} {E : ℕ → ℕ → ℝ}
variable {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}

theorem margLE_scaleMap {A : ℝ} (hk : k ≤ N) (P : Measure (Config d N)) :
    margLE k hk (P.map (scaleMap A A)) = (margLE k hk P).map (scaleMap A A) := by
  let f : Config d N → Config d k := fun Z i => Z (Fin.castLE hk i)
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  change (P.map (scaleMap A A)).map f = (P.map f).map (scaleMap A A)
  rw [Measure.map_map hf (measurable_scaleMap A A),Measure.map_map (measurable_scaleMap A A) hf]
  rfl

/-- Initial block convergence of the actual rounded and filled laws. This
uses only data processing and the original fixed marginal receipts. -/
theorem setup_fill_round_block (T : Setup D s lam a b c η u E V W₀ R r K U Y)
    (hg : GoodDom (failF D s) (fun j n => mixed D s lam (stepH a (2*n)) j
      (event D j a b c u (E j) V W₀ n) (Y j n)))
    {A : ℝ} (hA : 0 < A) (obs : ℕ → Phase d → Phase d) (hobs : ∀ n, Measurable (obs n))
    (hk0 : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    let F := pushDens (phaseScale d hA.ne' hA.ne') (failF D s)
    let H := fun j n => fillLaw (prodLaw F (2*n)) (fun Z i => obs n (Z i))
      ((raw D s lam a b c u E V W₀ Y j n).map (scaleMap A A))
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ hk : k ≤ 2*n,
      klDiv (margLE k hk (H j n)) (prodLaw F k) ≤ ENNReal.ofReal ε := by
  intro F H
  have hfc := isCcProbDensity_failF T.H.hd T.hD
  have hf := isProbDensity_of_isCcProbDensity hfc
  have hF := isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ hA hfc)
  filter_upwards [(T.hDK hg).2 k hk0 ε hε,T.hS,T.hprob] with j hkj hsj hpj
  filter_upwards [hkj,hsj,hpj] with n hkn hsn hpn
  intro hk
  let P := raw D s lam a b c u E V W₀ Y j n
  let S := P.map (scaleMap A A)
  have : IsProbabilityMeasure P := hpn
  have : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaleMap A A).aemeasurable).mpr hpn
  have : IsFiniteMeasure (margLE k hk P) := by
    unfold margLE
    infer_instance
  obtain ⟨g,_,_,hg'⟩ := hsn
  have hac : P ≪ prodLaw (failF D s) (2*n) := by
    change P = _ at hg'
    rw [hg']
    exact withDensity_absolutelyContinuous _ _
  have hAc : S ≪ prodLaw F (2*n) := by
    have hh := hac.map (measurable_scaleMap A A)
    rw [prodLaw_map_scaleMap hfc.1.continuous.measurable _ hA.ne' hA.ne'] at hh
    exact hh
  refine (filled_marginal_KL_le hF hk (hobs n) S hAc).trans ?_
  change klDiv (margLE k hk (P.map (scaleMap A A))) (prodLaw F k) ≤ _
  rw [margLE_scaleMap,klDiv_map_scale hA hf hfc.1.continuous.measurable]
  exact hkn hk

end KineticRiesz.Impl.LaneH.GibbsUltra
