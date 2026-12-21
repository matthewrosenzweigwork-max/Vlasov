module
public import KineticRiesz.Ext.KRFinal.Finish
public import KineticRiesz.LaneG.FailureDataAdm
public import KineticRiesz.Impl.LaneA.LemLocal
public import KineticRiesz.LaneG.FailureContCond
public import KineticRiesz.LaneG.FailureFcircGen
public import KineticRiesz.LaneG.FailureDisjoint
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem initial (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d)
    {δ : FailData d} (hδ : IsFailData d s δ) :
    ∃ (φ : Pos d → ℝ) (lam u : ℝ) (f : ℝ → Phase d → ℝ) (_ : 0 < lam) (hu : 0 < u),
      let f₀ := pushDens (phaseScale d hu.ne' hu.ne') (failF δ s)
      lam * 1 ^ 2 * u ^ (s + 2) = 1 ∧
      ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧ IsProbDensity f₀ ∧ IsUniqueSmoothSol s f₀ 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, φ x + φ (srcS d x) ≤ 1) ∧
      ∫ x, φ (u⁻¹ • x) * spatialDensity (f 1) x = 1 := by
  have hfc := isCcProbDensity_failF hd hδ
  obtain ⟨φ,hφs,hφcs,hφb,hφS,lam₀,hlam₀,hcont⟩ :=
    failure_cont_of_lemLocal (@KineticRiesz.Impl.LaneA.lem_local) (Or.inl hs)
      (isProbDensity_of_isCcProbDensity hfc) hfc.1 hfc.2.1 (failF_hdisj hd hδ)
  have hl : 0 < lam₀ / 2 := by positivity
  obtain ⟨u,hu,hr⟩ : ∃ u : ℝ, 0 < u ∧ lam₀ / 2 * 1 ^ 2 * u ^ (s + 2) = 1 :=
    ⟨_, Scaling.scale_pos hl one_pos, Scaling.scale_rel hs.1.le hl one_pos⟩
  obtain ⟨f,hf,hfu,hint⟩ := hcont (lam₀ / 2) hl (by linarith) u hu hr
  have h₀ := isCcProbDensity_f₀ hu hfc
  exact ⟨φ,_,u,f,hl,hu,hr,h₀.1,h₀.2.1,isProbDensity_of_isCcProbDensity h₀,
    ⟨hf,hfu⟩,hφs,hφcs,hφb,hφS,hint⟩
end KineticRiesz.Pro.Round
