module
public import KRMainStatements
public import KineticRiesz.Frozen.LaneC.ThmMain
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz

private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
    exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
    exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩

private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, weighted_iff]

private theorem bridge_KernelBounds : @KernelBounds = @KineticRiesz.KernelBounds := rfl
private theorem bridge_EqRange : @EqRange = @KineticRiesz.EqRange := rfl
private theorem bridge_IsAdmissibleWeight : @IsAdmissibleWeight = @KineticRiesz.IsAdmissibleWeight := rfl
private theorem bridge_IsLengthAdmissible : @IsLengthAdmissible = @KineticRiesz.IsLengthAdmissible := rfl
private theorem bridge_IsSymmetric : @IsSymmetric = @KineticRiesz.IsSymmetric := rfl
private theorem bridge_ContiguousTo : @ContiguousTo = @KineticRiesz.ContiguousTo := rfl
private theorem bridge_prodLaw : @prodLaw = @KineticRiesz.prodLaw := rfl
private theorem bridge_SurvivesOn : @SurvivesOn = @KineticRiesz.SurvivesOn := rfl
private theorem bridge_pairField : @pairField = @KineticRiesz.pairField := rfl
private theorem bridge_particlePath : @particlePath = @KineticRiesz.particlePath := rfl
private theorem bridge_lawAt : @lawAt = @KineticRiesz.lawAt := rfl
private theorem bridge_margLE : @margLE = @KineticRiesz.margLE := rfl

/-- Transport from the original theorem through the identical statement data. -/
theorem thm_main : MainStatement := by
  simpa only [MainStatement, weighted_iff, tstar_eq, bridge_KernelBounds, bridge_EqRange, bridge_IsAdmissibleWeight, bridge_IsLengthAdmissible, bridge_IsSymmetric, bridge_ContiguousTo, bridge_prodLaw, bridge_SurvivesOn, bridge_pairField, bridge_particlePath, bridge_lawAt, bridge_margLE] using @KineticRiesz.thm_main
end PalomarKineticRiesz
