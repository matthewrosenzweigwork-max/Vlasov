module
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace
public import KineticRiesz.Frozen.LaneE.StandardBorelTagSpace

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8
open KineticRiesz.Fluct
variable {d m : ℕ} {T : ℝ}

/-- The velocity space embeds isometrically into the tagged space by adjoining
the zero continuous position path. -/
instance velSpaceSecond (d m : ℕ) (T : ℝ) : SecondCountableTopology (VelSpace d T m) := by
  have h : Isometry (fun v : VelSpace d T m => ((0,v) : TagSpace d T m)) :=
    Isometry.of_dist_eq fun x y => by simp [Prod.dist_eq]
  exact h.isEmbedding.secondCountableTopology

instance velSpaceBorel (d m : ℕ) (T : ℝ) : BorelSpace (VelSpace d T m) := by
  let V := Lp (Pos d) 1 (volume.restrict (Icc (0:ℝ) T))
  have h : Isometry (fun v : V => ((v,0) : VelSpace d T m)) :=
    Isometry.of_dist_eq fun x y => by simp [Prod.dist_eq]
  have : SecondCountableTopology V := h.isEmbedding.secondCountableTopology
  have : BorelSpace V := ⟨rfl⟩
  change BorelSpace (V × (Fin m → Pos d))
  infer_instance

#synth BorelSpace (VelSpace d T m)
#synth SecondCountableTopology (VelSpace d T m)
#synth CompleteSpace (VelSpace d T m)
#synth StandardBorelSpace (VelSpace d T m)
#synth BorelSpace (Fin m → VelSpace d T m)
#synth SecondCountableTopology (Fin m → VelSpace d T m)
#synth CompleteSpace (Fin m → VelSpace d T m)
#print axioms velSpaceSecond
#print axioms velSpaceBorel
end KineticRiesz.Pro.T8
