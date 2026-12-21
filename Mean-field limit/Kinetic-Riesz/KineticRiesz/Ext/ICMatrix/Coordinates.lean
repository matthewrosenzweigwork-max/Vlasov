module
public import KineticRiesz.Ext.ICProof.Statement
public import KineticRiesz.Ext.ICProof.TestBound

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC3
open scoped ENNReal ContDiff
namespace KineticRiesz.Pro.IC
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin (d+1))
local notation "Mat" => Matrix (Fin (d+1)) (Fin (d+1)) ℝ

/-- Separate the time coordinate from the spatial coordinates. -/
def icST (d : ℕ) : EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] ℝ × Pos d :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (x 0, WithLp.toLp 2 fun i => x i.succ)
    invFun := fun p => WithLp.toLp 2 (Fin.cons (α:=fun _ => ℝ) p.1 (fun i => p.2 i))
    left_inv := by
      intro x
      ext i
      induction i using Fin.cases <;> simp
    right_inv := by
      intro p
      ext i <;> simp
    map_add' := by intro x y; ext i <;> simp
    map_smul' := by intro a x; ext i <;> simp
  }

lemma icST_emb (d : ℕ) : MeasurableEmbedding (icST d) :=
  (icST d).toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem icST_volume (d : ℕ) : MeasurePreserving (icST d) volume volume := by
  have h := (((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin d))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0)).comp
      (PiLp.volume_preserving_ofLp (Fin (d+1)))
  convert h using 1
  ext x i
  · rfl
  · change x i.succ = x ((0 : Fin (d+1)).succAbove i)
    rw [Fin.succAbove_zero]

lemma icST_dir (j : Fin (d+1)) :
    (icST d).symm (dirST j) = EuclideanSpace.single j 1 := by
  apply (icST d).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  induction j using Fin.cases <;> ext i <;>
    simp [icST,dirST,PiLp.single_apply]
end KineticRiesz.Pro.IC
